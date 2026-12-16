//! The front of SLH-DSA-SHA2-128s verification, written here from FIPS 205
//! (Algorithms 4, 16, 17, 20 and the SHA2 instantiation of section 11.2.1):
//! H_msg, the digest's split, the FORS public key from a signature, and the
//! first layer's WOTS+ digits with their checksum. Not a verifier, a fifth
//! view of what the verifier computes on the way: for every well-formed
//! input the harness compares these 35 digits with the entries the verifier
//! takes into its chain code, refused inputs included, where the verdict
//! alone would show nothing. The FORS key generation is here too, to search
//! for signatures that reach rare digits (grind.rs).

use hmac::{Hmac, Mac};
use sha2::{Digest, Sha256};

pub const N: usize = 16;
const A: usize = 12;
const K: usize = 14;

const FORS_TREE: u8 = 3;
const FORS_ROOTS: u8 = 4;
const FORS_PRF: u8 = 6;

/// ADRSc (22 bytes): layer, the tree's low 8 bytes, type, then key pair,
/// chain address / tree height, hash address / tree index.
#[derive(Clone, Copy)]
struct Adrs([u8; 22]);

impl Adrs {
    fn new(layer: u8, tree: u64, typ: u8) -> Adrs {
        let mut a = [0u8; 22];
        a[0] = layer;
        a[1..9].copy_from_slice(&tree.to_be_bytes());
        a[9] = typ;
        Adrs(a)
    }
    fn key_pair(mut self, kp: u32) -> Adrs {
        self.0[10..14].copy_from_slice(&kp.to_be_bytes());
        self
    }
    fn height(mut self, h: u32) -> Adrs {
        self.0[14..18].copy_from_slice(&h.to_be_bytes());
        self
    }
    fn index(mut self, i: u32) -> Adrs {
        self.0[18..22].copy_from_slice(&i.to_be_bytes());
        self
    }
}

/// SHA-256 after PK.seed || toByte(0, 48): the one 64-byte block every
/// F, H, T and PRF starts with, so each of those is one more compression.
#[derive(Clone)]
pub struct Seeded(Sha256);

impl Seeded {
    pub fn new(pk_seed: &[u8]) -> Seeded {
        let mut h = Sha256::new();
        h.update(pk_seed);
        h.update([0u8; 64 - N]);
        Seeded(h)
    }

    fn hash(&self, adrs: &Adrs, parts: &[&[u8]]) -> [u8; N] {
        let mut h = self.0.clone();
        h.update(adrs.0);
        for p in parts {
            h.update(p);
        }
        h.finalize()[..N].try_into().unwrap()
    }
}

/// base_2b for b = 4 or 12, the bits taken most significant first.
fn base_2b(x: &[u8], b: u32, out_len: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(out_len);
    let (mut i, mut bits, mut total) = (0usize, 0u32, 0u64);
    for _ in 0..out_len {
        while bits < b {
            total = (total << 8) | x[i] as u64;
            i += 1;
            bits += 8;
        }
        bits -= b;
        out.push(((total >> bits) & ((1 << b) - 1)) as u32);
    }
    out
}

/// H_msg (MGF1-SHA-256, 30 bytes) and its split: md, idx_tree, idx_leaf.
pub fn digest(r: &[u8], pk: &[u8], m_prime: &[u8]) -> ([u8; 21], u64, u32) {
    let (seed, root) = (&pk[..N], &pk[N..2 * N]);
    let inner = Sha256::new()
        .chain_update(r)
        .chain_update(seed)
        .chain_update(root)
        .chain_update(m_prime)
        .finalize();
    let mut out = Vec::with_capacity(32);
    // MGF1 with one counter: 32 bytes cover the 30
    out.extend_from_slice(
        &Sha256::new()
            .chain_update(r)
            .chain_update(seed)
            .chain_update(inner)
            .chain_update(0u32.to_be_bytes())
            .finalize(),
    );
    let md: [u8; 21] = out[..21].try_into().unwrap();
    let mut t = [0u8; 8];
    t[1..].copy_from_slice(&out[21..28]);
    let idx_tree = u64::from_be_bytes(t) & ((1 << 54) - 1);
    let idx_leaf = (u16::from_be_bytes([out[28], out[29]]) as u32) & 0x1ff;
    (md, idx_tree, idx_leaf)
}

/// PRF_msg: HMAC-SHA-256(SK.prf, opt_rand || M') truncated.
pub fn prf_msg(sk_prf: &[u8], opt_rand: &[u8], m_prime: &[u8]) -> [u8; N] {
    let mut mac = <Hmac<Sha256>>::new_from_slice(sk_prf).unwrap();
    mac.update(opt_rand);
    mac.update(m_prime);
    mac.finalize().into_bytes()[..N].try_into().unwrap()
}

/// Algorithm 17, fors_pkFromSig, for the FORS signature `fors` (14 x 13 n).
pub fn fors_pk_from_sig(
    s: &Seeded,
    fors: &[u8],
    md: &[u8],
    idx_tree: u64,
    idx_leaf: u32,
) -> [u8; N] {
    let indices = base_2b(md, A as u32, K);
    let base = Adrs::new(0, idx_tree, FORS_TREE).key_pair(idx_leaf);
    let mut roots = Vec::with_capacity(K * N);
    for (i, &idx) in indices.iter().enumerate() {
        let t = &fors[i * 13 * N..(i + 1) * 13 * N];
        let mut index = ((i as u32) << A) + idx;
        let mut node = s.hash(&base.height(0).index(index), &[&t[..N]]);
        for j in 0..A {
            let auth = &t[N + j * N..N + (j + 1) * N];
            let adrs;
            if (idx >> j) & 1 == 0 {
                index /= 2;
                adrs = base.height(j as u32 + 1).index(index);
                node = s.hash(&adrs, &[&node, auth]);
            } else {
                index = (index - 1) / 2;
                adrs = base.height(j as u32 + 1).index(index);
                node = s.hash(&adrs, &[auth, &node]);
            }
        }
        roots.extend_from_slice(&node);
    }
    s.hash(
        &Adrs::new(0, idx_tree, FORS_ROOTS).key_pair(idx_leaf),
        &[&roots],
    )
}

/// The FORS public key a key pair (idx_tree, idx_leaf) signs with, from
/// SK.seed: Algorithms 14 and 15 for all 14 trees, then T_k.
pub fn fors_pk_keygen(s: &Seeded, sk_seed: &[u8], idx_tree: u64, idx_leaf: u32) -> [u8; N] {
    let prf = Adrs::new(0, idx_tree, FORS_PRF).key_pair(idx_leaf);
    let tree = Adrs::new(0, idx_tree, FORS_TREE).key_pair(idx_leaf);
    let mut roots = Vec::with_capacity(K * N);
    let mut level = vec![[0u8; N]; 1 << A];
    for i in 0..K as u32 {
        for (j, leaf) in level.iter_mut().enumerate() {
            let idx = (i << A) + j as u32;
            let sk = s.hash(&prf.index(idx), &[sk_seed]);
            *leaf = s.hash(&tree.height(0).index(idx), &[&sk]);
        }
        let mut len = 1 << A;
        for z in 1..=A as u32 {
            len /= 2;
            for t in 0..len {
                let idx = (i << (A as u32 - z)) + t as u32;
                level[t] = s.hash(
                    &tree.height(z).index(idx),
                    &[&level[2 * t], &level[2 * t + 1]],
                );
            }
        }
        roots.extend_from_slice(&level[0]);
    }
    s.hash(
        &Adrs::new(0, idx_tree, FORS_ROOTS).key_pair(idx_leaf),
        &[&roots],
    )
}

/// The 35 WOTS+ digits of a 16-byte message: 32 nibbles, then the
/// checksum's three (Algorithm 7's csum, shifted left 4, base 16).
pub fn wots_digits(msg: &[u8]) -> [u8; 35] {
    let m = base_2b(msg, 4, 32);
    let csum: u32 = m.iter().map(|d| 15 - d).sum();
    let mut out = [0u8; 35];
    for (o, d) in out.iter_mut().zip(&m) {
        *o = *d as u8;
    }
    out[32] = (csum >> 8) as u8;
    out[33] = ((csum >> 4) & 15) as u8;
    out[34] = (csum & 15) as u8;
    out
}

/// The first layer's digits for verify's input: M' from the key's context.
pub fn layer0_digits(pk: &[u8], ctx: &[u8], hash: &[u8], sig: &[u8]) -> [u8; 35] {
    let mut m = vec![0u8, ctx.len() as u8];
    m.extend_from_slice(ctx);
    m.extend_from_slice(hash);
    let (md, idx_tree, idx_leaf) = digest(&sig[..N], pk, &m);
    let s = Seeded::new(&pk[..N]);
    let fors_pk = fors_pk_from_sig(&s, &sig[N..N + K * 13 * N], &md, idx_tree, idx_leaf);
    wots_digits(&fors_pk)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The FORS key recovered from RustCrypto's signature is the one
    /// generated from SK.seed, and its R is PRF_msg's.
    #[test]
    fn fors_keygen_matches_signature() {
        let seed: [u8; 48] = std::array::from_fn(|i| (i * 7 + 3) as u8);
        let key = crate::refs::Key::new(seed);
        let (ctx, hash, rand) = (b"parallax/account/v1", [0x42u8; 32], [0x17u8; 16]);
        let sig = crate::refs::rc_sign(&key, &hash, ctx, &rand);
        let mut m = vec![0u8, ctx.len() as u8];
        m.extend_from_slice(ctx);
        m.extend_from_slice(&hash);
        assert_eq!(prf_msg(&seed[16..32], &rand, &m), sig[..N]);
        let (md, idx_tree, idx_leaf) = digest(&sig[..N], &key.pk, &m);
        let s = Seeded::new(&seed[32..]);
        let from_sig = fors_pk_from_sig(&s, &sig[N..N + K * 13 * N], &md, idx_tree, idx_leaf);
        assert_eq!(
            from_sig,
            fors_pk_keygen(&s, &seed[..16], idx_tree, idx_leaf)
        );
    }
}
