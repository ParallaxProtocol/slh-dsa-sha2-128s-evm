//! The inputs the verifier is run on: each valid signature unchanged, and
//! changed in ways that probe what a verifier can get wrong (a bit or an
//! n-byte block of any part of it, parts swapped or taken from another
//! signature by the same key, the digest, the key's seed, root or context,
//! lengths). The references decide what each is; nothing here assumes it.

use rand::Rng;
use rand::seq::SliceRandom;

pub const N: usize = 16;
pub const SIG_LEN: usize = 7856;
const FORS_START: usize = 16;
const FORS_TREE: usize = 13 * N; // sk, then 12 auth nodes
const HT_START: usize = FORS_START + 14 * FORS_TREE; // 2928
const LAYER: usize = 44 * N; // 35 chains, 9 auth nodes

/// A named part of the signature, by byte range.
#[derive(Clone, Copy, Debug)]
pub enum Region {
    R,
    ForsSk(usize),
    ForsAuth(usize),
    Wots(usize),
    HtAuth(usize),
}

impl Region {
    pub fn range(self) -> std::ops::Range<usize> {
        match self {
            Region::R => 0..N,
            Region::ForsSk(t) => FORS_START + t * FORS_TREE..FORS_START + t * FORS_TREE + N,
            Region::ForsAuth(t) => FORS_START + t * FORS_TREE + N..FORS_START + (t + 1) * FORS_TREE,
            Region::Wots(l) => HT_START + l * LAYER..HT_START + l * LAYER + 35 * N,
            Region::HtAuth(l) => HT_START + l * LAYER + 35 * N..HT_START + (l + 1) * LAYER,
        }
    }

    fn random(rng: &mut impl Rng) -> Region {
        match rng.gen_range(0..5) {
            0 => Region::R,
            1 => Region::ForsSk(rng.gen_range(0..14)),
            2 => Region::ForsAuth(rng.gen_range(0..14)),
            3 => Region::Wots(rng.gen_range(0..7)),
            _ => Region::HtAuth(rng.gen_range(0..7)),
        }
    }
}

/// The large parts another signature's can replace: R, FORS, each layer.
fn splice_parts() -> Vec<std::ops::Range<usize>> {
    let mut v = vec![0..N, FORS_START..HT_START];
    for l in 0..7 {
        v.push(HT_START + l * LAYER..HT_START + (l + 1) * LAYER);
    }
    v
}

#[derive(Clone, Debug)]
pub struct Case {
    pub family: &'static str,
    /// PK.seed || PK.root || ctx, as verify takes it (any length here).
    pub key: Vec<u8>,
    pub hash: [u8; 32],
    pub sig: Vec<u8>,
}

/// One valid signature and what it can be mixed with.
pub struct Base<'a> {
    pub key: &'a [u8],
    pub hash: [u8; 32],
    pub sig: &'a [u8],
    /// Other signatures by the same key under the same context.
    pub siblings: &'a [(Vec<u8>, [u8; 32], Vec<u8>)],
    /// A signature by another key, with that key.
    pub stranger: (&'a [u8], [u8; 32], &'a [u8]),
}

pub const FAMILIES: &[&str] = &[
    "sig_bit",
    "sig_bit_region",
    "sig_byte",
    "sig_block_random",
    "sig_block_zero",
    "sig_block_swap",
    "sig_block_dup",
    "layer_swap",
    "fors_tree_swap",
    "splice_sibling",
    "splice_sibling_suffix",
    "sibling_whole",
    "stranger_sig",
    "stranger_key",
    "digest_bit",
    "key_seed_bit",
    "key_root_bit",
    "ctx_bit",
    "ctx_append",
    "ctx_drop",
    "sig_len",
    "key_len",
];

/// Two different numbers under n (n at least 2).
fn two(rng: &mut impl Rng, n: usize) -> (usize, usize) {
    let a = rng.gen_range(0..n);
    let b = (a + rng.gen_range(1..n)) % n;
    (a, b)
}

fn block_in(rng: &mut impl Rng, r: std::ops::Range<usize>) -> usize {
    r.start + rng.gen_range(0..(r.end - r.start) / N) * N
}

pub fn mutate(rng: &mut impl Rng, b: &Base) -> Case {
    let family = *FAMILIES.choose(rng).unwrap();
    let mut key = b.key.to_vec();
    let mut hash = b.hash;
    let mut sig = b.sig.to_vec();
    match family {
        "sig_bit" => {
            let i = rng.gen_range(0..SIG_LEN * 8);
            sig[i / 8] ^= 1 << (i % 8);
        }
        "sig_bit_region" => {
            let r = Region::random(rng).range();
            let i = rng.gen_range(r.start * 8..r.end * 8);
            sig[i / 8] ^= 1 << (i % 8);
        }
        "sig_byte" => {
            let i = rng.gen_range(0..SIG_LEN);
            sig[i] = sig[i].wrapping_add(rng.gen_range(1..=255));
        }
        "sig_block_random" => {
            let r = Region::random(rng).range();
            let i = block_in(rng, r);
            rng.fill(&mut sig[i..i + N]);
        }
        "sig_block_zero" => {
            let r = Region::random(rng).range();
            let i = block_in(rng, r);
            sig[i..i + N].fill(0);
        }
        "sig_block_swap" => {
            // two different blocks of one region (chain elements, auth
            // nodes), or any two (always for R and FORS sk, one block each)
            let mut r = Region::random(rng).range();
            if r.len() == N || rng.gen_bool(0.3) {
                r = 0..SIG_LEN;
            }
            let (i, j) = two(rng, r.len() / N);
            let (i, j) = (r.start + i * N, r.start + j * N);
            for k in 0..N {
                sig.swap(i + k, j + k);
            }
        }
        "sig_block_dup" => {
            let (i, j) = two(rng, SIG_LEN / N);
            let (i, j) = (i * N, j * N);
            sig.copy_within(i..i + N, j);
        }
        "layer_swap" => {
            let (a, c) = two(rng, 7);
            let (a, c) = (HT_START + a * LAYER, HT_START + c * LAYER);
            for k in 0..LAYER {
                sig.swap(a + k, c + k);
            }
        }
        "fors_tree_swap" => {
            let (a, c) = two(rng, 14);
            let (a, c) = (FORS_START + a * FORS_TREE, FORS_START + c * FORS_TREE);
            for k in 0..FORS_TREE {
                sig.swap(a + k, c + k);
            }
        }
        "splice_sibling" | "splice_sibling_suffix" | "sibling_whole" => {
            let (_, sib_hash, sib) = b.siblings.choose(rng).expect("a sibling signature");
            if family == "sibling_whole" {
                // the sibling's signature for this digest, or this one's for the sibling's
                if rng.gen_bool(0.5) {
                    sig.copy_from_slice(sib);
                } else {
                    hash = *sib_hash;
                }
            } else {
                let parts = splice_parts();
                let p = parts.choose(rng).unwrap().clone();
                let r = if family == "splice_sibling" {
                    p
                } else {
                    p.start..SIG_LEN
                };
                sig[r.clone()].copy_from_slice(&sib[r]);
            }
        }
        "stranger_sig" => sig.copy_from_slice(b.stranger.2),
        "stranger_key" => key = b.stranger.0.to_vec(),
        "digest_bit" => {
            let i = rng.gen_range(0..256);
            hash[i / 8] ^= 1 << (i % 8);
        }
        "key_seed_bit" => {
            let i = rng.gen_range(0..128);
            key[i / 8] ^= 1 << (i % 8);
        }
        "key_root_bit" => {
            let i = rng.gen_range(128..256);
            key[i / 8] ^= 1 << (i % 8);
        }
        "ctx_bit" => {
            if key.len() > 32 {
                let i = rng.gen_range(32 * 8..key.len() * 8);
                key[i / 8] ^= 1 << (i % 8);
            } else {
                key.push(rng.r#gen());
            }
        }
        "ctx_append" => {
            if key.len() < 287 {
                key.push(rng.r#gen());
            } else {
                key.pop();
            }
        }
        "ctx_drop" => {
            if key.len() > 32 {
                key.pop();
            } else {
                key.push(0);
            }
        }
        "sig_len" => {
            let n = *[
                0usize,
                1,
                32,
                SIG_LEN - 1,
                SIG_LEN + 1,
                SIG_LEN + 32,
                SIG_LEN - 16,
            ]
            .choose(rng)
            .unwrap();
            sig.resize(n, 0);
            if n > SIG_LEN {
                sig[..SIG_LEN].copy_from_slice(b.sig);
            }
        }
        "key_len" => {
            let n = *[0usize, 1, 16, 31, 288, 289, 320].choose(rng).unwrap();
            let old = key.clone();
            key.resize(n, 0);
            let m = n.min(old.len());
            key[..m].copy_from_slice(&old[..m]);
        }
        _ => unreachable!(),
    }
    Case {
        family,
        key,
        hash,
        sig,
    }
}
