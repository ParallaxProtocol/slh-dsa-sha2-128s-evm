//! Raw calldata: arbitrary bytes, not encodings of chosen arguments, each
//! judged by an independent decoder of its own.
//!
//! `expect` decodes calldata as the verifier's header and comments state
//! the rules, written here apart from the Yul: the selector is the first 4
//! bytes (zero padded); a word read past the calldata's end reads zeros, an
//! offset wraps modulo 2^256 as EVM arithmetic does.
//!
//! - verify(bytes key, bytes32 hash, bytes sig): the key's and signature's
//!   offset words under 2^32, the key 32 to 287 bytes, the signature's
//!   length word 7,856, each argument ending within the calldata; then
//!   0x024ad318 exactly when slh_verify accepts (key = PK ‖ ctx), else
//!   0xffffffff. Never a revert.
//! - verifyInternal(bytes32 pk, bytes mPrime, bytes sig): each `bytes`
//!   argument's offset word under 2^32, its length word under 2^32, and its
//!   data within the calldata (or it is refused); the signature 7,856
//!   bytes, M′ under 2^16; then 1 exactly when slh_verify_internal accepts,
//!   else 0.
//! - validKey(bytes key): 1 exactly when the key decodes as above and is 32
//!   to 287 bytes.
//! - VERIFY_GAS_BOUND(): 950,000.
//! - anything else, or a call with value: a revert.
//!
//! The accept/refuse decision is RustCrypto's (refs.rs). `generate` lays
//! out a signed case's arguments at random offsets in random bytes, with
//! offsets and lengths often at or near the rules' limits, arguments
//! overlapping or cut short, so both answers and every rule are reached.

use rand::Rng;
use revm::primitives::U256;

use crate::code::selector;
use crate::refs;

/// What a call must do.
#[derive(Clone, Debug, PartialEq)]
pub enum Want {
    Revert,
    Word([u8; 32]),
}

pub const MAGIC: [u8; 4] = [0x02, 0x4a, 0xd3, 0x18];

fn magic_word(a: [u8; 4]) -> [u8; 32] {
    let mut w = [0u8; 32];
    w[..4].copy_from_slice(&a);
    w
}

fn bool_word(b: bool) -> [u8; 32] {
    let mut w = [0u8; 32];
    w[31] = b as u8;
    w
}

/// calldataload(i): 32 bytes from i, zeros past the end.
fn load(cd: &[u8], i: U256) -> U256 {
    let mut w = [0u8; 32];
    if i < U256::from(cd.len()) {
        let i = i.to::<usize>();
        let n = (cd.len() - i).min(32);
        w[..n].copy_from_slice(&cd[i..i + n]);
    }
    U256::from_be_bytes(w)
}

/// calldatacopy's bytes: `len` from `off`, zeros past the end (the rules
/// only take arguments within the calldata, so this pads nothing then).
fn bytes_of(cd: &[u8], off: U256, len: U256) -> Vec<u8> {
    let (o, l) = (off.to::<usize>(), len.to::<usize>());
    (o..o + l)
        .map(|i| cd.get(i).copied().unwrap_or(0))
        .collect()
}

const TWO32: U256 = U256::from_limbs([1 << 32, 0, 0, 0]);

/// A `bytes` argument whose offset word is at `head`: its data's offset and
/// length, or None if it isn't encoded within the calldata.
fn bytes_arg(cd: &[u8], head: u64) -> Option<(U256, U256)> {
    let rel = load(cd, U256::from(head));
    if rel >= TWO32 {
        return None;
    }
    let off = rel + U256::from(36u64);
    let len = load(cd, off - U256::from(32u64));
    if len >= TWO32 || off + len > U256::from(cd.len()) {
        return None;
    }
    Some((off, len))
}

/// Which entry point, and whether the reference accepted (None: no
/// verification ran).
pub struct Judged {
    pub want: Want,
    pub entry: &'static str,
    pub accepted: Option<bool>,
}

pub fn expect(cd: &[u8], value: u64) -> Judged {
    let sel = load(cd, U256::ZERO) >> 224;
    let is = |s: &str| sel == U256::from(u32::from_be_bytes(selector(s)));
    if value != 0 {
        return Judged {
            want: Want::Revert,
            entry: "with_value",
            accepted: None,
        };
    }
    let cds = U256::from(cd.len());
    if is("verify(bytes,bytes32,bytes)") {
        let k_rel = load(cd, U256::from(4u64));
        let s_rel = load(cd, U256::from(0x44u64));
        let refused = Judged {
            want: Want::Word(magic_word([0xff; 4])),
            entry: "verify",
            accepted: None,
        };
        if k_rel >= TWO32 || s_rel >= TWO32 {
            return refused;
        }
        let (k_off, s_off) = (k_rel + U256::from(0x24u64), s_rel + U256::from(0x24u64));
        let k_len = load(cd, k_rel + U256::from(4u64));
        let s_len = load(cd, s_rel + U256::from(4u64));
        if k_len < U256::from(32u64)
            || k_len > U256::from(287u64)
            || s_len != U256::from(refs::SIG_LEN)
            || k_off + k_len > cds
            || s_off + U256::from(refs::SIG_LEN) > cds
        {
            return refused;
        }
        let key = bytes_of(cd, k_off, k_len);
        let hash = load(cd, U256::from(0x24u64)).to_be_bytes::<32>();
        let sig = bytes_of(cd, s_off, U256::from(refs::SIG_LEN));
        let ok = refs::rc_verify(&key[..32], &hash, &key[32..], &sig);
        let a = if ok { MAGIC } else { [0xff; 4] };
        return Judged {
            want: Want::Word(magic_word(a)),
            entry: "verify",
            accepted: Some(ok),
        };
    }
    if is("verifyInternal(bytes32,bytes,bytes)") {
        let m = bytes_arg(cd, 0x24);
        let s = bytes_arg(cd, 0x44);
        return match (m, s) {
            (Some((m_off, m_len)), Some((s_off, s_len)))
                if s_len == U256::from(refs::SIG_LEN) && m_len < U256::from(0x10000u64) =>
            {
                let pk = load(cd, U256::from(4u64)).to_be_bytes::<32>();
                let ok = refs::rc_verify_internal(
                    &pk,
                    &bytes_of(cd, m_off, m_len),
                    &bytes_of(cd, s_off, s_len),
                );
                Judged {
                    want: Want::Word(bool_word(ok)),
                    entry: "verifyInternal",
                    accepted: Some(ok),
                }
            }
            _ => Judged {
                want: Want::Word(bool_word(false)),
                entry: "verifyInternal",
                accepted: None,
            },
        };
    }
    if is("validKey(bytes)") {
        let ok = matches!(bytes_arg(cd, 4), Some((_, l)) if l >= U256::from(32u64) && l <= U256::from(287u64));
        return Judged {
            want: Want::Word(bool_word(ok)),
            entry: "validKey",
            accepted: None,
        };
    }
    if is("VERIFY_GAS_BOUND()") {
        return Judged {
            want: Want::Word(U256::from(950_000u64).to_be_bytes::<32>()),
            entry: "gas_bound",
            accepted: None,
        };
    }
    Judged {
        want: Want::Revert,
        entry: "unknown",
        accepted: None,
    }
}

// ---- Generating ----

/// The material a raw call can embed: a signed case.
pub struct Material<'a> {
    pub key: &'a [u8],
    pub hash: [u8; 32],
    pub sig: &'a [u8],
}

fn word_n(n: U256) -> [u8; 32] {
    n.to_be_bytes::<32>()
}

/// A length word: the true one mostly, else one at or near a limit.
fn length(rng: &mut impl Rng, real: usize) -> U256 {
    match rng.gen_range(0..12) {
        0..=6 => U256::from(real),
        7 => U256::from(real).wrapping_add(U256::from(rng.gen_range(1..4u64))),
        8 => U256::from(real).wrapping_sub(U256::from(rng.gen_range(1..4u64))),
        9 => U256::from([0u64, 31, 32, 287, 288, 0xffff, 0x10000, 7855, 7857][rng.gen_range(0..9)]),
        10 => U256::from(real) + (U256::from(1u64) << (32 + rng.gen_range(0..224))),
        _ => U256::MAX - U256::from(rng.gen_range(0..64u64)),
    }
}

/// An offset word for data placed at `at` (from the end of the selector),
/// mostly true, else out of range or pointing elsewhere.
fn offset(rng: &mut impl Rng, at: usize) -> U256 {
    match rng.gen_range(0..14) {
        0..=10 => U256::from(at),
        11 => U256::from(at) + (U256::from(1u64) << (32 + rng.gen_range(0..224))),
        12 => U256::from(0xffff_ffffu64 - rng.gen_range(0..4u64)),
        _ => U256::from(rng.gen_range(0..at.max(1))),
    }
}

fn put(buf: &mut Vec<u8>, at: usize, b: &[u8]) {
    if buf.len() < at + b.len() {
        buf.resize(at + b.len(), 0);
    }
    buf[at..at + b.len()].copy_from_slice(b);
}

/// A position for an argument's length word, past the head, sometimes
/// overlapping what is already there.
fn place(rng: &mut impl Rng, used: usize) -> usize {
    match rng.gen_range(0..4) {
        0 => 96 + rng.gen_range(0..64),
        1 => rng.gen_range(0..used.max(97)),
        _ => used + rng.gen_range(0..80),
    }
}

/// Raw calldata for one of the entry points, or none of them, built from a
/// signed case: its family and its bytes, and the call's value.
pub fn generate(rng: &mut impl Rng, m: &Material) -> (&'static str, Vec<u8>, u64) {
    // the key last, the calldata cut within its trailing zero bytes: read
    // with zero padding it would verify, so only the rule that the key ends
    // within the calldata refuses it
    let zeros = m.key[32..].iter().rev().take_while(|&&b| b == 0).count();
    if zeros > 0 && rng.gen_range(0..8) == 0 {
        let mut cd = selector("verify(bytes,bytes32,bytes)").to_vec();
        let s_at = 96 + rng.gen_range(0..40);
        let k_at = s_at + 32 + m.sig.len() + rng.gen_range(0..40);
        let mut args = vec![0u8; k_at + 32 + m.key.len()];
        put(&mut args, 0, &word_n(U256::from(k_at)));
        put(&mut args, 32, &m.hash);
        put(&mut args, 64, &word_n(U256::from(s_at)));
        put(&mut args, s_at, &word_n(U256::from(m.sig.len())));
        put(&mut args, s_at + 32, m.sig);
        put(&mut args, k_at, &word_n(U256::from(m.key.len())));
        put(&mut args, k_at + 32, m.key);
        args.truncate(args.len() - rng.gen_range(1..=zeros));
        cd.extend_from_slice(&args);
        return ("raw_verify_cut", cd, 0);
    }
    let pick = rng.gen_range(0..100);
    let mut cd: Vec<u8> = Vec::new();
    let junk = rng.gen_bool(0.5);
    let filler = |n: usize, rng: &mut dyn rand::RngCore| -> Vec<u8> {
        let mut v = vec![0u8; n];
        if junk {
            rng.fill_bytes(&mut v);
        }
        v
    };
    let (family, sel): (&'static str, Vec<u8>) = match pick {
        0..=44 => (
            "raw_verify",
            selector("verify(bytes,bytes32,bytes)").to_vec(),
        ),
        45..=69 => (
            "raw_internal",
            selector("verifyInternal(bytes32,bytes,bytes)").to_vec(),
        ),
        70..=79 => ("raw_valid_key", selector("validKey(bytes)").to_vec()),
        80..=83 => ("raw_gas_bound", selector("VERIFY_GAS_BOUND()").to_vec()),
        84..=93 => ("raw_selector", (0..4).map(|_| rng.r#gen()).collect()),
        _ => (
            "raw_short",
            (0..rng.gen_range(0..4)).map(|_| rng.r#gen()).collect(),
        ),
    };
    if family == "raw_short" {
        return (family, sel, 0);
    }
    let pre = rng.gen_range(0..200);
    let mut args = filler(96 + pre, rng);
    let mut used = 96;
    // the head: three words, then the arguments in a random order
    let pk32: [u8; 32] = m.key[..32].try_into().unwrap();
    let mut m_prime = vec![0u8, (m.key.len() - 32) as u8];
    m_prime.extend_from_slice(&m.key[32..]);
    m_prime.extend_from_slice(&m.hash);
    let mut sig = m.sig.to_vec();
    if rng.gen_bool(0.2) {
        let i = rng.gen_range(0..sig.len());
        sig[i] ^= 1 << rng.gen_range(0..8);
    }
    let datas: Vec<(usize, Vec<u8>)> = match family {
        "raw_verify" => {
            put(&mut args, 32, &m.hash);
            vec![(0, m.key.to_vec()), (64, sig)]
        }
        "raw_internal" => {
            put(&mut args, 0, &pk32);
            vec![(32, m_prime), (64, sig)]
        }
        "raw_valid_key" => {
            let mut k = m.key.to_vec();
            k.resize(rng.gen_range(0..300), 0x5a);
            vec![(0, k)]
        }
        _ => vec![],
    };
    let mut order: Vec<usize> = (0..datas.len()).collect();
    if rng.gen_bool(0.5) {
        order.reverse();
    }
    for i in order {
        let (head, data) = &datas[i];
        let at = place(rng, used);
        let len = length(rng, data.len());
        put(&mut args, *head, &word_n(offset(rng, at)));
        put(&mut args, at, &word_n(len));
        put(&mut args, at + 32, data);
        used = used.max(at + 32 + data.len());
    }
    // a tail, or the calldata cut short
    match rng.gen_range(0..6) {
        0 => {
            let cut = rng.gen_range(1..=64.min(args.len()));
            args.truncate(args.len() - cut);
        }
        1 | 2 => {
            let n = rng.gen_range(0..100);
            let t = filler(n, rng);
            args.extend_from_slice(&t);
        }
        _ => {}
    }
    cd.extend_from_slice(&sel);
    cd.extend_from_slice(&args);
    let value = if rng.gen_range(0..50) == 0 {
        1 + rng.gen_range(0..1000)
    } else {
        0
    };
    (family, cd, value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::code;

    /// The decoder takes the canonical encodings as the ABI does.
    #[test]
    fn canonical_decodes() {
        let key = [7u8; 40];
        let sig = vec![1u8; refs::SIG_LEN];
        let hash = [3u8; 32];
        let j = expect(&code::verify_call(&key, &hash, &sig), 0);
        assert_eq!(j.entry, "verify");
        assert_eq!(j.accepted, Some(false));
        let j = expect(&code::verify_call(&key[..31], &hash, &sig), 0);
        assert_eq!(j.accepted, None);
        let j = expect(&code::verify_internal_call(&hash, &key, &sig), 0);
        assert_eq!((j.entry, j.accepted), ("verifyInternal", Some(false)));
        assert_eq!(
            expect(&code::valid_key_call(&key), 0).want,
            Want::Word(bool_word(true))
        );
        assert_eq!(
            expect(&code::valid_key_call(&[0u8; 288]), 0).want,
            Want::Word(bool_word(false))
        );
        assert_eq!(expect(&code::gas_bound_call(), 0).entry, "gas_bound");
        assert_eq!(expect(&[], 0).want, Want::Revert);
        assert_eq!(expect(&code::gas_bound_call(), 5).want, Want::Revert);
    }
}
