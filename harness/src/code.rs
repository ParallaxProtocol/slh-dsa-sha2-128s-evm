//! The verifier's deployed code from the forge build, checked against the
//! hash test/Verifier.t.sol pins, and what the coverage needs to know about
//! it: its instructions, its JUMPIs and its 35 WOTS+ chain blocks (the
//! template in script/check_chains.py).

use std::collections::HashMap;
use std::path::Path;

use tiny_keccak::{Hasher, Keccak};

pub fn keccak(data: &[u8]) -> [u8; 32] {
    let mut k = Keccak::v256();
    k.update(data);
    let mut out = [0u8; 32];
    k.finalize(&mut out);
    out
}

pub fn selector(sig: &str) -> [u8; 4] {
    keccak(sig.as_bytes())[..4].try_into().unwrap()
}

#[derive(Clone, Copy, Debug)]
pub enum ChainKind {
    /// Chains 0..31, 33, 34: PC ADD JUMP at `start`, the JUMP at start + 2.
    Regular { start: usize },
    /// Chain 32: PC PUSH1 20 ADD JUMPI, the JUMPI at start + 4.
    Checksum,
}

pub struct Code {
    pub bytes: Vec<u8>,
    /// PCs that start an instruction, with its opcode.
    pub instructions: Vec<(usize, u8)>,
    /// The JUMP (or chain 32's JUMPI) of each chain block: pc → (chain, kind).
    pub chain_jumps: HashMap<usize, (u8, ChainKind)>,
    /// The PCs inside a chain block (from its start to its last byte).
    pub chain_block_pcs: Vec<bool>,
}

fn push_len(op: u8) -> usize {
    if (0x60..=0x7f).contains(&op) {
        (op - 0x5f) as usize
    } else {
        0
    }
}

pub fn opname(op: u8) -> String {
    let s = match op {
        0x00 => "STOP",
        0x01 => "ADD",
        0x02 => "MUL",
        0x03 => "SUB",
        0x04 => "DIV",
        0x06 => "MOD",
        0x10 => "LT",
        0x11 => "GT",
        0x14 => "EQ",
        0x15 => "ISZERO",
        0x16 => "AND",
        0x17 => "OR",
        0x18 => "XOR",
        0x19 => "NOT",
        0x1a => "BYTE",
        0x1b => "SHL",
        0x1c => "SHR",
        0x30 => "ADDRESS",
        0x34 => "CALLVALUE",
        0x35 => "CALLDATALOAD",
        0x36 => "CALLDATASIZE",
        0x37 => "CALLDATACOPY",
        0x3d => "RETURNDATASIZE",
        0x3e => "RETURNDATACOPY",
        0x50 => "POP",
        0x51 => "MLOAD",
        0x52 => "MSTORE",
        0x53 => "MSTORE8",
        0x56 => "JUMP",
        0x57 => "JUMPI",
        0x58 => "PC",
        0x5a => "GAS",
        0x5b => "JUMPDEST",
        0xf3 => "RETURN",
        0xfa => "STATICCALL",
        0xfd => "REVERT",
        0xfe => "INVALID",
        0x60..=0x7f => return format!("PUSH{}", op - 0x5f),
        0x80..=0x8f => return format!("DUP{}", op - 0x7f),
        0x90..=0x9f => return format!("SWAP{}", op - 0x8f),
        _ => return format!("0x{op:02x}"),
    };
    s.to_string()
}

impl Code {
    /// Loads the deployed code from the forge artifact and checks it is the
    /// build test/Verifier.t.sol pins.
    pub fn load(root: &Path) -> Code {
        let bytes =
            deployed(&root.join("out/SlhDsaSha2_128sVerifier.yul/SlhDsaSha2_128sVerifier.json"));
        let pinned = pinned_hash(&root.join("test/Verifier.t.sol"));
        let have = hex::encode(keccak(&bytes));
        assert_eq!(
            have, pinned,
            "out/ isn't the pinned build (forge build first; the hash is test_BuildPinned's)"
        );
        Code::analyse(bytes)
    }

    pub fn analyse(bytes: Vec<u8>) -> Code {
        let mut instructions = Vec::new();
        let mut pc = 0;
        while pc < bytes.len() {
            instructions.push((pc, bytes[pc]));
            pc += 1 + push_len(bytes[pc]);
        }
        let mut chain_jumps = HashMap::new();
        let mut chain_block_pcs = vec![false; bytes.len()];
        for &(pc, _) in &instructions {
            let at = |i: usize| bytes.get(pc + i).copied();
            // PC ADD JUMP JUMPDEST PUSH1 0x57 MLOAD PUSH2 tp
            if [at(0), at(1), at(2), at(3), at(4), at(5), at(6), at(7)]
                == [
                    Some(0x58),
                    Some(0x01),
                    Some(0x56),
                    Some(0x5b),
                    Some(0x60),
                    Some(0x57),
                    Some(0x51),
                    Some(0x61),
                ]
            {
                let tp = ((at(8).unwrap() as usize) << 8) | at(9).unwrap() as usize;
                assert!(
                    tp >= 0xd6 && (tp - 0xd6) % 16 == 0,
                    "chain block at {pc} with T slot {tp:#x}"
                );
                let c = ((tp - 0xd6) / 16) as u8;
                assert!(c < 35 && c != 32, "chain block at {pc} for chain {c}");
                assert!(
                    chain_jumps
                        .insert(pc + 2, (c, ChainKind::Regular { start: pc }))
                        .is_none()
                );
                chain_block_pcs[pc..pc + 261].fill(true);
            }
            // PC PUSH1 20 ADD JUMPI
            if [at(0), at(1), at(2), at(3), at(4)]
                == [Some(0x58), Some(0x60), Some(20), Some(0x01), Some(0x57)]
            {
                assert!(
                    chain_jumps
                        .insert(pc + 4, (32, ChainKind::Checksum))
                        .is_none()
                );
                // 5 bytes, then 15 steps: h = 0 15 bytes, h = 1 16 (its
                // JUMPDEST), h = 2..13 15 each, h = 14 16 (PUSH2 tp), as
                // check_chains.py's chain32 assembles them: 232 in all,
                // ending with the last step's STATICCALL
                assert_eq!(at(231), Some(0xfa), "chain 32's block isn't 232 bytes");
                chain_block_pcs[pc..pc + 232].fill(true);
            }
        }
        let mut chains: Vec<u8> = chain_jumps.values().map(|v| v.0).collect();
        chains.sort();
        assert_eq!(
            chains,
            (0..35).collect::<Vec<u8>>(),
            "expected the 35 chain blocks of the template, once each"
        );
        Code {
            bytes,
            instructions,
            chain_jumps,
            chain_block_pcs,
        }
    }
}

fn artifact(path: &Path) -> serde_json::Value {
    let s = std::fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("{}: {e} (forge build first)", path.display()));
    serde_json::from_str(&s).unwrap()
}

pub fn deployed(path: &Path) -> Vec<u8> {
    let j = artifact(path);
    let s = j["deployedBytecode"]["object"]
        .as_str()
        .expect("deployedBytecode.object");
    hex::decode(s.trim_start_matches("0x")).unwrap()
}

/// Everleaf's reference behind the verifier's interface (test/Verifier.t.sol),
/// whose deployed code needs no constructor: no immutables.
pub fn everleaf(root: &Path) -> Vec<u8> {
    let path = root.join("out/Verifier.t.sol/EverleafVerifier.json");
    let j = artifact(&path);
    let imm = &j["deployedBytecode"]["immutableReferences"];
    assert!(
        imm.is_null() || imm.as_object().is_some_and(|o| o.is_empty()),
        "EverleafVerifier has immutables"
    );
    deployed(&path)
}

/// The forced worst-case copy's creation code (script/gen-test-copies.sh).
pub fn worst_creation(root: &Path) -> Vec<u8> {
    let path = root.join("test/utils/VerifierCopies.json");
    let j = artifact(&path);
    let s = j["worstCase"].as_str().expect("worstCase");
    hex::decode(s.trim_start_matches("0x")).unwrap()
}

fn pinned_hash(test: &Path) -> String {
    let s = std::fs::read_to_string(test).unwrap();
    let i = s
        .find("keccak256(address(slh).code),")
        .expect("test_BuildPinned's hash");
    let rest = &s[i..];
    let j = rest.find("0x").unwrap();
    rest[j + 2..j + 66].to_string()
}

// ---- ABI ----

fn word(n: usize) -> [u8; 32] {
    let mut w = [0u8; 32];
    w[24..].copy_from_slice(&(n as u64).to_be_bytes());
    w
}

fn tail(out: &mut Vec<u8>, b: &[u8]) {
    out.extend_from_slice(&word(b.len()));
    out.extend_from_slice(b);
    out.resize(out.len() + b.len().next_multiple_of(32) - b.len(), 0);
}

/// verify(bytes key, bytes32 hash, bytes signature), strictly encoded.
pub fn verify_call(key: &[u8], hash: &[u8; 32], sig: &[u8]) -> Vec<u8> {
    let mut out = selector("verify(bytes,bytes32,bytes)").to_vec();
    let key_padded = 32 + key.len().next_multiple_of(32);
    out.extend_from_slice(&word(0x60));
    out.extend_from_slice(hash);
    out.extend_from_slice(&word(0x60 + key_padded));
    tail(&mut out, key);
    tail(&mut out, sig);
    out
}

/// verifyInternal(bytes32 pk, bytes mPrime, bytes signature), strictly encoded.
pub fn verify_internal_call(pk: &[u8; 32], m_prime: &[u8], sig: &[u8]) -> Vec<u8> {
    let mut out = selector("verifyInternal(bytes32,bytes,bytes)").to_vec();
    let m_padded = 32 + m_prime.len().next_multiple_of(32);
    out.extend_from_slice(pk);
    out.extend_from_slice(&word(0x60));
    out.extend_from_slice(&word(0x60 + m_padded));
    tail(&mut out, m_prime);
    tail(&mut out, sig);
    out
}

/// validKey(bytes key).
pub fn valid_key_call(key: &[u8]) -> Vec<u8> {
    let mut out = selector("validKey(bytes)").to_vec();
    out.extend_from_slice(&word(0x20));
    tail(&mut out, key);
    out
}

/// What a call encoded another way must answer.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Expect {
    /// What the canonical encoding of the same arguments answers: the
    /// arguments are within the calldata, only laid out differently.
    Same,
    /// The invalid answer (never a revert): an offset or length out of
    /// range, or an argument not within the calldata.
    Invalid,
}

fn put_word(buf: &mut [u8], at: usize, w: &[u8; 32]) {
    buf[at..at + 32].copy_from_slice(w);
}

fn big(n: usize, high: u8) -> [u8; 32] {
    let mut w = word(n);
    w[0] = high;
    w
}

/// verify's arguments laid out at `k_at` and `s_at` (from the end of the
/// selector) in `total` bytes of `fill`, the head pointing at them.
fn layout(
    key: &[u8],
    hash: &[u8; 32],
    sig: &[u8],
    k_at: usize,
    s_at: usize,
    total: usize,
    fill: &mut impl FnMut() -> u8,
) -> Vec<u8> {
    let mut args: Vec<u8> = (0..total).map(|_| fill()).collect();
    put_word(&mut args, 0, &word(k_at));
    args[32..64].copy_from_slice(hash);
    put_word(&mut args, 64, &word(s_at));
    put_word(&mut args, k_at, &word(key.len()));
    args[k_at + 32..k_at + 32 + key.len()].copy_from_slice(key);
    put_word(&mut args, s_at, &word(sig.len()));
    args[s_at + 32..s_at + 32 + sig.len()].copy_from_slice(sig);
    let mut out = selector("verify(bytes,bytes32,bytes)").to_vec();
    out.extend_from_slice(&args);
    out
}

pub const ENCODINGS: &[&str] = &[
    "enc_gaps",
    "enc_reordered",
    "enc_dirty_tail",
    "enc_key_offset_high",
    "enc_sig_offset_high",
    "enc_key_length_high",
    "enc_sig_length_off",
    "enc_sig_past_end",
    "enc_key_past_end",
    "enc_short",
];

/// verify's call for these arguments, encoded otherwise than strictly.
pub fn verify_call_variant(
    rng: &mut impl rand::Rng,
    key: &[u8],
    hash: &[u8; 32],
    sig: &[u8],
) -> (&'static str, Vec<u8>, Expect) {
    use rand::{Rng, SeedableRng};
    let name = ENCODINGS[rng.gen_range(0..ENCODINGS.len())];
    // the junk bytes from a generator of their own, seeded from rng, so a
    // run is the same for the same seed
    let mut junk = rand_chacha::ChaCha8Rng::seed_from_u64(rng.r#gen());
    let mut fill = move || junk.r#gen::<u8>();
    let canon = verify_call(key, hash, sig);
    let k_canon = 0x60;
    let s_canon = 0x60 + 32 + key.len().next_multiple_of(32);
    let (k, s) = (key.len(), sig.len());
    let mut g = |n: usize| rng.gen_range(0..n);
    match name {
        // unaligned gaps of junk before and between the arguments, and after
        "enc_gaps" => {
            let k_at = 96 + g(70);
            let s_at = k_at + 32 + k + g(70);
            let total = s_at + 32 + s + g(70);
            (
                name,
                layout(key, hash, sig, k_at, s_at, total, &mut fill),
                Expect::Same,
            )
        }
        // the signature first
        "enc_reordered" => {
            let s_at = 96 + g(40);
            let k_at = s_at + 32 + s + g(40);
            let total = k_at + 32 + k;
            (
                name,
                layout(key, hash, sig, k_at, s_at, total, &mut fill),
                Expect::Same,
            )
        }
        // the canonical offsets, with junk in the padding and after the end
        "enc_dirty_tail" => {
            let total = s_canon + 32 + s + 1 + g(100);
            (
                name,
                layout(key, hash, sig, k_canon, s_canon, total, &mut fill),
                Expect::Same,
            )
        }
        "enc_key_offset_high" => {
            let mut c = canon;
            c[4..36].copy_from_slice(&big(k_canon, 1 << g(8)));
            (name, c, Expect::Invalid)
        }
        "enc_sig_offset_high" => {
            let mut c = canon;
            c[68..100].copy_from_slice(&big(s_canon, 1 << g(8)));
            (name, c, Expect::Invalid)
        }
        // a key length word over 2^32 whose low bits are the real length
        "enc_key_length_high" => {
            let mut c = canon;
            let at = 4 + k_canon;
            c[at..at + 32].copy_from_slice(&big(k, 1 << g(8)));
            (name, c, Expect::Invalid)
        }
        // the signature's length word off by a little, its bytes all there
        "enc_sig_length_off" => {
            let mut c = canon;
            let at = 4 + s_canon;
            let n = if g(2) == 0 {
                s.wrapping_sub(1 + g(16))
            } else {
                s + 1 + g(16)
            };
            c[at..at + 32].copy_from_slice(&word(n));
            c.resize(c.len() + 64, 0);
            (name, c, Expect::Invalid)
        }
        // the calldata ends before the signature does
        "enc_sig_past_end" => {
            let mut c = canon;
            c.truncate(4 + s_canon + 32 + s - 1 - g(s.clamp(1, 64)));
            (name, c, Expect::Invalid)
        }
        // the key last, and cut short: when it ends in zero bytes, often by
        // only those, which reading past the end would give back
        "enc_key_past_end" => {
            let s_at = 96;
            let k_at = s_at + 32 + s;
            let mut c = layout(key, hash, sig, k_at, s_at, k_at + 32 + k, &mut fill);
            let zeros = key.iter().rev().take_while(|&&b| b == 0).count().min(k);
            let cut = if zeros > 0 && g(2) == 0 {
                1 + g(zeros)
            } else {
                1 + g(k.clamp(1, 32))
            };
            c.truncate(c.len() - cut);
            (name, c, Expect::Invalid)
        }
        // the selector and a little junk
        _ => {
            let n = g(100);
            let mut c = selector("verify(bytes,bytes32,bytes)").to_vec();
            c.extend((0..n).map(|_| fill()));
            (name, c, Expect::Invalid)
        }
    }
}

pub fn gas_bound_call() -> Vec<u8> {
    selector("VERIFY_GAS_BOUND()").to_vec()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The encodings are Foundry's (cast), byte for byte.
    #[test]
    fn calldata_matches_cast() {
        let cast = |args: &[&str]| {
            let o = std::process::Command::new("cast")
                .arg("calldata")
                .args(args)
                .output()
                .expect("cast (Foundry)");
            String::from_utf8(o.stdout).unwrap().trim().to_string()
        };
        let h = |b: &[u8]| format!("0x{}", hex::encode(b));
        for (k, s) in [
            (51usize, 40usize),
            (32, 7856),
            (287, 7856),
            (0, 0),
            (64, 33),
        ] {
            let key = vec![0x11u8; k];
            let sig = vec![0x33u8; s];
            let hash = [0x22u8; 32];
            assert_eq!(
                h(&verify_call(&key, &hash, &sig)),
                cast(&["verify(bytes,bytes32,bytes)", &h(&key), &h(&hash), &h(&sig)])
            );
            assert_eq!(
                h(&verify_internal_call(&hash, &key, &sig)),
                cast(&[
                    "verifyInternal(bytes32,bytes,bytes)",
                    &h(&hash),
                    &h(&key),
                    &h(&sig)
                ])
            );
            assert_eq!(
                h(&valid_key_call(&key)),
                cast(&["validKey(bytes)", &h(&key)])
            );
        }
        assert_eq!(h(&gas_bound_call()), cast(&["VERIFY_GAS_BOUND()"]));
    }
}
