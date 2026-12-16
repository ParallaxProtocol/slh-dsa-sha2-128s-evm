//! Signatures whose first layer's WOTS+ checksum takes a rare digit.
//!
//! Chain 33 is the checksum's middle nibble, and an honest signature's
//! checksum is near 240 (32 digits averaging 7.5), so most of its 16
//! entries are rare: digit 7 wants a checksum of 0x70..0x7F or
//! 0x170..0x17F, some 5 standard deviations out. Sampling doesn't reach
//! them; these searches do.
//!
//! - Refused inputs (`refused`): a valid signature with its R changed until
//!   the FORS key its digest leads to has the digit. About 200 hashes a try.
//! - Valid signatures (`valid`, run once by `--grind-valid FILE`): the
//!   randomizer searched until the signature's own FORS key has the digit.
//!   Each try is a FORS key generation (14 trees of 4,096 leaves), so this
//!   is minutes on all cores, and its results are kept as vectors
//!   (vectors/chain33.json) that every run signs again and checks.
//! - A valid signature ending in a zero byte (`zero_tail`), for the bound
//!   on the signature's end: see Vector::zero_tail.

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha12Rng;
use serde::{Deserialize, Serialize};

use crate::fips205;

/// A valid signature to make again: RustCrypto's (or any signer's) for this
/// key, context, digest and randomizer.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Vector {
    pub note: String,
    pub seed: String,
    pub ctx: String,
    pub digest: String,
    pub opt_rand: String,
    /// The first layer's digit of chain 33 it was searched for, if that.
    #[serde(default)]
    pub chain33: Option<u8>,
    /// Searched for its last byte being 0: cut from the calldata, the
    /// verifier must refuse it, though calldataload past the end would give
    /// the same signature back.
    #[serde(default)]
    pub zero_tail: bool,
}

/// A valid signature whose last byte is 0 (one in 256), on all cores. A new
/// key every try: the last byte is the top layer's highest authentication
/// node's, which under one key takes only two values.
pub fn zero_tail(seed: u64) -> Vector {
    let found: std::sync::Mutex<Option<Vector>> = Default::default();
    let done = AtomicBool::new(false);
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    std::thread::scope(|s| {
        for t in 0..threads {
            let (found, done) = (&found, &done);
            s.spawn(move || {
                let mut rng = ChaCha12Rng::seed_from_u64(seed ^ 0x7a11 ^ ((t as u64) << 40));
                let ctx = b"parallax/account/v1";
                while !done.load(Ordering::Relaxed) {
                    let key: [u8; 48] = std::array::from_fn(|_| rng.r#gen());
                    let k = crate::refs::Key::new(key);
                    let digest: [u8; 32] = rng.r#gen();
                    let opt_rand: [u8; 16] = rng.r#gen();
                    let sig = crate::refs::rc_sign(&k, &digest, ctx, &opt_rand);
                    if sig[sig.len() - 1] == 0 && !done.swap(true, Ordering::Relaxed) {
                        *found.lock().unwrap() = Some(Vector {
                            note: "a valid signature ending in a zero byte".into(),
                            seed: format!("0x{}", hex::encode(key)),
                            ctx: format!("0x{}", hex::encode(ctx)),
                            digest: format!("0x{}", hex::encode(digest)),
                            opt_rand: format!("0x{}", hex::encode(opt_rand)),
                            chain33: None,
                            zero_tail: true,
                        });
                    }
                }
            });
        }
    });
    found.into_inner().unwrap().unwrap()
}

/// Changes R in `sig` until the first layer's chain 33 digit is `want`, or
/// gives up after `tries`. The FORS part stays: the digest picks new leaves
/// and the FORS key comes out a hash of them, as random as any.
pub fn refused(
    rng: &mut impl Rng,
    pk: &[u8],
    ctx: &[u8],
    hash: &[u8],
    sig: &mut [u8],
    want: u8,
    tries: u64,
) -> bool {
    for _ in 0..tries {
        rng.fill(&mut sig[..fips205::N]);
        if fips205::layer0_digits(pk, ctx, hash, sig)[33] == want {
            return true;
        }
    }
    false
}

/// Searches, on all cores, for valid signatures whose first layer's chain 33
/// digit is each of `targets`, under one key per target.
pub fn valid(targets: &[u8], seed: u64) -> Vec<Vector> {
    let found: Arc<std::sync::Mutex<Vec<Vector>>> = Default::default();
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    let tries = AtomicU64::new(0);
    let t0 = std::time::Instant::now();
    for &want in targets {
        let done = AtomicBool::new(false);
        std::thread::scope(|s| {
            for t in 0..threads {
                let (found, done, tries) = (found.clone(), &done, &tries);
                s.spawn(move || {
                    let mut rng =
                        ChaCha12Rng::seed_from_u64(seed ^ ((want as u64) << 32) ^ t as u64);
                    let key: [u8; 48] = std::array::from_fn(|_| rng.r#gen());
                    let pk = crate::refs::Key::new(key).pk;
                    let s = fips205::Seeded::new(&key[32..]);
                    let ctx = b"parallax/account/v1";
                    while !done.load(Ordering::Relaxed) {
                        let digest: [u8; 32] = rng.r#gen();
                        let opt_rand: [u8; 16] = rng.r#gen();
                        let mut m = vec![0u8, ctx.len() as u8];
                        m.extend_from_slice(ctx);
                        m.extend_from_slice(&digest);
                        let r = fips205::prf_msg(&key[16..32], &opt_rand, &m);
                        let (_, idx_tree, idx_leaf) = fips205::digest(&r, &pk, &m);
                        let fors_pk = fips205::fors_pk_keygen(&s, &key[..16], idx_tree, idx_leaf);
                        tries.fetch_add(1, Ordering::Relaxed);
                        if fips205::wots_digits(&fors_pk)[33] == want
                            && !done.swap(true, Ordering::Relaxed)
                        {
                            let csum: u32 = 480
                                - fips205::wots_digits(&fors_pk)[..32]
                                    .iter()
                                    .map(|&d| d as u32)
                                    .sum::<u32>();
                            found.lock().unwrap().push(Vector {
                                note: format!(
                                    "chain 33 digit {want} in layer 0 (checksum {csum:#x})"
                                ),
                                seed: format!("0x{}", hex::encode(key)),
                                ctx: format!("0x{}", hex::encode(ctx)),
                                digest: format!("0x{}", hex::encode(digest)),
                                opt_rand: format!("0x{}", hex::encode(opt_rand)),
                                chain33: Some(want),
                                zero_tail: false,
                            });
                        }
                    }
                });
            }
        });
        eprintln!(
            "  digit {want}: found after {} tries in all, {:.0} s",
            tries.load(Ordering::Relaxed),
            t0.elapsed().as_secs_f64()
        );
    }
    let mut v = found.lock().unwrap().clone();
    v.sort_by_key(|x| x.chain33);
    v
}
