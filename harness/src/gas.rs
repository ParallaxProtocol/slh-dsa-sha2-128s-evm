//! Gas at the call boundary, where a caller forwards a fixed amount.
//!
//! The verifier calls SHA-256 with staticcall(gas(), 2, ...), which forwards
//! 63/64 of what is left: given too little, a hash call could fail while the
//! verifier goes on. What a caller needs is that whatever it forwards, the
//! call fails or answers right, and that forwarding VERIFY_GAS_BOUND always
//! answers. So, through a contract that forwards an exact amount
//! (evm::GAS_CALLER):
//!
//! - `need`: the least gas that answers right, found by bisection (which
//!   assumes the call succeeds at every amount above it; the checks below
//!   and `--gas-sweep` look at amounts below it);
//! - `check`: need within VERIFY_GAS_BOUND, the bound answering right, and
//!   amounts below need (the 16 just below, 16 at random) failing, or if
//!   one succeeds, answering right: fail-closed;
//! - `worst_case`: need for the forced worst-case copy (every chain at full
//!   length) at every context length, 0 to 255: what VERIFY_GAS_BOUND must
//!   cover, being what a caller forwards, not what the call uses;
//! - `sweep`: every amount from 0 to past need, for a few inputs.

use rand::Rng;
use revm::primitives::Address;

use crate::evm::{Evm, Through};

const HI: u64 = 4_000_000;

fn right(t: &Through, want: &[u8; 32]) -> bool {
    t.success && t.returned == 32 && t.word == *want
}

/// The least gas forwarded at which the call answers `want`, or None if
/// even HI doesn't.
pub fn need(evm: &mut Evm, target: Address, data: &[u8], want: &[u8; 32]) -> Option<u64> {
    if !right(&evm.call_with_gas(target, HI, data), want) {
        return None;
    }
    let (mut lo, mut hi) = (0u64, HI); // lo fails (or is 0), hi answers
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if right(&evm.call_with_gas(target, mid, data), want) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    Some(hi)
}

/// What `check` found: need, or what is wrong.
pub struct Checked {
    pub need: u64,
    pub problems: Vec<String>,
}

pub fn check(
    evm: &mut Evm,
    target: Address,
    data: &[u8],
    want: &[u8; 32],
    bound: u64,
    rng: &mut impl Rng,
) -> Checked {
    let mut problems = Vec::new();
    let Some(need) = need(evm, target, data, want) else {
        return Checked {
            need: 0,
            problems: vec![format!("never answers right, even with {HI} gas")],
        };
    };
    if need > bound {
        problems.push(format!(
            "needs {need} gas forwarded, over VERIFY_GAS_BOUND {bound}"
        ));
    }
    let at_bound = evm.call_with_gas(target, bound, data);
    if !right(&at_bound, want) {
        problems.push(format!("VERIFY_GAS_BOUND forwarded: {at_bound:?}"));
    }
    let mut below: Vec<u64> = (1..=16).filter_map(|d| need.checked_sub(d)).collect();
    below.extend((0..16).map(|_| rng.gen_range(0..need)));
    for g in below {
        let t = evm.call_with_gas(target, g, data);
        if t.success && !right(&t, want) {
            problems.push(format!(
                "{g} gas forwarded answered {:?} ({} bytes), not the answer",
                hex::encode(t.word),
                t.returned
            ));
        } else if t.success {
            problems.push(format!("{g} gas forwarded answered right, below the least found ({need}): gas-dependent success"));
        }
    }
    Checked { need, problems }
}

/// need for the worst-case copy at the context lengths `lens`, the copy
/// refusing every signature: (need by length, problems).
pub fn worst_case(
    evm: &mut Evm,
    bound: u64,
    rng: &mut impl Rng,
    lens: std::ops::Range<usize>,
) -> (Vec<u64>, Vec<String>) {
    let invalid = {
        let mut w = [0u8; 32];
        w[..4].copy_from_slice(&[0xff; 4]);
        w
    };
    let mut needs = Vec::new();
    let mut problems = Vec::new();
    let sig = vec![0x5a; 7856];
    for len in lens {
        let key: Vec<u8> = (0..32 + len).map(|i| (i * 31 + 7) as u8).collect();
        let data = crate::code::verify_call(&key, &[0x11; 32], &sig);
        let c = check(evm, crate::evm::WORST, &data, &invalid, bound, rng);
        problems.extend(
            c.problems
                .into_iter()
                .map(|p| format!("worst case, context of {len} bytes: {p}")),
        );
        needs.push(c.need);
    }
    (needs, problems)
}

/// Every amount in `from..to`: (amounts that answered wrong, amounts below
/// `need` that answered right, amounts at or over `need` that failed).
pub fn sweep(
    evm: &mut Evm,
    target: Address,
    data: &[u8],
    want: &[u8; 32],
    need: u64,
    range: std::ops::Range<u64>,
) -> (Vec<u64>, u64, Vec<u64>) {
    let (mut wrong, mut early, mut late) = (Vec::new(), 0, Vec::new());
    for g in range {
        let t = evm.call_with_gas(target, g, data);
        if t.success && !right(&t, want) {
            wrong.push(g);
        } else if right(&t, want) && g < need {
            early += 1;
        } else if !t.success && g >= need {
            late.push(g);
        }
    }
    (wrong, early, late)
}
