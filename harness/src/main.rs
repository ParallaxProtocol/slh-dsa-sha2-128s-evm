//! Differential and coverage harness for the SLH-DSA-SHA2-128s verifier.
//!
//! Signs random keys, contexts and digests with three independent signers
//! (RustCrypto, OpenSSL, circl), checks they give the same bytes, then runs
//! every signature, unchanged and mutated, through the verifier's deployed
//! code in revm and through four references (RustCrypto, OpenSSL, circl, and
//! Everleaf's Solidity library in the same EVM). Any disagreement, any call
//! that doesn't return one of the two answers, and any call over
//! VERIFY_GAS_BOUND is a finding, saved for replay. Alongside, it records
//! the verifier's coverage: every instruction, both directions of every
//! JUMPI, and every (layer, chain, digit) entry into the WOTS+ chain code,
//! for accepted and refused signatures apart.
//!
//! Each valid signature also seeds R raw calls (raw.rs): arbitrary calldata
//! for every entry point, offsets and lengths at the decoding rules' limits,
//! arguments overlapping or cut short, judged by an independent decoder of
//! the rules the verifier states.
//!
//!     cargo run --release -- [--keys N] [--sigs-per-key S] [--mutants M] [--seed X]
//!                            [--everleaf-every E] [--internal-every I]
//!                            [--cross-sign-every C] [--raw R] [--report FILE] [--require-coverage]
//!
//! from harness/, after `forge build` and `make tools` at the root, or
//! `make diff` there. Exits 1 on a finding, 2 on a coverage shortfall
//! (with --require-coverage; see Coverage::shortfalls).

mod code;
mod evm;
mod fips205;
mod gas;
mod grind;
mod mutate;
mod raw;
mod refs;

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha12Rng;
use serde::Serialize;

use code::Code;
use mutate::{Base, Case};
use refs::{Circl, Key};

const MAGIC: [u8; 4] = [0x02, 0x4a, 0xd3, 0x18];
const INVALID: [u8; 4] = [0xff; 4];

fn answer_word(a: [u8; 4]) -> Vec<u8> {
    let mut w = vec![0u8; 32];
    w[..4].copy_from_slice(&a);
    w
}

struct Opts {
    root: PathBuf,
    keys: u64,
    sigs_per_key: usize,
    mutants: usize,
    raw: usize,
    seed: u64,
    everleaf_every: u64,
    internal_every: u64,
    cross_sign_every: u64,
    report: PathBuf,
    findings_dir: PathBuf,
    require_coverage: bool,
    vectors: PathBuf,
    grind_valid: Option<PathBuf>,
    grind_zero_tail: Option<PathBuf>,
    mutation_score: u64,
    gas_sweep: bool,
}

fn opts() -> Opts {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut o = Opts {
        root: here.parent().unwrap().to_path_buf(),
        keys: 48,
        sigs_per_key: 3,
        mutants: 200,
        raw: 8,
        seed: 1,
        everleaf_every: 8,
        internal_every: 4,
        cross_sign_every: 4,
        report: here.join("out/report.json"),
        findings_dir: here.join("out/findings"),
        require_coverage: false,
        vectors: here.join("vectors/chain33.json"),
        grind_valid: None,
        grind_zero_tail: None,
        mutation_score: 0,
        gas_sweep: false,
    };
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--require-coverage" || args[i] == "--gas-sweep" {
            if args[i] == "--gas-sweep" {
                o.gas_sweep = true;
            } else {
                o.require_coverage = true;
            }
            i += 1;
            continue;
        }
        let v = args
            .get(i + 1)
            .unwrap_or_else(|| panic!("{} needs a value", args[i]));
        let num = || {
            v.parse::<u64>()
                .unwrap_or_else(|_| panic!("{}: not a number: {v}", args[i]))
        };
        match args[i].as_str() {
            "--keys" => o.keys = num(),
            "--sigs-per-key" => o.sigs_per_key = num().max(2) as usize,
            "--mutants" => o.mutants = num() as usize,
            "--raw" => o.raw = num() as usize,
            "--seed" => o.seed = num(),
            "--everleaf-every" => o.everleaf_every = num().max(1),
            "--internal-every" => o.internal_every = num().max(1),
            "--cross-sign-every" => o.cross_sign_every = num().max(1),
            "--report" => o.report = PathBuf::from(v),
            "--root" => o.root = PathBuf::from(v),
            "--vectors" => o.vectors = PathBuf::from(v),
            "--grind-valid" => o.grind_valid = Some(PathBuf::from(v)),
            "--grind-zero-tail" => o.grind_zero_tail = Some(PathBuf::from(v)),
            "--mutation-score" => o.mutation_score = num(),
            a => panic!("unknown option {a}"),
        }
        i += 2;
    }
    o
}

#[derive(Serialize, Clone, Debug)]
struct Finding {
    what: String,
    /// for a raw call, its calldata (and value), in place of key, hash, sig
    #[serde(skip_serializing_if = "String::is_empty")]
    calldata: String,
    family: String,
    key: String,
    hash: String,
    sig: String,
    yul: String,
    references: Vec<(String, bool)>,
    gas: u64,
}

/// Chain entries: [layer][chain][digit][refused, accepted].
type ChainHits = Vec<[[[u64; 2]; 16]; 35]>;

struct Tally {
    pc_hits: Vec<u64>,
    jumpi: Vec<[u64; 2]>,
    chains: ChainHits,
    /// family → [cases, accepted]
    families: std::collections::BTreeMap<String, [u64; 2]>,
    findings: Vec<Finding>,
    max_gas_valid: u64,
    max_gas_any: u64,
    everleaf_runs: u64,
    internal_runs: u64,
    cross_signed: u64,
    gas_checked: u64,
    /// the most gas a caller had to forward, for an accepted signature and
    /// for any input, and the most that exceeded the gas the call used
    need_accepted: u64,
    need_any: u64,
    need_over_used: u64,
}

impl Tally {
    fn new(n: usize) -> Tally {
        Tally {
            pc_hits: vec![0; n],
            jumpi: vec![[0; 2]; n],
            chains: vec![[[[0; 2]; 16]; 35]; 7],
            families: Default::default(),
            findings: Vec::new(),
            max_gas_valid: 0,
            max_gas_any: 0,
            everleaf_runs: 0,
            internal_runs: 0,
            cross_signed: 0,
            gas_checked: 0,
            need_accepted: 0,
            need_any: 0,
            need_over_used: 0,
        }
    }

    fn merge(mut self, o: Tally) -> Tally {
        for (a, b) in self.pc_hits.iter_mut().zip(&o.pc_hits) {
            *a += b;
        }
        for (a, b) in self.jumpi.iter_mut().zip(&o.jumpi) {
            a[0] += b[0];
            a[1] += b[1];
        }
        for l in 0..7 {
            for c in 0..35 {
                for d in 0..16 {
                    for v in 0..2 {
                        self.chains[l][c][d][v] += o.chains[l][c][d][v];
                    }
                }
            }
        }
        for (k, v) in o.families {
            let e = self.families.entry(k).or_default();
            e[0] += v[0];
            e[1] += v[1];
        }
        self.findings.extend(o.findings);
        self.max_gas_valid = self.max_gas_valid.max(o.max_gas_valid);
        self.max_gas_any = self.max_gas_any.max(o.max_gas_any);
        self.everleaf_runs += o.everleaf_runs;
        self.internal_runs += o.internal_runs;
        self.cross_signed += o.cross_signed;
        self.gas_checked += o.gas_checked;
        self.need_accepted = self.need_accepted.max(o.need_accepted);
        self.need_any = self.need_any.max(o.need_any);
        self.need_over_used = self.need_over_used.max(o.need_over_used);
        self
    }
}

struct Worker {
    evm: evm::Evm,
    circl: Circl,
    tally: Tally,
    bound: u64,
    cases: u64,
    quiet: bool,
}

struct Shared {
    code: Arc<Code>,
    everleaf: Vec<u8>,
    circl_bin: String,
    bound: u64,
    strangers: Vec<(Vec<u8>, [u8; 32], Vec<u8>)>,
    done: AtomicU64,
}

fn context(rng: &mut impl Rng) -> Vec<u8> {
    let len = match rng.gen_range(0..4) {
        0 => *[0usize, 1, 19, 31, 32, 33, 63, 64, 65, 223, 224, 254, 255].choose_one(rng),
        _ => rng.gen_range(0..=255),
    };
    if len == 19 && rng.gen_bool(0.5) {
        return b"parallax/account/v1".to_vec();
    }
    let mut c = vec![0u8; len];
    rng.fill(&mut c[..]);
    // a quarter end in zero bytes: a key cut short there reads the same
    // through calldataload's zero padding, so only the bounds check tells
    // (code.rs, enc_key_past_end)
    if len > 0 && rng.gen_bool(0.25) {
        let z = rng.gen_range(1..=len.min(8));
        c[len - z..].fill(0);
    }
    c
}

trait ChooseOne<T> {
    fn choose_one(&self, rng: &mut impl Rng) -> &T;
}

impl<T> ChooseOne<T> for [T] {
    fn choose_one(&self, rng: &mut impl Rng) -> &T {
        &self[rng.gen_range(0..self.len())]
    }
}

fn hex0x(b: &[u8]) -> String {
    format!("0x{}", hex::encode(b))
}

impl Worker {
    fn new(sh: &Shared) -> Worker {
        Worker {
            evm: evm::Evm::new(&sh.code, &sh.everleaf),
            circl: Circl::spawn(&sh.circl_bin),
            tally: Tally::new(sh.code.bytes.len()),
            bound: sh.bound,
            cases: 0,
            quiet: false,
        }
    }

    fn sign(&mut self, which: u64, key: &Key, msg: &[u8], ctx: &[u8], rand: &[u8; 16]) -> Vec<u8> {
        match which % 3 {
            0 => refs::rc_sign(key, msg, ctx, rand),
            1 => refs::ossl_sign(key, msg, ctx, rand),
            _ => self.circl.sign(&key.seed, msg, ctx, rand),
        }
    }

    fn finding(
        &mut self,
        what: String,
        case: &Case,
        yul: String,
        references: Vec<(String, bool)>,
        gas: u64,
    ) {
        if !self.quiet {
            eprintln!("FINDING [{}]: {what}", case.family);
        }
        self.tally.findings.push(Finding {
            what,
            calldata: String::new(),
            family: case.family.to_string(),
            key: hex0x(&case.key),
            hash: hex0x(&case.hash),
            sig: hex0x(&case.sig),
            yul,
            references,
            gas,
        });
    }

    /// Runs one case through the verifier and the references.
    fn run(&mut self, case: &Case, expect_valid: Option<bool>, rng: &mut impl Rng) {
        self.cases += 1;
        let out = self
            .evm
            .call_verifier(code::verify_call(&case.key, &case.hash, &case.sig));
        let yul = match &out.output {
            Some(o) if *o == answer_word(MAGIC) => Some(true),
            Some(o) if *o == answer_word(INVALID) => Some(false),
            _ => None,
        };
        let entries = std::mem::take(&mut self.evm.tracer().entries);
        let bad_entry = self.evm.tracer().bad_entry.take();

        let well_formed = (32..=287).contains(&case.key.len());
        let (pk, ctx) = if well_formed {
            case.key.split_at(32)
        } else {
            (&[][..], &[][..])
        };
        let mut refs: Vec<(String, bool)> = if well_formed {
            vec![
                (
                    "rustcrypto".into(),
                    refs::rc_verify(pk, &case.hash, ctx, &case.sig),
                ),
                (
                    "openssl".into(),
                    refs::ossl_verify(pk, &case.hash, ctx, &case.sig),
                ),
                (
                    "circl".into(),
                    self.circl.verify(pk, &case.hash, ctx, &case.sig),
                ),
            ]
        } else {
            vec![("length rule".into(), false)]
        };
        if self.cases % self.everleaf_every() == 0 {
            self.tally.everleaf_runs += 1;
            let e = self
                .evm
                .call_everleaf(code::verify_call(&case.key, &case.hash, &case.sig));
            let v = match e {
                Some(o) if o == answer_word(MAGIC) => true,
                Some(o) if o == answer_word(INVALID) => false,
                other => {
                    self.finding(
                        format!("Everleaf returned {other:?}"),
                        case,
                        format!("{yul:?}"),
                        refs.clone(),
                        out.gas,
                    );
                    false
                }
            };
            refs.push(("everleaf".into(), v));
        }

        let fam = self
            .tally
            .families
            .entry(case.family.to_string())
            .or_default();
        fam[0] += 1;
        fam[1] += (yul == Some(true)) as u64;
        self.tally.max_gas_any = self.tally.max_gas_any.max(out.gas);
        if yul == Some(true) {
            self.tally.max_gas_valid = self.tally.max_gas_valid.max(out.gas);
        }
        let v = yul.unwrap_or(false) as usize;
        for &(l, c, d) in &entries {
            self.tally.chains[l.min(6) as usize][c as usize][d as usize][v] += 1;
        }

        let yul_s = match yul {
            Some(b) => b.to_string(),
            None => format!("bad return {:?}", out.output.as_ref().map(hex::encode)),
        };
        if let Some(e) = bad_entry {
            self.finding(e, case, yul_s.clone(), refs.clone(), out.gas);
        }
        if yul.is_none() {
            self.finding(
                "the verifier reverted, halted or returned something else".into(),
                case,
                yul_s.clone(),
                refs.clone(),
                out.gas,
            );
        }
        if out.gas > self.bound {
            self.finding(
                format!("{} gas, over VERIFY_GAS_BOUND {}", out.gas, self.bound),
                case,
                yul_s.clone(),
                refs.clone(),
                out.gas,
            );
        }
        if refs.iter().any(|r| r.1 != refs[0].1) {
            self.finding(
                "the references disagree".into(),
                case,
                yul_s.clone(),
                refs.clone(),
                out.gas,
            );
        } else if yul.is_some_and(|y| y != refs[0].1) {
            self.finding(
                "the verifier disagrees with the references".into(),
                case,
                yul_s.clone(),
                refs.clone(),
                out.gas,
            );
        }
        if let Some(e) = expect_valid {
            if yul != Some(e) {
                self.finding(
                    format!("expected {e}"),
                    case,
                    yul_s.clone(),
                    refs.clone(),
                    out.gas,
                );
            }
        }
        // the first layer's 35 digits the verifier entered its chains with
        // are FIPS 205's for this input (fips205.rs), accepted or refused
        if well_formed && case.sig.len() == refs::SIG_LEN && entries.len() == 7 * 35 {
            let want = fips205::layer0_digits(pk, ctx, &case.hash, &case.sig);
            let have: Vec<u8> = entries.iter().filter(|e| e.0 == 0).map(|e| e.2).collect();
            let order_ok = entries.iter().filter(|e| e.0 == 0).map(|e| e.1).eq(0..35u8);
            if !order_ok || have[..] != want[..] {
                self.finding(
                    format!(
                        "layer 0 chain digits {have:?} (in order: {order_ok}), FIPS 205's {want:?}"
                    ),
                    case,
                    yul_s.clone(),
                    refs.clone(),
                    out.gas,
                );
            }
        }
        // a well-formed call runs every chain of every layer, accepted or
        // not: no early exit, so its gas depends only on the digits and the
        // context's length
        if well_formed && case.sig.len() == refs::SIG_LEN && entries.len() != 7 * 35 {
            self.finding(
                format!(
                    "{} chain entries for a well-formed call, not 245",
                    entries.len()
                ),
                case,
                yul_s.clone(),
                refs.clone(),
                out.gas,
            );
        }

        // the gas a caller must forward: within the bound, the bound
        // answering, and less failing closed (gas.rs); for every valid
        // signature and every GAS_EVERY-th other well-formed input
        if well_formed
            && case.sig.len() == refs::SIG_LEN
            && (expect_valid.is_some() || self.cases % GAS_EVERY == 0)
        {
            if let Some(o) = out.output.as_ref().filter(|o| o.len() == 32) {
                let want: [u8; 32] = o[..].try_into().unwrap();
                let data = code::verify_call(&case.key, &case.hash, &case.sig);
                let c = gas::check(&mut self.evm, evm::VERIFIER, &data, &want, self.bound, rng);
                self.tally.gas_checked += 1;
                self.tally.need_any = self.tally.need_any.max(c.need);
                if yul == Some(true) {
                    self.tally.need_accepted = self.tally.need_accepted.max(c.need);
                }
                self.tally.need_over_used = self
                    .tally
                    .need_over_used
                    .max(c.need.saturating_sub(out.gas));
                for p in c.problems {
                    self.finding(
                        format!("gas: {p}"),
                        case,
                        yul_s.clone(),
                        refs.clone(),
                        out.gas,
                    );
                }
            }
        }

        // the same arguments encoded another way: laid out otherwise, the
        // same answer; out of range or not within the calldata, the invalid
        // one, never a revert
        if well_formed && case.sig.len() == refs::SIG_LEN && yul.is_some() {
            let (name, data, expect) =
                code::verify_call_variant(rng, &case.key, &case.hash, &case.sig);
            let o = self.evm.call_verifier(data);
            self.evm.tracer().entries.clear();
            let _ = self.evm.tracer().bad_entry.take();
            let want = match expect {
                code::Expect::Same => out.output.clone(),
                code::Expect::Invalid => Some(answer_word(INVALID)),
            };
            let e = self.tally.families.entry(name.to_string()).or_default();
            e[0] += 1;
            e[1] += (o.output.as_deref() == Some(&answer_word(MAGIC)[..])) as u64;
            if o.output != want {
                self.finding(
                    format!(
                        "{name}: returned {:?}, want {:?}",
                        o.output.as_ref().map(hex::encode),
                        want.map(hex::encode)
                    ),
                    case,
                    yul_s.clone(),
                    refs.clone(),
                    o.gas,
                );
            }
            if o.gas > self.bound {
                self.finding(
                    format!("{name}: {} gas, over VERIFY_GAS_BOUND", o.gas),
                    case,
                    yul_s.clone(),
                    refs.clone(),
                    o.gas,
                );
            }
        }

        // verifyInternal over this case's M'
        if well_formed && self.cases % self.internal_every() == 0 {
            self.tally.internal_runs += 1;
            let mut m = vec![0u8, ctx.len() as u8];
            m.extend_from_slice(ctx);
            m.extend_from_slice(&case.hash);
            let pk32: [u8; 32] = pk.try_into().unwrap();
            let o = self
                .evm
                .call_verifier(code::verify_internal_call(&pk32, &m, &case.sig));
            self.evm.tracer().entries.clear();
            let want = refs::rc_verify_internal(pk, &m, &case.sig);
            let mut w = [0u8; 32];
            w[31] = want as u8;
            if o.output.as_deref() != Some(&w[..]) {
                self.finding(
                    format!(
                        "verifyInternal returned {:?}, RustCrypto says {want}",
                        o.output.as_ref().map(hex::encode)
                    ),
                    case,
                    yul_s,
                    refs,
                    o.gas,
                );
            }
        }
    }

    /// One raw call: what the verifier does against what the independent
    /// decoder and RustCrypto say it must.
    fn raw(&mut self, m: &raw::Material, rng: &mut impl Rng) {
        let (family, data, value) = raw::generate(rng, m);
        let judged = raw::expect(&data, value);
        let out = self.evm.call_verifier_value(data.clone(), value);
        self.evm.tracer().entries.clear();
        let _ = self.evm.tracer().bad_entry.take();
        let e = self
            .tally
            .families
            .entry(format!("{family}/{}", judged.entry))
            .or_default();
        e[0] += 1;
        e[1] += (judged.accepted == Some(true)) as u64;
        let ok = match &judged.want {
            raw::Want::Revert => out.output.is_none(),
            raw::Want::Word(w) => out.output.as_deref() == Some(&w[..]),
        };
        let mut problems = Vec::new();
        if !ok {
            problems.push(format!(
                "raw {family} ({}): returned {:?}, want {:?}",
                judged.entry,
                out.output.as_ref().map(hex::encode),
                judged.want
            ));
        }
        if out.gas > self.bound && judged.want != raw::Want::Revert {
            problems.push(format!(
                "raw {family}: {} gas, over VERIFY_GAS_BOUND",
                out.gas
            ));
        }
        for what in problems {
            if !self.quiet {
                eprintln!("FINDING [{family}]: {what}");
            }
            self.tally.findings.push(Finding {
                what,
                calldata: format!(
                    "{}{}",
                    hex0x(&data),
                    if value != 0 {
                        format!(" value {value}")
                    } else {
                        String::new()
                    }
                ),
                family: family.to_string(),
                key: String::new(),
                hash: String::new(),
                sig: String::new(),
                yul: String::new(),
                references: judged
                    .accepted
                    .map(|a| vec![("rustcrypto".to_string(), a)])
                    .unwrap_or_default(),
                gas: out.gas,
            });
        }
    }

    fn everleaf_every(&self) -> u64 {
        EVERLEAF_EVERY.load(Ordering::Relaxed)
    }

    fn internal_every(&self) -> u64 {
        INTERNAL_EVERY.load(Ordering::Relaxed)
    }

    fn key(&mut self, i: u64, o: &Opts, sh: &Shared) {
        let mut rng = ChaCha12Rng::seed_from_u64(o.seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ i);
        let seed: [u8; 48] = std::array::from_fn(|_| rng.r#gen());
        let key = Key::new(seed);
        let circl_pk = self.circl.pk(&seed);
        assert_eq!(
            circl_pk,
            key.pk,
            "circl and RustCrypto derive different public keys from {}",
            hex::encode(seed)
        );
        let ctx = context(&mut rng);
        let mut vkey = key.pk.to_vec();
        vkey.extend_from_slice(&ctx);

        let mut sigs: Vec<(Vec<u8>, [u8; 32], Vec<u8>)> = Vec::new();
        for j in 0..o.sigs_per_key {
            let hash: [u8; 32] = rng.r#gen();
            let rand: [u8; 16] = rng.r#gen();
            let which = i * o.sigs_per_key as u64 + j as u64;
            let sig = if j == 0 && i % o.cross_sign_every == 0 {
                self.tally.cross_signed += 1;
                let a = refs::rc_sign(&key, &hash, &ctx, &rand);
                let b = refs::ossl_sign(&key, &hash, &ctx, &rand);
                let c = self.circl.sign(&key.seed, &hash, &ctx, &rand);
                if a != b || a != c {
                    let case = Case {
                        family: "cross_sign",
                        key: vkey.clone(),
                        hash,
                        sig: a.clone(),
                    };
                    self.finding(
                        format!(
                            "signers disagree: RustCrypto = OpenSSL {}, RustCrypto = circl {}",
                            a == b,
                            a == c
                        ),
                        &case,
                        String::new(),
                        vec![],
                        0,
                    );
                }
                a
            } else {
                self.sign(which, &key, &hash, &ctx, &rand)
            };
            assert_eq!(sig.len(), refs::SIG_LEN);
            sigs.push((vkey.clone(), hash, sig));
        }

        let stranger = &sh.strangers[(i as usize) % sh.strangers.len()];
        for j in 0..sigs.len() {
            let (k, hash, sig) = &sigs[j];
            let siblings: Vec<_> = sigs
                .iter()
                .enumerate()
                .filter(|(x, _)| *x != j)
                .map(|(_, s)| s.clone())
                .collect();
            self.run(
                &Case {
                    family: "valid",
                    key: k.clone(),
                    hash: *hash,
                    sig: sig.clone(),
                },
                Some(true),
                &mut rng,
            );
            for _ in 0..o.raw {
                self.raw(
                    &raw::Material {
                        key: k,
                        hash: *hash,
                        sig,
                    },
                    &mut rng,
                );
            }
            let base = Base {
                key: k,
                hash: *hash,
                sig,
                siblings: &siblings,
                stranger: (&stranger.0, stranger.1, &stranger.2),
            };
            for _ in 0..o.mutants {
                let case = mutate::mutate(&mut rng, &base);
                self.run(&case, None, &mut rng);
            }
        }
        // a refused input entering chain 33 with digit i mod 16 in layer 0
        // (grind.rs): most of chain 33's entries are rare
        let want = (i % 16) as u8;
        let (k, hash, sig) = &sigs[0];
        let mut sig = sig.clone();
        let (pk, ctx) = k.split_at(32);
        if grind::refused(&mut rng, pk, ctx, hash, &mut sig, want, 2_000_000) {
            self.run(
                &Case {
                    family: "grind_chain33_refused",
                    key: k.clone(),
                    hash: *hash,
                    sig,
                },
                Some(false),
                &mut rng,
            );
        } else if !self.quiet {
            eprintln!("  no refused input for chain 33 digit {want} in 2,000,000 tries");
        }

        let n = sh.done.fetch_add(1, Ordering::Relaxed) + 1;
        if !self.quiet && (n % 8 == 0 || n == o.keys) {
            eprintln!("  {n}/{} keys", o.keys);
        }
    }

    fn drain(&mut self) -> Tally {
        let t = self.evm.tracer();
        let mut tally = std::mem::replace(&mut self.tally, Tally::new(t.pc_hits.len()));
        tally.pc_hits = std::mem::replace(&mut t.pc_hits, vec![0; tally.pc_hits.len()]);
        tally.jumpi = std::mem::replace(&mut t.jumpi, vec![[0; 2]; tally.jumpi.len()]);
        tally
    }
}

/// How often a well-formed input that isn't a valid signature gets the gas
/// checks (about 50 calls each).
const GAS_EVERY: u64 = 16;

static EVERLEAF_EVERY: AtomicU64 = AtomicU64::new(8);
static INTERNAL_EVERY: AtomicU64 = AtomicU64::new(4);

/// The calls outside verify: VERIFY_GAS_BOUND, and validKey on every length
/// from 0 to 320 (true for 32 to 287).
fn fixed_checks(w: &mut Worker) -> u64 {
    let o = w.evm.call_verifier(code::gas_bound_call());
    let out = o.output.expect("VERIFY_GAS_BOUND() reverted");
    let bound = u64::from_be_bytes(out[24..32].try_into().unwrap());
    for n in 0..=320usize {
        let key = vec![0xa5u8; n];
        let o = w.evm.call_verifier(code::valid_key_call(&key));
        let mut want = [0u8; 32];
        want[31] = (32..=287).contains(&n) as u8;
        if o.output.as_deref() != Some(&want[..]) {
            let case = Case {
                family: "validKey",
                key,
                hash: [0; 32],
                sig: vec![],
            };
            w.finding(
                format!(
                    "validKey of {n} bytes returned {:?}",
                    o.output.map(hex::encode)
                ),
                &case,
                String::new(),
                vec![],
                0,
            );
        }
    }
    dispatch_checks(w);
    w.evm.tracer().entries.clear();
    bound
}

/// The forced worst case's gas to forward, at every context length, the
/// lengths split over all cores.
fn worst_case_checks(w: &mut Worker, sh: &Shared, bound: u64, seed: u64) -> Vec<u64> {
    let threads = std::thread::available_parallelism()
        .map_or(4, |n| n.get())
        .min(256);
    let parts: Vec<(Vec<u64>, Vec<String>)> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads)
            .map(|t| {
                let lens = 256 * t / threads..256 * (t + 1) / threads;
                s.spawn(move || {
                    let mut e = evm::Evm::new(&sh.code, &sh.everleaf);
                    let mut rng = ChaCha12Rng::seed_from_u64(seed ^ 0x3057 ^ t as u64);
                    gas::worst_case(&mut e, bound, &mut rng, lens)
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let needs: Vec<u64> = parts.iter().flat_map(|p| p.0.clone()).collect();
    let problems: Vec<String> = parts.into_iter().flat_map(|p| p.1).collect();
    for p in problems {
        let case = Case {
            family: "worst_case_gas",
            key: vec![],
            hash: [0; 32],
            sig: vec![],
        };
        w.finding(p, &case, String::new(), vec![], 0);
    }
    needs
}

/// The paths outside verify's: a call with value and an unknown selector
/// revert; verifyInternal and validKey refuse arguments out of range or not
/// within the calldata, without reverting.
fn dispatch_checks(w: &mut Worker) {
    let fail = |w: &mut Worker, what: String| {
        let case = Case {
            family: "dispatch",
            key: vec![],
            hash: [0; 32],
            sig: vec![],
        };
        w.finding(what, &case, String::new(), vec![], 0);
    };
    let word = |n: u64, high: u8| {
        let mut v = [0u8; 32];
        v[24..].copy_from_slice(&n.to_be_bytes());
        v[0] = high;
        v
    };
    let bool_word = |b: bool| {
        let mut v = vec![0u8; 32];
        v[31] = b as u8;
        v
    };
    // with value, to each function, and to the fallback
    for data in [
        code::verify_call(&[1; 51], &[2; 32], &[3; 7856]),
        code::gas_bound_call(),
        code::valid_key_call(&[0; 40]),
        vec![],
    ] {
        let o = w.evm.call_verifier_value(data.clone(), 1);
        if o.output.is_some() {
            fail(
                w,
                format!(
                    "a call with value succeeded: {}",
                    hex::encode(&data[..data.len().min(4)])
                ),
            );
        }
    }
    // unknown selectors and calldata shorter than one
    for data in [
        vec![],
        vec![0x02],
        vec![0x02, 0x4a, 0xd3],
        vec![0xde, 0xad, 0xbe, 0xef],
        vec![0, 0, 0, 0],
        vec![0x02, 0x4a, 0xd3, 0x19],
    ] {
        let o = w.evm.call_verifier(data.clone());
        if o.output.is_some() {
            fail(w, format!("selector {} didn't revert", hex::encode(&data)));
        }
    }
    // validKey(bytes): offset over 2^32, length over 2^32, past the end;
    // an unaligned offset is fine
    let sel = code::selector("validKey(bytes)");
    let mk = |off: [u8; 32], len: [u8; 32], data: usize| {
        let mut c = sel.to_vec();
        c.extend_from_slice(&off);
        c.extend_from_slice(&len);
        c.extend(std::iter::repeat_n(0x5a, data));
        c
    };
    let cases: Vec<(Vec<u8>, bool)> = vec![
        (mk(word(0x20, 1), word(40, 0), 64), false),
        (mk(word(0x20, 0), word(40, 1), 64), false),
        (mk(word(0x20, 0), word(1 << 32, 0), 64), false),
        (mk(word(0x20, 0), word(40, 0), 39), false),
        (mk(word(0x20, 0), word(40, 0), 40), true),
        (
            {
                let mut c = sel.to_vec();
                c.extend_from_slice(&word(0x23, 0));
                c.extend_from_slice(&[0xee; 3]);
                c.extend_from_slice(&word(287, 0));
                c.extend(std::iter::repeat_n(0x5a, 287));
                c
            },
            true,
        ),
        (sel.to_vec(), false),
    ];
    for (i, (data, want)) in cases.into_iter().enumerate() {
        let o = w.evm.call_verifier(data);
        if o.output.as_deref() != Some(&bool_word(want)[..]) {
            fail(
                w,
                format!(
                    "validKey case {i}: returned {:?}, want {want}",
                    o.output.map(hex::encode)
                ),
            );
        }
    }
    // verifyInternal(bytes32, bytes, bytes): M' or the signature out of
    // range, M' of 2^16 bytes or more (within the calldata), a signature
    // of the wrong length
    let sel = code::selector("verifyInternal(bytes32,bytes,bytes)");
    let vi_at =
        |m_off: [u8; 32], m_len: [u8; 32], m: usize, s_high: u8, s_len: [u8; 32], s: usize| {
            let mut c = sel.to_vec();
            c.extend_from_slice(&[7; 32]);
            c.extend_from_slice(&m_off);
            let s_at = 0x60 + 32 + m;
            c.extend_from_slice(&word(s_at as u64, s_high));
            c.extend_from_slice(&m_len);
            c.extend(std::iter::repeat_n(0x5a, m));
            c.extend_from_slice(&s_len);
            c.extend(std::iter::repeat_n(0xa5, s));
            c
        };
    let vi = |m_off, m_len, m, s_len, s| vi_at(m_off, m_len, m, 0, s_len, s);
    let n = 7856;
    let vcases: Vec<Vec<u8>> = vec![
        vi(word(0x60, 1), word(40, 0), 40, word(n, 0), n as usize),
        vi(word(0x60, 0), word(40, 1), 40, word(n, 0), n as usize),
        vi(word(0x60, 0), word(1 << 32, 0), 40, word(n, 0), n as usize),
        vi(
            word(0x60, 0),
            word(0x10000, 0),
            0x10000,
            word(n, 0),
            n as usize,
        ),
        vi(word(0x60, 0), word(40, 0), 40, word(n - 1, 0), n as usize),
        vi(
            word(0x60, 0),
            word(40, 0),
            40,
            word(n + 1, 0),
            n as usize + 1,
        ),
        vi(word(0x60, 0), word(40, 0), 40, word(n, 0), n as usize - 1),
        vi_at(word(0x60, 0), word(40, 0), 40, 1, word(n, 0), n as usize),
        vi(word(0x60, 0), word(40, 0), 40, word(n, 1), n as usize),
        sel.to_vec(),
    ];
    for (i, data) in vcases.into_iter().enumerate() {
        let o = w.evm.call_verifier(data);
        if o.output.as_deref() != Some(&bool_word(false)[..]) {
            fail(
                w,
                format!(
                    "verifyInternal case {i}: returned {:?}, want false",
                    o.output.map(hex::encode)
                ),
            );
        }
    }
}

#[derive(Serialize)]
struct Report {
    seed: u64,
    keys: u64,
    sigs_per_key: usize,
    mutants_per_sig: usize,
    cases: u64,
    seconds: f64,
    verify_gas_bound: u64,
    max_gas_accepted: u64,
    max_gas_any: u64,
    gas_checked: u64,
    /// the least gas forwarded at which the call answers right: most over
    /// accepted signatures, over any input, and most above the gas used
    need_accepted: u64,
    need_any: u64,
    need_over_used: u64,
    /// the same for the forced worst-case copy, by context length (0..=255)
    worst_case_need: Vec<u64>,
    cross_signed: u64,
    everleaf_runs: u64,
    verify_internal_runs: u64,
    families: std::collections::BTreeMap<String, [u64; 2]>,
    findings: usize,
    coverage: coverage::Coverage,
}

mod coverage;

/// The harness checked against itself: `n` mutants of the verifier's code,
/// each one byte changed (a PUSH's immediate, or an opcode swapped for a
/// kin: ADD/SUB, AND/OR/XOR, SHL/SHR, LT/GT, ...), each run through a short
/// pass (dispatch checks, 2 keys x 2 signatures x 40 mutants, the chain 33
/// search). A mutant is killed by any finding or a panic. The survivors are
/// listed, and fail the run: each is a change the harness can't see, a gap
/// or an equivalent mutant, to be looked at.
fn mutation_score(o: &Opts, code: &Arc<Code>, everleaf: Vec<u8>) {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let mut rng = ChaCha12Rng::seed_from_u64(o.seed ^ 0x6d75_7461);
    let kin: &[&[u8]] = &[
        &[0x01, 0x03],
        &[0x02, 0x04],
        &[0x16, 0x17, 0x18],
        &[0x1b, 0x1c],
        &[0x10, 0x11],
        &[0x14, 0x10, 0x11],
    ];
    // the control first: the code itself, which must survive
    let mut mutants = vec![("control: the verifier unchanged".to_string(), code.clone())];
    while (mutants.len() as u64) < o.mutation_score + 1 {
        let (pc, op) = code.instructions[rng.gen_range(0..code.instructions.len())];
        let mut b = code.bytes.clone();
        let what;
        if (0x60..=0x7f).contains(&op) {
            let n = (op - 0x5f) as usize;
            let i = pc + 1 + rng.gen_range(0..n);
            let x: u8 = rng.gen_range(1..=255);
            b[i] ^= x;
            what = format!(
                "pc {pc} {}: immediate byte {} ^= {x:#04x}",
                code::opname(op),
                i - pc - 1
            );
        } else if let Some(k) = kin.iter().find(|k| k.contains(&op)) {
            let others: Vec<u8> = k.iter().copied().filter(|&x| x != op).collect();
            let to = others[rng.gen_range(0..others.len())];
            b[pc] = to;
            what = format!("pc {pc} {} -> {}", code::opname(op), code::opname(to));
        } else {
            continue;
        }
        // a mutant that breaks the chain template is check_chains.py's catch
        match std::panic::catch_unwind(|| Code::analyse(b)) {
            Ok(c) => mutants.push((what, Arc::new(c))),
            Err(_) => continue,
        }
    }
    let vectors = {
        let mut w = Worker::new(&Shared {
            code: code.clone(),
            everleaf: everleaf.clone(),
            circl_bin: o
                .root
                .join("tools/bin/pqsign")
                .to_string_lossy()
                .into_owned(),
            bound: 950_000,
            strangers: vec![],
            done: AtomicU64::new(0),
        });
        let v = sign_vectors(&mut w, &o.vectors);
        assert!(
            w.tally.findings.is_empty(),
            "the signers disagree on the vectors"
        );
        v
    };
    let mut sh0 = Shared {
        code: code.clone(),
        everleaf,
        circl_bin: o
            .root
            .join("tools/bin/pqsign")
            .to_string_lossy()
            .into_owned(),
        bound: 950_000,
        strangers: vec![],
        done: AtomicU64::new(0),
    };
    for _ in 0..2 {
        let k = Key::new(std::array::from_fn(|_| rng.r#gen()));
        let hash: [u8; 32] = rng.r#gen();
        let sig = refs::rc_sign(&k, &hash, b"", &rng.r#gen());
        sh0.strangers.push((k.pk.to_vec(), hash, sig));
    }
    // round 1: a short pass for every mutant; round 2: a pass about ten
    // times longer for round 1's survivors
    let mut kills = std::collections::BTreeMap::<String, u64>::new();
    let mut alive: Vec<usize> = (0..mutants.len()).collect();
    for (round, keys, sigs, muts) in [(1, 2u64, 2usize, 40usize), (2, 8, 3, 100)] {
        let sopts = Opts {
            keys: u64::MAX,
            sigs_per_key: sigs,
            mutants: muts,
            everleaf_every: 1_000_000,
            internal_every: 3,
            cross_sign_every: 1_000_000,
            ..opts()
        };
        let next = AtomicU64::new(0);
        let survivors = std::sync::Mutex::new(Vec::new());
        let round_kills = std::sync::Mutex::new(std::collections::BTreeMap::<String, u64>::new());
        let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
        std::thread::scope(|s| {
            for _ in 0..threads {
                s.spawn(|| {
                    loop {
                        let j = next.fetch_add(1, Ordering::Relaxed) as usize;
                        if j >= alive.len() {
                            break;
                        }
                        let m = alive[j];
                        let c = &mutants[m].1;
                        let sh = Shared {
                            code: c.clone(),
                            everleaf: sh0.everleaf.clone(),
                            circl_bin: sh0.circl_bin.clone(),
                            bound: 950_000,
                            strangers: sh0.strangers.clone(),
                            done: AtomicU64::new(0),
                        };
                        let by = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            let mut w = Worker::new(&sh);
                            w.quiet = true;
                            dispatch_checks(&mut w);
                            let mut vrng = ChaCha12Rng::seed_from_u64(5);
                            run_vectors(&mut w, &vectors, &mut vrng);
                            for i in 0..keys {
                                // the same keys and signatures for every mutant
                                if !w.tally.findings.is_empty() {
                                    break;
                                }
                                w.key(i * 7 + 1, &sopts, &sh);
                            }
                            w.tally.findings.first().map(|f| {
                                // the kind of finding, without its numbers
                                let k: String = f
                                    .what
                                    .chars()
                                    .take_while(|c| *c != ':' && !c.is_ascii_digit())
                                    .collect();
                                format!("{} ({})", k.trim(), f.family)
                            })
                        }))
                        .unwrap_or_else(|_| Some("panic (the harness's own asserts)".into()));
                        match by {
                            Some(k) => {
                                *round_kills
                                    .lock()
                                    .unwrap()
                                    .entry(format!("round {round}: {k}"))
                                    .or_default() += 1
                            }
                            None => survivors.lock().unwrap().push(m),
                        }
                    }
                });
            }
        });
        kills.extend(round_kills.into_inner().unwrap());
        alive = survivors.into_inner().unwrap();
        alive.sort();
        if round == 1 && !alive.contains(&0) {
            println!(
                "the unchanged verifier was \"killed\": the pass gives false findings; no score"
            );
            std::process::exit(1);
        }
        alive.retain(|&m| m != 0 || round == 1);
    }
    std::panic::set_hook(hook);
    let survivors: Vec<&String> = alive
        .iter()
        .filter(|&&m| m != 0)
        .map(|&m| &mutants[m].0)
        .collect();
    let n = mutants.len() - 1;
    println!(
        "mutants: {n}, killed: {}, survived: {}",
        n - survivors.len(),
        survivors.len()
    );
    println!("first finding that killed each:");
    for (k, v) in kills {
        println!("  {v:5}  {k}");
    }
    for s in &survivors {
        println!("  survived: {s}");
    }
    if !survivors.is_empty() {
        std::process::exit(1);
    }
}

/// Every amount of gas from 0 to past the least that answers, forwarded to
/// a few inputs: a valid signature with no context and with 255 bytes, a
/// refused one, and the forced worst case. Any amount must fail or answer
/// right.
fn gas_sweep(o: &Opts, code: &Arc<Code>, everleaf: &[u8]) {
    let mut rng = ChaCha12Rng::seed_from_u64(o.seed ^ 0x5eef);
    let key = Key::new(std::array::from_fn(|_| rng.r#gen()));
    let hash: [u8; 32] = rng.r#gen();
    let long: Vec<u8> = (0..255).map(|_| rng.r#gen()).collect();
    let mut inputs: Vec<(String, revm::primitives::Address, Vec<u8>, [u8; 32])> = Vec::new();
    for ctx in [vec![], long.clone()] {
        let sig = refs::rc_sign(&key, &hash, &ctx, &rng.r#gen());
        let mut k = key.pk.to_vec();
        k.extend_from_slice(&ctx);
        inputs.push((
            format!("valid, {}-byte context", ctx.len()),
            evm::VERIFIER,
            code::verify_call(&k, &hash, &sig),
            answer_word(MAGIC).try_into().unwrap(),
        ));
        if ctx.len() == 255 {
            let mut bad = sig.clone();
            bad[5000] ^= 1;
            inputs.push((
                "refused, 255-byte context".into(),
                evm::VERIFIER,
                code::verify_call(&k, &hash, &bad),
                answer_word(INVALID).try_into().unwrap(),
            ));
            inputs.push((
                "forced worst case, 255-byte context".into(),
                evm::WORST,
                code::verify_call(&k, &hash, &sig),
                answer_word(INVALID).try_into().unwrap(),
            ));
        }
    }
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get()) as u64;
    let mut bad = false;
    for (name, target, data, want) in &inputs {
        let mut e = evm::Evm::new(code, everleaf);
        let need = gas::need(&mut e, *target, data, want).expect("answers with enough gas");
        let end = need + 2000;
        let t0 = std::time::Instant::now();
        let parts: Vec<(Vec<u64>, u64, Vec<u64>)> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..threads)
                .map(|t| {
                    let (a, b) = (end * t / threads, end * (t + 1) / threads);
                    s.spawn(move || {
                        let mut e = evm::Evm::new(code, everleaf);
                        gas::sweep(&mut e, *target, data, want, need, a..b)
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let wrong: Vec<u64> = parts.iter().flat_map(|p| p.0.clone()).collect();
        let early: u64 = parts.iter().map(|p| p.1).sum();
        let late: Vec<u64> = parts.iter().flat_map(|p| p.2.clone()).collect();
        println!(
            "{name}: every amount 0..{end} forwarded ({:.0} s): least that answers {need}; wrong answers {}, right below it {early}, failures at or above it {}",
            t0.elapsed().as_secs_f64(),
            wrong.len(),
            late.len()
        );
        if !wrong.is_empty() || early > 0 || !late.is_empty() {
            bad = true;
            println!(
                "  wrong at {:?}, failing at or above at {:?}",
                &wrong[..wrong.len().min(10)],
                &late[..late.len().min(10)]
            );
        }
    }
    if bad {
        std::process::exit(1);
    }
}

/// The valid signatures grind.rs found for chain 33's rare digits, signed
/// again (by all three signers, byte for byte) and run: each must be
/// accepted and enter chain 33 with its digit in layer 0.
/// A vector signed: its case, and what it was searched for.
struct SignedVector {
    note: String,
    case: Case,
    ctx: Vec<u8>,
    pk: [u8; 32],
    chain33: Option<u8>,
    zero_tail: bool,
}

/// Signs the vectors again, with all three signers, which must give the
/// same bytes (a finding on `w` if not).
/// The standard vectors (testdata/acvp-sha2-128s.json.gz, NIST's ACVP, and
/// testdata/sphincs-sha2-128s.json.gz, the SPHINCS+ team's KATs; see
/// testdata/extract_*.py): every case is slh_verify_internal over the M' its
/// extractor computed, and the verifier's verifyInternal, Everleaf's and
/// RustCrypto's must each answer it as the case says. Returns the cases run.
fn standard_vectors(w: &mut Worker, root: &Path) -> u64 {
    let mut n = 0;
    for file in [
        "testdata/acvp-sha2-128s.json.gz",
        "testdata/sphincs-sha2-128s.json.gz",
    ] {
        let f = std::fs::File::open(root.join(file)).unwrap_or_else(|e| panic!("{file}: {e}"));
        let data: serde_json::Value = serde_json::from_reader(flate2::read::GzDecoder::new(f))
            .unwrap_or_else(|e| panic!("{file}: {e}"));
        let field = |c: &serde_json::Value, k: &str| hex::decode(c[k].as_str().expect(k)).expect(k);
        for c in data["cases"].as_array().expect("cases") {
            let id = c["id"].as_str().expect("id");
            let pk: [u8; 32] = field(c, "pk").try_into().expect("pk");
            let m = field(c, "mPrime");
            let sig = field(c, "signature");
            let valid = c["valid"].as_bool().expect("valid");
            let data = code::verify_internal_call(&pk, &m, &sig);
            let o = w.evm.call_verifier(data.clone());
            w.evm.tracer().entries.clear();
            let _ = w.evm.tracer().bad_entry.take();
            let everleaf = w.evm.call_everleaf(data);
            let rc = refs::rc_verify_internal(&pk, &m, &sig);
            let mut want = [0u8; 32];
            want[31] = valid as u8;
            let e = w
                .tally
                .families
                .entry("standard_vector".to_string())
                .or_default();
            e[0] += 1;
            e[1] += valid as u64;
            n += 1;
            if o.output.as_deref() != Some(&want[..])
                || everleaf.as_deref() != Some(&want[..])
                || rc != valid
            {
                let case = Case {
                    family: "standard_vector",
                    key: pk.to_vec(),
                    hash: [0; 32],
                    sig: sig.clone(),
                };
                w.finding(
                    format!(
                        "{id} ({}): verifier {:?}, Everleaf {:?}, RustCrypto {rc}",
                        if valid { "valid" } else { "invalid" },
                        o.output.as_ref().map(hex::encode),
                        everleaf.as_ref().map(hex::encode)
                    ),
                    &case,
                    String::new(),
                    vec![("RustCrypto".into(), rc)],
                    o.gas,
                );
            }
        }
    }
    n
}

fn sign_vectors(w: &mut Worker, path: &Path) -> Vec<SignedVector> {
    let Ok(text) = std::fs::read_to_string(path) else {
        eprintln!(
            "no {} (make it with --grind-valid): chain 33's rare digits go unchecked for accepted signatures",
            path.display()
        );
        return vec![];
    };
    let vectors: Vec<grind::Vector> = serde_json::from_str(&text).expect("vectors");
    let un = |s: &str| hex::decode(s.trim_start_matches("0x")).unwrap();
    let mut out = Vec::new();
    for v in &vectors {
        let key = Key::new(un(&v.seed).try_into().unwrap());
        let ctx = un(&v.ctx);
        let hash: [u8; 32] = un(&v.digest).try_into().unwrap();
        let rand: [u8; 16] = un(&v.opt_rand).try_into().unwrap();
        let sig = refs::rc_sign(&key, &hash, &ctx, &rand);
        let same = sig == refs::ossl_sign(&key, &hash, &ctx, &rand)
            && sig == w.circl.sign(&key.seed, &hash, &ctx, &rand);
        let mut vkey = key.pk.to_vec();
        vkey.extend_from_slice(&ctx);
        let case = Case {
            family: "valid_vector",
            key: vkey,
            hash,
            sig,
        };
        if !same {
            w.finding(
                format!("signers disagree on vector {}", v.note),
                &case,
                String::new(),
                vec![],
                0,
            );
        }
        out.push(SignedVector {
            note: v.note.clone(),
            case,
            ctx,
            pk: key.pk,
            chain33: v.chain33,
            zero_tail: v.zero_tail,
        });
    }
    eprintln!("{} vectors from {}", out.len(), path.display());
    out
}

/// The vectors run: each accepted, chain 33 entered with its digit, and the
/// zero-tail one refused with its last byte cut from the calldata.
fn run_vectors(w: &mut Worker, vectors: &[SignedVector], rng: &mut impl Rng) {
    for v in vectors {
        let case = &v.case;
        let d = fips205::layer0_digits(&v.pk, &v.ctx, &case.hash, &case.sig)[33];
        if v.chain33.is_some_and(|want| d != want) {
            w.finding(
                format!("vector {}: chain 33 digit {d}", v.note),
                case,
                String::new(),
                vec![],
                0,
            );
        }
        w.run(case, Some(true), rng);
        if v.zero_tail {
            // the calldata cut just before the signature's last byte, a 0:
            // refused, by verify and verifyInternal
            let sig = &case.sig;
            assert_eq!(
                sig[sig.len() - 1],
                0,
                "vector {}: the signature doesn't end in 0",
                v.note
            );
            let mut c = code::verify_call(&case.key, &case.hash, sig);
            c.truncate(c.len() - 16 - 1);
            let o = w.evm.call_verifier(c);
            if o.output.as_deref() != Some(&answer_word(INVALID)[..]) {
                w.finding(
                    format!(
                        "verify read the signature past the calldata's end: {:?}",
                        o.output.map(hex::encode)
                    ),
                    case,
                    String::new(),
                    vec![],
                    0,
                );
            }
            let mut m = vec![0u8, v.ctx.len() as u8];
            m.extend_from_slice(&v.ctx);
            m.extend_from_slice(&case.hash);
            let mut c = code::verify_internal_call(&v.pk, &m, sig);
            c.truncate(c.len() - 16 - 1);
            let o = w.evm.call_verifier(c);
            if o.output.as_deref() != Some(&[0u8; 32][..]) {
                w.finding(
                    format!(
                        "verifyInternal read the signature past the calldata's end: {:?}",
                        o.output.map(hex::encode)
                    ),
                    case,
                    String::new(),
                    vec![],
                    0,
                );
            }
            w.evm.tracer().entries.clear();
        }
    }
}

fn main() {
    let o = opts();
    if let Some(out) = &o.grind_zero_tail {
        // only the zero-tail vector, replacing any in the file
        let mut v: Vec<grind::Vector> = std::fs::read_to_string(out)
            .ok()
            .map(|t| serde_json::from_str(&t).expect("vectors"))
            .unwrap_or_default();
        v.retain(|x| !x.zero_tail);
        eprintln!("searching for a valid signature ending in a zero byte");
        v.push(grind::zero_tail(o.seed));
        std::fs::write(out, serde_json::to_string_pretty(&v).unwrap() + "\n").unwrap();
        eprintln!("wrote {}", out.display());
        return;
    }
    if let Some(out) = &o.grind_valid {
        let targets: Vec<u8> = (3..=10).collect();
        eprintln!("searching for valid signatures with chain 33 digits {targets:?} in layer 0");
        let mut v = grind::valid(&targets, o.seed);
        eprintln!("searching for a valid signature ending in a zero byte");
        v.push(grind::zero_tail(o.seed));
        std::fs::create_dir_all(out.parent().unwrap()).unwrap();
        std::fs::write(out, serde_json::to_string_pretty(&v).unwrap() + "\n").unwrap();
        eprintln!("wrote {}", out.display());
        return;
    }
    EVERLEAF_EVERY.store(o.everleaf_every, Ordering::Relaxed);
    INTERNAL_EVERY.store(o.internal_every, Ordering::Relaxed);
    let code = Arc::new(Code::load(&o.root));
    let everleaf = code::everleaf(&o.root);
    evm::WORST_CODE
        .set(evm::Evm::runtime_of(&code::worst_creation(&o.root)))
        .unwrap();
    if o.gas_sweep {
        gas_sweep(&o, &code, &everleaf);
        return;
    }
    if o.mutation_score > 0 {
        mutation_score(&o, &code, everleaf);
        return;
    }
    let circl_bin = o
        .root
        .join("tools/bin/pqsign")
        .to_string_lossy()
        .into_owned();
    eprintln!(
        "references: RustCrypto slh-dsa, {}, circl (pqsign serve), Everleaf (in revm)",
        refs::ossl_version()
    );
    eprintln!(
        "verifier: {} bytes, {} instructions, 35 chain blocks found; pinned hash matches",
        code.bytes.len(),
        code.instructions.len()
    );

    let mut sh = Shared {
        code,
        everleaf,
        circl_bin,
        bound: 0,
        strangers: vec![],
        done: AtomicU64::new(0),
    };
    let t0 = Instant::now();

    // the fixed checks, and a few signatures by keys of their own for the
    // stranger mutations
    let mut first = Worker::new(&sh);
    let bound = fixed_checks(&mut first);
    sh.bound = bound;
    first.bound = bound;
    let mut rng = ChaCha12Rng::seed_from_u64(o.seed ^ 0x5157_a11e);
    let worst_needs = worst_case_checks(&mut first, &sh, bound, o.seed);
    eprintln!(
        "worst case, gas to forward: {} with no context, {} with 255 bytes (VERIFY_GAS_BOUND {bound})",
        worst_needs[0], worst_needs[255]
    );
    for _ in 0..4 {
        let k = Key::new(std::array::from_fn(|_| rng.r#gen()));
        let ctx = context(&mut rng);
        let hash: [u8; 32] = rng.r#gen();
        let sig = refs::rc_sign(&k, &hash, &ctx, &rng.r#gen());
        let mut vkey = k.pk.to_vec();
        vkey.extend_from_slice(&ctx);
        sh.strangers.push((vkey, hash, sig));
    }
    eprintln!(
        "VERIFY_GAS_BOUND = {bound}; {} keys x {} signatures x (1 + {} mutants)",
        o.keys, o.sigs_per_key, o.mutants
    );
    let vectors = sign_vectors(&mut first, &o.vectors);
    run_vectors(&mut first, &vectors, &mut rng);
    let n_standard = standard_vectors(&mut first, &o.root);
    eprintln!(
        "standard vectors (ACVP, SPHINCS+ KATs): {n_standard}, each through the verifier, Everleaf and RustCrypto"
    );
    let first_tally = first.drain();
    let first_cases = first.cases;
    drop(first);

    // revm's EVM isn't Send: each thread makes its own, and its own circl,
    // and takes keys from a shared counter
    let cases = AtomicU64::new(first_cases);
    let next = AtomicU64::new(0);
    let threads = std::thread::available_parallelism().map_or(4, |n| n.get());
    let tally = std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads)
            .map(|_| {
                s.spawn(|| {
                    let mut w = Worker::new(&sh);
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= o.keys {
                            break;
                        }
                        w.key(i, &o, &sh);
                    }
                    cases.fetch_add(w.cases, Ordering::Relaxed);
                    w.drain()
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("worker panicked"))
            .fold(first_tally, Tally::merge)
    });
    let secs = t0.elapsed().as_secs_f64();

    let cov = coverage::Coverage::compute(&sh.code, &tally.pc_hits, &tally.jumpi, &tally.chains);
    let n_cases = cases.load(Ordering::Relaxed);
    let report = Report {
        seed: o.seed,
        keys: o.keys,
        sigs_per_key: o.sigs_per_key,
        mutants_per_sig: o.mutants,
        cases: n_cases,
        seconds: secs,
        verify_gas_bound: bound,
        max_gas_accepted: tally.max_gas_valid,
        max_gas_any: tally.max_gas_any,
        gas_checked: tally.gas_checked,
        need_accepted: tally.need_accepted,
        need_any: tally.need_any,
        need_over_used: tally.need_over_used,
        worst_case_need: worst_needs.clone(),
        cross_signed: tally.cross_signed,
        everleaf_runs: tally.everleaf_runs,
        verify_internal_runs: tally.internal_runs,
        families: tally.families.clone(),
        findings: tally.findings.len(),
        coverage: cov,
    };
    std::fs::create_dir_all(o.report.parent().unwrap()).unwrap();
    std::fs::write(&o.report, serde_json::to_string_pretty(&report).unwrap()).unwrap();
    if !tally.findings.is_empty() {
        std::fs::create_dir_all(&o.findings_dir).unwrap();
        for (i, f) in tally.findings.iter().enumerate() {
            let p = o.findings_dir.join(format!("seed{}-{i}.json", o.seed));
            std::fs::write(p, serde_json::to_string_pretty(f).unwrap()).unwrap();
        }
    }

    report.coverage.print();
    println!();
    println!(
        "cases: {n_cases} in {secs:.0} s ({:.0}/s)",
        n_cases as f64 / secs
    );
    println!(
        "gas used: most for an accepted signature {}, for any input {}, VERIFY_GAS_BOUND {bound}",
        tally.max_gas_valid, tally.max_gas_any
    );
    let wmax = worst_needs.iter().max().copied().unwrap_or(0);
    println!(
        "gas to forward: most for an accepted signature {}, for any input {} ({} checked, at most {} above the gas used); forced worst case {} at most, over all context lengths ({:.2}% under the bound)",
        tally.need_accepted,
        tally.need_any,
        tally.gas_checked,
        tally.need_over_used,
        wmax,
        100.0 * (bound as f64 - wmax as f64) / bound as f64
    );
    println!(
        "signers cross-checked byte for byte: {}; Everleaf runs: {}; verifyInternal runs: {}",
        tally.cross_signed, tally.everleaf_runs, tally.internal_runs
    );
    println!("by family (cases / accepted):");
    for (k, v) in &tally.families {
        println!("  {k:24} {:>9} / {}", v[0], v[1]);
    }
    println!("report: {}", o.report.display());
    let mut short = report.coverage.shortfalls();
    // the raw calls must reach acceptance by verify and verifyInternal, laid
    // out leniently, and every entry point
    if o.raw > 0 {
        for (f, need_acc) in [
            ("raw_verify/verify", true),
            ("raw_internal/verifyInternal", true),
            ("raw_valid_key/validKey", false),
            ("raw_gas_bound/gas_bound", false),
            ("raw_selector/unknown", false),
        ] {
            match tally.families.get(f) {
                Some(v) if !need_acc || v[1] > 0 => {}
                _ => short.push(format!(
                    "raw calls: {f} never {}",
                    if need_acc { "accepted" } else { "ran" }
                )),
            }
        }
    }
    if o.require_coverage {
        if short.is_empty() {
            println!("coverage: as required");
        } else {
            for s in &short {
                println!("coverage shortfall: {s}");
            }
        }
    }
    if tally.findings.is_empty() {
        println!("findings: none");
    } else {
        println!(
            "findings: {} (in {})",
            tally.findings.len(),
            o.findings_dir.display()
        );
        std::process::exit(1);
    }
    if o.require_coverage && !short.is_empty() {
        std::process::exit(2);
    }
}
