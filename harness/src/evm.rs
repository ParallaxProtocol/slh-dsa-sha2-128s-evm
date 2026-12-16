//! The verifier's deployed code, and Everleaf's reference, run in revm (Berlin,
//! as foundry.toml builds for), with an inspector that records what the
//! verifier executes: every instruction, both directions of every JUMPI, and
//! which entry point of each WOTS+ chain block each layer takes.

use revm::{
    Context, ExecuteEvm, InspectEvm, Inspector, MainBuilder, MainContext,
    context::{TxEnv, result::ExecutionResult},
    database::{CacheDB, EmptyDB},
    handler::MainnetEvm,
    interpreter::{
        CallInputs, CallOutcome, Interpreter,
        interpreter_types::{InputsTr, Jumps},
    },
    primitives::{Address, Bytes, TxKind, U256, address, hardfork::SpecId},
    state::{AccountInfo, Bytecode},
};

use crate::code::Code;

pub const VERIFIER: Address = address!("0x00000000000000000000000000000000000057a1");
/// The forced worst-case copy (test/utils/VerifierCopies.json), when loaded.
pub const WORST: Address = address!("0x0000000000000000000000000000000000000bad");
/// A contract that forwards an exact amount of gas: its calldata is the gas
/// (a word), the target (a word), then the call's own calldata; it returns
/// the call's 32-byte output (meaningful only on success with 32 bytes),
/// success, and RETURNDATASIZE, as three words.
pub const GAS_CALLER: Address = address!("0x000000000000000000000000000000000000ca11");
const GAS_CALLER_CODE: &[u8] = &[
    0x60, 0x40, 0x36, 0x03, // len = calldatasize - 64
    0x80, 0x60, 0x40, 0x60, 0x00, 0x37, // calldatacopy(0, 64, len)
    0x60, 0x20, 0x60, 0x00, 0x82, 0x60, 0x00, // retSize 32, retOff 0, argsSize len, argsOff 0
    0x60, 0x20, 0x35, // target
    0x60, 0x00, 0x35, // gas
    0xfa, // staticcall
    0x60, 0x20, 0x52, // mstore(0x20, success)
    0x3d, 0x60, 0x40, 0x52, // mstore(0x40, returndatasize)
    0x60, 0x60, 0x60, 0x00, 0xf3, // return(0, 96)
];

/// The worst-case copy's deployed code, set once before any Evm is made.
pub static WORST_CODE: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();

/// What a call through GAS_CALLER saw.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Through {
    pub success: bool,
    pub returned: u64,
    pub word: [u8; 32],
}
pub const EVERLEAF: Address = address!("0x0000000000000000000000000000000000e7e1ea");
const CALLER: Address = address!("0x0000000000000000000000000000000000ca11e2");
const TX_GAS: u64 = 30_000_000;

/// What a verifier call did.
#[derive(Clone, Debug)]
pub struct Outcome {
    /// Success, with this output; None if it reverted or halted.
    pub output: Option<Vec<u8>>,
    /// Gas the verifier's frame used (what a caller must forward).
    pub gas: u64,
}

/// Per-call record of the chain blocks entered: (layer, chain, digit).
pub type Entries = Vec<(u8, u8, u8)>;

/// The inspector: counts per PC, JUMPI directions, and this call's chain
/// entries (taken by the caller after each call, with the verdict).
pub struct Tracer {
    code: std::sync::Arc<Code>,
    pub pc_hits: Vec<u64>,
    /// [not taken, taken] per PC (only JUMPI PCs are touched)
    pub jumpi: Vec<[u64; 2]>,
    pub entries: Entries,
    chain0_seen: u8,
    pub bad_entry: Option<String>,
    pub frame_gas: u64,
}

impl Tracer {
    pub fn new(code: std::sync::Arc<Code>) -> Self {
        let n = code.bytes.len();
        Tracer {
            code,
            pc_hits: vec![0; n],
            jumpi: vec![[0; 2]; n],
            entries: Vec::new(),
            chain0_seen: 0,
            bad_entry: None,
            frame_gas: 0,
        }
    }

    fn reset_call(&mut self) {
        self.entries.clear();
        self.chain0_seen = 0;
        self.frame_gas = 0;
    }
}

type Ctx = revm::handler::MainnetContext<CacheDB<EmptyDB>>;

impl Inspector<Ctx> for Tracer {
    fn step(&mut self, interp: &mut Interpreter, _ctx: &mut Ctx) {
        if interp.input.target_address() != VERIFIER {
            return;
        }
        let pc = interp.bytecode.pc();
        self.pc_hits[pc] += 1;
        let op = interp.bytecode.opcode();
        if op == 0x57 {
            // JUMPI: destination on top, condition under it
            let cond = interp.stack.peek(1).expect("JUMPI with a short stack");
            self.jumpi[pc][(!cond.is_zero()) as usize] += 1;
        }
        if let Some(&(chain, kind)) = self.code.chain_jumps.get(&pc) {
            if chain == 0 {
                self.chain0_seen += 1;
            }
            let layer = self.chain0_seen.saturating_sub(1);
            let digit = match kind {
                // PC ADD JUMP: the destination is block start + entry offset
                crate::code::ChainKind::Regular { start } => {
                    let dest = interp.stack.peek(0).expect("JUMP with an empty stack");
                    let off = dest.saturating_sub(revm::primitives::U256::from(start));
                    let off: u64 = off.try_into().unwrap_or(u64::MAX);
                    match off {
                        3 => Some(15),
                        o if o >= 19 && (o - 19) % 16 == 0 && (o - 19) / 16 < 15 => {
                            Some(((o - 19) / 16) as u8)
                        }
                        _ => None,
                    }
                }
                // chain 32: JUMPI to step 1 if its digit is 1
                crate::code::ChainKind::Checksum => {
                    let cond = interp.stack.peek(1).expect("JUMPI with a short stack");
                    Some((!cond.is_zero()) as u8)
                }
            };
            match digit {
                Some(d) => self.entries.push((layer, chain, d)),
                None => {
                    self.bad_entry.get_or_insert(format!(
                        "chain {chain} entered at a non-entry offset (pc {pc})"
                    ));
                }
            }
        }
    }

    fn call_end(&mut self, _ctx: &mut Ctx, inputs: &CallInputs, outcome: &mut CallOutcome) {
        if inputs.target_address == VERIFIER {
            self.frame_gas = inputs.gas_limit - outcome.result.gas.remaining();
        }
    }
}

pub struct Evm {
    evm: MainnetEvm<Ctx, Tracer>,
}

impl Evm {
    pub fn new(verifier: &std::sync::Arc<Code>, everleaf: &[u8]) -> Self {
        let mut db = CacheDB::<EmptyDB>::default();
        // a balance, for the calls with value (which must revert)
        db.insert_account_info(
            CALLER,
            AccountInfo {
                balance: U256::from(10u64).pow(U256::from(30u64)),
                ..Default::default()
            },
        );
        let worst = WORST_CODE.get().map(|v| &v[..]).unwrap_or(&[]);
        for (addr, code) in [
            (VERIFIER, &verifier.bytes[..]),
            (EVERLEAF, everleaf),
            (GAS_CALLER, GAS_CALLER_CODE),
            (WORST, worst),
        ] {
            let code = Bytecode::new_raw(Bytes::copy_from_slice(code));
            db.insert_account_info(
                addr,
                AccountInfo {
                    code_hash: code.hash_slow(),
                    code: Some(code),
                    ..Default::default()
                },
            );
        }
        let evm = Context::mainnet()
            .with_db(db)
            .modify_cfg_chained(|c| {
                c.spec = SpecId::BERLIN;
                c.chain_id = 2110;
            })
            .build_mainnet_with_inspector(Tracer::new(verifier.clone()));
        Evm { evm }
    }

    pub fn tracer(&mut self) -> &mut Tracer {
        &mut self.evm.inspector
    }

    fn tx(to: Address, data: Vec<u8>) -> TxEnv {
        Self::tx_value(to, data, U256::ZERO)
    }

    fn tx_value(to: Address, data: Vec<u8>, value: U256) -> TxEnv {
        TxEnv::builder()
            .caller(CALLER)
            .value(value)
            .kind(TxKind::Call(to))
            .data(Bytes::from(data))
            .gas_limit(TX_GAS)
            .gas_price(0)
            .chain_id(Some(2110))
            .build()
            .expect("tx")
    }

    /// Calls the verifier, traced. The chain entries are left in the tracer.
    pub fn call_verifier(&mut self, data: Vec<u8>) -> Outcome {
        self.call_verifier_value(data, 0)
    }

    pub fn call_verifier_value(&mut self, data: Vec<u8>, value: u64) -> Outcome {
        self.evm.inspector.reset_call();
        let res = self
            .evm
            .inspect_tx(Self::tx_value(VERIFIER, data, U256::from(value)))
            .expect("revm")
            .result;
        let output = match res {
            ExecutionResult::Success { output, .. } => Some(output.into_data().to_vec()),
            _ => None,
        };
        Outcome {
            output,
            gas: self.evm.inspector.frame_gas,
        }
    }

    /// Calls `target` through GAS_CALLER with exactly `gas` forwarded,
    /// untraced. (The transaction's limit leaves 63/64 of it well above any
    /// `gas` here, so the callee gets all of it.)
    pub fn call_with_gas(&mut self, target: Address, gas: u64, data: &[u8]) -> Through {
        let mut c = vec![0u8; 64];
        c[24..32].copy_from_slice(&gas.to_be_bytes());
        c[44..64].copy_from_slice(target.as_slice());
        c.extend_from_slice(data);
        let res = self
            .evm
            .transact(Self::tx(GAS_CALLER, c))
            .expect("revm")
            .result;
        let out = match res {
            ExecutionResult::Success { output, .. } => output.into_data().to_vec(),
            r => panic!("the gas caller failed: {r:?}"),
        };
        assert_eq!(out.len(), 96);
        Through {
            success: out[63] == 1,
            returned: u64::from_be_bytes(out[88..96].try_into().unwrap()),
            word: out[..32].try_into().unwrap(),
        }
    }

    /// The deployed code a creation code returns, run on a fresh EVM.
    pub fn runtime_of(creation: &[u8]) -> Vec<u8> {
        let mut evm = Context::mainnet()
            .with_db(CacheDB::<EmptyDB>::default())
            .modify_cfg_chained(|c| {
                c.spec = SpecId::BERLIN;
                c.chain_id = 2110;
            })
            .build_mainnet();
        let tx = TxEnv::builder()
            .caller(CALLER)
            .kind(TxKind::Create)
            .data(Bytes::copy_from_slice(creation))
            .gas_limit(TX_GAS)
            .gas_price(0)
            .chain_id(Some(2110))
            .build()
            .expect("tx");
        match evm.transact(tx).expect("revm").result {
            ExecutionResult::Success { output, .. } => output.into_data().to_vec(),
            r => panic!("creation failed: {r:?}"),
        }
    }

    /// Calls Everleaf's reference, untraced.
    pub fn call_everleaf(&mut self, data: Vec<u8>) -> Option<Vec<u8>> {
        let res = self
            .evm
            .transact(Self::tx(EVERLEAF, data))
            .expect("revm")
            .result;
        match res {
            ExecutionResult::Success { output, .. } => Some(output.into_data().to_vec()),
            _ => None,
        }
    }
}
