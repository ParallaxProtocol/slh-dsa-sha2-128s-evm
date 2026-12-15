//! The verifier's deployed code, and Everleaf's reference, run in revm (Berlin,
//! as foundry.toml builds for), with an inspector that records what the
//! verifier executes: every instruction, both directions of every JUMPI, and
//! which entry point of each WOTS+ chain block each layer takes.

use revm::{
    Context, ExecuteEvm, InspectEvm, Inspector, MainBuilder, MainContext,
    handler::MainnetEvm,
    context::{TxEnv, result::ExecutionResult},
    database::{CacheDB, EmptyDB},
    interpreter::{
        CallInputs, CallOutcome, Interpreter,
        interpreter_types::{InputsTr, Jumps},
    },
    primitives::{Address, Bytes, TxKind, U256, address, hardfork::SpecId},
    state::{AccountInfo, Bytecode},
};

use crate::code::Code;

pub const VERIFIER: Address = address!("0x00000000000000000000000000000000000057a1");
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
                        o if o >= 19 && (o - 19) % 16 == 0 && (o - 19) / 16 < 15 => Some(((o - 19) / 16) as u8),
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
                    self.bad_entry.get_or_insert(format!("chain {chain} entered at a non-entry offset (pc {pc})"));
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
        db.insert_account_info(CALLER, AccountInfo { balance: U256::from(10u64).pow(U256::from(30u64)), ..Default::default() });
        for (addr, code) in [(VERIFIER, &verifier.bytes[..]), (EVERLEAF, everleaf)] {
            let code = Bytecode::new_raw(Bytes::copy_from_slice(code));
            db.insert_account_info(addr, AccountInfo { code_hash: code.hash_slow(), code: Some(code), ..Default::default() });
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
        let res = self.evm.inspect_tx(Self::tx_value(VERIFIER, data, U256::from(value))).expect("revm").result;
        let output = match res {
            ExecutionResult::Success { output, .. } => Some(output.into_data().to_vec()),
            _ => None,
        };
        Outcome { output, gas: self.evm.inspector.frame_gas }
    }

    /// Calls Everleaf's reference, untraced.
    pub fn call_everleaf(&mut self, data: Vec<u8>) -> Option<Vec<u8>> {
        let res = self.evm.transact(Self::tx(EVERLEAF, data)).expect("revm").result;
        match res {
            ExecutionResult::Success { output, .. } => Some(output.into_data().to_vec()),
            _ => None,
        }
    }
}
