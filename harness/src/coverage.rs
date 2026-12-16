//! What the runs executed of the verifier, against what it has: the
//! instructions never run, the JUMPIs seen going only one way, and the WOTS+
//! chain entry points (chain, digit) never taken, for accepted signatures
//! and for refused ones apart, over all layers and per layer.

use serde::Serialize;

use crate::code::{Code, opname};

#[derive(Serialize)]
pub struct Run {
    pub from_pc: usize,
    pub to_pc: usize,
    pub instructions: usize,
    pub in_chain_block: bool,
    pub ops: String,
}

#[derive(Serialize)]
pub struct Jumpi {
    pub pc: usize,
    pub not_taken: u64,
    pub taken: u64,
}

#[derive(Serialize)]
pub struct Coverage {
    pub instructions: usize,
    pub instructions_run: usize,
    pub uncovered: Vec<Run>,
    pub jumpis: usize,
    pub jumpis_both_ways: usize,
    pub jumpis_one_way: Vec<Jumpi>,
    /// (chain, digit) pairs FIPS 205 allows (chain 32: digit 0 or 1), never
    /// entered by an accepted signature, over all layers.
    pub chain_digits_missing_accepted: Vec<(u8, u8)>,
    pub chain_digits_missing_refused: Vec<(u8, u8)>,
    /// The same per layer: (layer, chain, digit).
    pub layer_chain_digits_missing_accepted: usize,
    pub layer_chain_digits_total: usize,
    /// accepted entries per [chain][digit], over all layers
    pub accepted_entries: Vec<Vec<u64>>,
}

fn allowed(c: usize, d: usize) -> bool {
    c != 32 || d < 2
}

impl Coverage {
    pub fn compute(
        code: &Code,
        pc_hits: &[u64],
        jumpi: &[[u64; 2]],
        chains: &[[[[u64; 2]; 16]; 35]],
    ) -> Coverage {
        let mut uncovered = Vec::new();
        let mut cur: Option<(usize, usize, Vec<String>, bool)> = None;
        let mut run = 0;
        for &(pc, op) in &code.instructions {
            if pc_hits[pc] > 0 {
                run += 1;
                if let Some((a, b, ops, ch)) = cur.take() {
                    uncovered.push(Run {
                        from_pc: a,
                        to_pc: b,
                        instructions: ops.len(),
                        in_chain_block: ch,
                        ops: summarise(&ops),
                    });
                }
            } else {
                let ch = code.chain_block_pcs[pc];
                match &mut cur {
                    Some((_, b, ops, c)) => {
                        *b = pc;
                        ops.push(opname(op));
                        *c &= ch;
                    }
                    None => cur = Some((pc, pc, vec![opname(op)], ch)),
                }
            }
        }
        if let Some((a, b, ops, ch)) = cur {
            uncovered.push(Run {
                from_pc: a,
                to_pc: b,
                instructions: ops.len(),
                in_chain_block: ch,
                ops: summarise(&ops),
            });
        }

        let jumpi_pcs: Vec<usize> = code
            .instructions
            .iter()
            .filter(|i| i.1 == 0x57)
            .map(|i| i.0)
            .collect();
        let jumpis_one_way: Vec<Jumpi> = jumpi_pcs
            .iter()
            .filter(|&&pc| jumpi[pc][0] == 0 || jumpi[pc][1] == 0)
            .map(|&pc| Jumpi {
                pc,
                not_taken: jumpi[pc][0],
                taken: jumpi[pc][1],
            })
            .collect();

        let mut missing_acc = Vec::new();
        let mut missing_ref = Vec::new();
        let mut accepted_entries = vec![vec![0u64; 16]; 35];
        let mut layer_missing = 0;
        let mut layer_total = 0;
        for c in 0..35 {
            for d in 0..16 {
                if !allowed(c, d) {
                    continue;
                }
                let acc: u64 = chains.iter().map(|l| l[c][d][1]).sum();
                let rf: u64 = chains.iter().map(|l| l[c][d][0]).sum();
                accepted_entries[c][d] = acc;
                if acc == 0 {
                    missing_acc.push((c as u8, d as u8));
                }
                if rf == 0 {
                    missing_ref.push((c as u8, d as u8));
                }
                for l in chains {
                    layer_total += 1;
                    if l[c][d][1] == 0 {
                        layer_missing += 1;
                    }
                }
            }
        }

        Coverage {
            instructions: code.instructions.len(),
            instructions_run: run,
            uncovered,
            jumpis: jumpi_pcs.len(),
            jumpis_both_ways: jumpi_pcs.len() - jumpis_one_way.len(),
            jumpis_one_way,
            chain_digits_missing_accepted: missing_acc,
            chain_digits_missing_refused: missing_ref,
            layer_chain_digits_missing_accepted: layer_missing,
            layer_chain_digits_total: layer_total,
            accepted_entries,
        }
    }

    pub fn print(&self) {
        println!(
            "instructions run: {} of {} ({} uncovered runs)",
            self.instructions_run,
            self.instructions,
            self.uncovered.len()
        );
        let chain_only = self
            .uncovered
            .iter()
            .filter(|r| r.in_chain_block && r.ops.split_whitespace().all(|o| o == "INVALID"))
            .count();
        println!("  of which only the chain blocks' INVALID padding: {chain_only}");
        for r in self
            .uncovered
            .iter()
            .filter(|r| !(r.in_chain_block && r.ops.split_whitespace().all(|o| o == "INVALID")))
        {
            println!(
                "  pc {:5}..{:5} ({} instr{}): {}",
                r.from_pc,
                r.to_pc,
                r.instructions,
                if r.in_chain_block {
                    ", chain block"
                } else {
                    ""
                },
                r.ops
            );
        }
        println!(
            "JUMPIs taken both ways: {} of {}",
            self.jumpis_both_ways, self.jumpis
        );
        for j in &self.jumpis_one_way {
            println!(
                "  pc {:5}: not taken {}, taken {}",
                j.pc, j.not_taken, j.taken
            );
        }
        let fmt = |v: &[(u8, u8)]| {
            v.iter()
                .map(|(c, d)| format!("{c}:{d}"))
                .collect::<Vec<_>>()
                .join(" ")
        };
        println!(
            "chain entries (chain:digit) never taken by an accepted signature: {}",
            if self.chain_digits_missing_accepted.is_empty() {
                "none".into()
            } else {
                fmt(&self.chain_digits_missing_accepted)
            }
        );
        println!(
            "  never taken by a refused one: {}",
            if self.chain_digits_missing_refused.is_empty() {
                "none".into()
            } else {
                fmt(&self.chain_digits_missing_refused)
            }
        );
        println!(
            "  (layer, chain, digit) never taken by an accepted signature: {} of {}",
            self.layer_chain_digits_missing_accepted, self.layer_chain_digits_total
        );
    }
}

impl Coverage {
    /// What --require-coverage holds a run to, as a list of shortfalls:
    /// every instruction but the chain blocks' INVALID padding, both ways
    /// of every JUMPI, and every (chain, digit) entry, by a refused input and
    /// by an accepted signature. Chain 33's rare digits come from grind.rs:
    /// refused inputs searched for each run, valid signatures from
    /// vectors/chain33.json.
    pub fn shortfalls(&self) -> Vec<String> {
        let mut v = Vec::new();
        for r in &self.uncovered {
            if !(r.in_chain_block && r.ops.split_whitespace().all(|o| o == "INVALID")) {
                v.push(format!(
                    "instructions at pc {}..{} never ran",
                    r.from_pc, r.to_pc
                ));
            }
        }
        for j in &self.jumpis_one_way {
            v.push(format!("the JUMPI at pc {} went one way only", j.pc));
        }
        for (c, d) in &self.chain_digits_missing_refused {
            v.push(format!(
                "chain {c} digit {d} never entered by a refused input"
            ));
        }
        for (c, d) in &self.chain_digits_missing_accepted {
            v.push(format!(
                "chain {c} digit {d} never entered by an accepted signature"
            ));
        }
        v
    }
}

fn summarise(ops: &[String]) -> String {
    if ops.len() <= 12 {
        ops.join(" ")
    } else {
        format!(
            "{} ... {}",
            ops[..8].join(" "),
            ops[ops.len() - 3..].join(" ")
        )
    }
}
