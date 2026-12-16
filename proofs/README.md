# Proofs of the verifier's arithmetic and memory layout

Lean 4 proofs about `../src/SlhDsaSha2_128sVerifier.yul`, for every input
and any hash function. The headline is `Dispatch.lean`: the runtime code,
generated whole from the Yul, returns what its ABI promises, in FIPS 205's
terms. `verify(key, hash, signature)` returns 0x024ad318 exactly when its
arguments decode and slh_verify (Algorithm 24) accepts the hash under the
key's context, else 0xffffffff, never reverting; `verifyInternal` returns
1 exactly when slh_verify_internal (Algorithm 20) accepts; both are
written from the standard in `Spec.lean`. Beneath that,
`Compose.slhVerify_fips`: `slhVerify` returns 1 exactly when
slh_verify_internal accepts, and 0 otherwise. Under it: the bit tricks compute
what FIPS 205 defines (each proved by `bv_decide`, which reduces the
statement to SAT), and each memory section (H_msg and M′, the FORS trees,
each hypertree layer's WOTS+ chains and authentication path) makes exactly
FIPS 205's hash calls. The tests sample inputs; these cover all of them.

The proofs are about the verifier's own code: `yul2lean.py` parses the Yul
and translates what `model.txt` names (whole functions, single lines, runs
of lines, straight-line memory code, the bytes of the chains' `verbatim`
blocks, and `slhVerify` and the runtime code whole, as those sections
with the words, loop, calls and control flow between them) into `VerifierProofs/Model.lean`, with the EVM's
semantics where Lean's differ (`VerifierProofs/Evm.lean`), and the EVM's
semantics for the opcodes the raw bytecode uses (`VerifierProofs/Bytecode.lean`).
No theorem restates a line of Yul or a byte of bytecode by hand. A change to a modelled line changes the model:
`make proofs` regenerates it, CI fails if the committed one is stale, and
the proofs then hold of the new code or fail.

```sh
python3 -I yul2lean.py   # regenerates VerifierProofs/Model.lean (--check: fails if stale)
lake build               # needs elan; the toolchain is pinned in lean-toolchain
lake env lean Axioms.lean # every theorem: no sorry, no axiom but Lean's and bv_decide's
```

or `make proofs` from the repository root. CI runs all three. `lake build`
only warns of a `sorry`; `Axioms.lean` fails on one, and on any axiom
the proofs declare.

| File                          | What it proves                                                                                                                                                                                                                                                                                                                                                  |
| ----------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `VerifierProofs/Fips205.lean` | No theorems: FIPS 205's definitions (byte strings, `toInt`, `base_2b`, Algorithm 8's digits and checksum, `ADRS` and `ADRSc`), written from the standard.                                                                                                                                                                                                       |
| `VerifierProofs/Model.lean`   | No theorems: the verifier's code, generated.                                                                                                                                                                                                                                                                                                                    |
| `VerifierProofs/Wots.lean`    | `wotsDigits`'s checksum (its sum taken mod 65535) is Algorithm 8's, of the node at 0x56; each chain's entry offset (the 35 `verbatim` calls' arguments) is (16 · d + 19) mod 256 for its FIPS 205 digit d, and chain 32's jump condition is its digit; no node needs more than 510 chain steps a layer; the forced worst case `VERIFY_GAS_BOUND` is measured on is exactly that maximum. |
| `VerifierProofs/Digest.lean`  | `md`, `idxTree` and `idxLeaf` are Algorithm 20's byte fields and reductions; the 14 FORS indices are `base_2b(md, 12, 14)`.                                                                                                                                                                                                                                     |
| `VerifierProofs/Trees.lean`   | The 14 FORS multipliers are each tree's leaf index (from those indices) times the constant, and the authentication paths' the leaf times theirs; at every level and for every leaf they give FIPS 205's tree index and the bit that sets the node order; each level's writes (index, authentication node, the hash below) leave exactly that index and order in the buffer H hashes. |
| `VerifierProofs/Adrs.lean`    | Every compressed address the verifier writes (FORS_TREE in each height's buffer, FORS_ROOTS, WOTS_PK, TREE over the FORS buffers) is FIPS 205's `ADRSc` of the address the standard sets there, with `PK.seed`'s padding left zero (WOTS_HASH: ChainLayout.lean); stepping a tree index up is a shift right. |
| `VerifierProofs/Mem.lean`, `Ops.lean` | No theorems but frame lemmas: byte memory, and the memory operations `yul2lean.py` translates straight-line code into (`Model.forsOps` and the other sections), run with SHA-256 any function; a `verbatim` block is run as bytecode. |
| `VerifierProofs/Bytecode.lean` | No theorems but one per opcode: the EVM's semantics for the opcodes the chains' raw bytecode uses, SHA-256 any function, stricter than the EVM where that is simpler (jumps only forward, so every run ends; a stack only the block's inputs deep), so a run that succeeds here does the same on the EVM. |
| `VerifierProofs/Chains.lean`  | `script/check_chains.py`'s template for the chains in Lean (`chainB`, `chain32B`), and what it does run as bytecode: `chain_run`, for every digit d, entered at (16 d + 19) mod 256, runs the steps with hash addresses d..14, each writing its address at 0x56 and hashing W's 102 bytes from 0x01 over the payload, the last into its T slot, or for d = 15 copies the payload there; `chain32_run` the same for chain 32's two digits. |
| `VerifierProofs/ChainLayout.lean` | The 35 `verbatim` blocks in the Yul are the template's (`chainCode_eq`, by evaluation). `chains_fips`: a layer's generated chain section (`Model.chainOps`) makes exactly wots_pkFromSig's chain calls (Algorithm 8, lines 8-11, with Algorithm 5): chain c from its signature element and the node's digit d, F over PK.seed ‖ 0^48 ‖ ADRSc(WOTS_HASH, layer, tree, leaf, c, j) ‖ tmp for j = d..14, its end in T's slot c; no block fails, and nothing is written outside W, T's slots and SIG. `layer_fips`: with the authentication path after it, T_len reads FIPS 205's WOTS+ public-key input, and the layer's node is left at 0x56. `wseed`: `mstore(1, seedWord)` leaves the W seed and padding the chains take. |
| `VerifierProofs/Layout.lean`  | Where the FORS section's writes land, for any memory and any hash function. `fors`: the generated FORS code (`Model.forsOps`) makes exactly FIPS 205's 183 SHA-256 calls: each tree's F over its secret value and its 12 levels over the buffer's prefix, the tree index and the node and authentication node in FIPS 205's order (its signature bytes at s + 16 + 208 · i in calldata), then `T_k` over T's prefix, the FORS_ROOTS address and the 14 roots. Built from one level (`level`), a walk of levels by induction (`walk`), a tree (`tree`), and the 14 trees, the prefills and the signature's four copies into SIG chained with their frame facts checked by evaluation. |
| `VerifierProofs/FipsLayout.lean` | `fors_fips`: run from memory zero below SIG, with any hash function, the generated FORS code makes exactly Algorithm 17's calls in FIPS 205's terms: for tree i, with x = i · 2^12 + its index from md, F over PK.seed ‖ 0^48 ‖ ADRSc(FORS_TREE, idx_tree, idx_leaf, 0, x) ‖ its secret value, then at each height k, H over PK.seed ‖ 0^48 ‖ ADRSc(FORS_TREE, …, k, x >>> k) ‖ the node below and the authentication node in the order bit k − 1 of x gives, and last T_k over PK.seed ‖ 0^48 ‖ ADRSc(FORS_ROOTS, …) ‖ the 14 roots; the secret values and authentication nodes are the signature's bytes, each node the first 16 bytes of the hash below. |
| `VerifierProofs/AuthLayout.lean` | `auth_fips`: a hypertree layer's generated authentication-path code (`Model.authOps`) makes exactly Algorithm 11's calls in FIPS 205's terms, for any hash function: T_len over PK.seed ‖ 0^48 ‖ ADRSc(WOTS_PK, layer, tree, leaf) ‖ the 35 chain ends in T, then at each height k = 1..9, H over PK.seed ‖ 0^48 ‖ ADRSc(TREE, layer, tree, k, leaf >>> k) ‖ the node below and authentication node k − 1 in the order bit k − 1 of the leaf gives; the layer's node is left at 0x56. It takes the height buffers' seed, padding and heights as the FORS prefill leaves them. |
| `VerifierProofs/HmsgLayout.lean` | `hmsg`: the generated `H_msg` code (`Model.hmsgOps`, slhVerify's first lines) makes two SHA-256 calls, over R ‖ PK.seed ‖ PK.root ‖ M′ (R the signature's first 16 bytes, M′ what the dispatch left at 0x82e) and over R ‖ PK.seed ‖ that hash ‖ toByte(0, 4), and the digest it reads back is the second hash, whose first 30 bytes are FIPS 205's H_msg (MGF1-SHA-256's first block), for any hash function. `mprime`: verify's generated dispatch code (`Model.mprimeOps`) leaves exactly M′ = toByte(0, 1) ‖ toByte(\|ctx\|, 1) ‖ ctx ‖ M at 0x82e, ctx and M from calldata. |
| `VerifierProofs/Spec.lean`    | No theorems: FIPS 205's verification written from the standard, the hash any function: H_msg and F, H, T for SHA2 category 1 (§11.2.1), chain (Algorithm 5), wots_pkFromSig (8), xmss_pkFromSig (11), ht_verify (12), fors_pkFromSig (17), slh_verify_internal (20). |
| `VerifierProofs/Compose.lean` | `slhVerify_fips`: the generated `slhVerify` (`Model.slhVerifyProg`) returns 1 exactly when `Spec.slhVerifyInternal` accepts (M′ at 0x82e, the signature at s in calldata, the key), 0 otherwise, and runs no failing bytecode, from memory zero below 0x7fe, for any hash function. Built from `fors_spec` and `layer_spec` (the FORS section and a layer leave Algorithm 17's and Algorithm 11's nodes at 0x56), `loop_spec` (the loop is Algorithm 12's), and frame facts checked by evaluation on the generated operations (`fors_after`, `layer_keep`: each section leaves the next the prefixes it assumes). |
| `VerifierProofs/Dispatch.lean` | The generated runtime code (`Model.runtimeProg`), from memory zero below 0x7fe: `verify_fips`: on verify's selector it returns 0x024ad318 exactly when the decoding accepts (`Model.verifyDecode`) and `Spec.slhVerify` accepts the hash, the signature and the key's context under its PK, else 0xffffffff; `verifyInternal_fips`: 1 exactly when the signature is 7,856 bytes, M′ under 2^16 and both decode, and `Spec.slhVerifyInternal` accepts, else 0; `validKey_ret`, `gas_bound`; `unknown_reverts`, `callvalue_reverts`. |
| `VerifierProofs/Memory.lean`  | the root comparison is 1 exactly when all 128 bits of `PK.root` match; `bytesArg` refuses or returns an argument wholly within the calldata; `verify`'s decoding goes on only for keys of 32 to 287 bytes and 7,856-byte signatures within the calldata, the sums not wrapping.                       |

## What they don't cover

- **The ABI's decoding, as a standard.** What `verify` and `verifyInternal`
  accept is stated as the generated decoding (`Model.verifyDecode`,
  `Model.bytesArg`), which `Memory.lean` characterizes (offsets under
  2^32, lengths, the arguments within the calldata, nothing wrapping), not
  against a separate ABI specification.
- **Gas.** A hash call is taken to succeed, as the header argues; how much
  gas the verifier needs is measured (`VERIFY_GAS_BOUND`), not proved.
- **The compiler.** The proofs reason about the Yul, and about the chains'
  `verbatim` bytecode. That solc compiles the rest faithfully is trusted,
  not proved. The deployed code is checked by the tests, the harness, and
  the symbolic checks (`test/symbolic`).
- **The generator.** `yul2lean.py` is trusted to translate the Yul it
  accepts faithfully: a small parser and one rule per builtin, refusing
  anything else. It is short enough to review whole.
- **FIPS 205's definitions** in `Fips205.lean` are written from the standard
  and checked by review and by the tests (NIST's vectors), not proved.
- **The EVM semantics of the chains' bytecode.** `Bytecode.lean` is
  written from the Yellow Paper for the opcodes the chains use and is
  trusted, like `yul2lean.py`, to say what the EVM does with them; it takes
  CALLVALUE as 0 and a SHA-256 call as succeeding, as the verifier's header
  argues (`Ops.lean` takes the same of every hash call), and doesn't model
  gas.
- **SHA-256** is the precompile's: the proofs hold for any hash function.
- **The proof checker.** `bv_decide` trusts Lean's compiled LRAT checker,
  not only its kernel.
