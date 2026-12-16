# Proofs of the verifier's word arithmetic

Lean 4 proofs that the bit tricks in `../src/SlhDsaSha2_128sVerifier.yul`
compute what FIPS 205 defines, for every input. Each is proved by
`bv_decide`, which reduces the statement to SAT. The tests sample inputs;
these cover all of them.

The proofs are about the verifier's own code: `yul2lean.py` parses the Yul
and translates what `model.txt` names (whole functions, single lines, runs
of lines) into `VerifierProofs/Model.lean`, with the EVM's semantics where
Lean's differ (`VerifierProofs/Evm.lean`). No theorem restates a line of
Yul about values by hand. A change to a modelled line changes the model:
`make proofs` regenerates it, CI fails if the committed one is stale, and
the proofs then hold of the new code or fail.

```sh
python3 -I yul2lean.py   # regenerates VerifierProofs/Model.lean (--check: fails if stale)
lake build               # needs elan; the toolchain is pinned in lean-toolchain
./check-sync.sh          # the lines still restated by hand are in the source
```

or `make proofs` from the repository root. CI runs all three.

| File                          | What it proves                                                                                                                                                                                                                                                                                                                                                  |
| ----------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `VerifierProofs/Fips205.lean` | No theorems: FIPS 205's definitions (byte strings, `toInt`, `base_2b`, Algorithm 8's digits and checksum, `ADRS` and `ADRSc`), written from the standard.                                                                                                                                                                                                       |
| `VerifierProofs/Model.lean`   | No theorems: the verifier's code, generated.                                                                                                                                                                                                                                                                                                                    |
| `VerifierProofs/Wots.lean`    | `wotsDigits`'s checksum (its sum taken mod 65535) is Algorithm 8's, of the node at 0x56; each chain's entry offset (the 35 `verbatim` calls' arguments) is (16 · d + 19) mod 256 for its FIPS 205 digit d, and chain 32's jump condition is its digit; no node needs more than 510 chain steps a layer; the forced worst case `VERIFY_GAS_BOUND` is measured on is exactly that maximum. |
| `VerifierProofs/Digest.lean`  | `md`, `idxTree` and `idxLeaf` are Algorithm 20's byte fields and reductions; the 14 FORS indices are `base_2b(md, 12, 14)`.                                                                                                                                                                                                                                     |
| `VerifierProofs/Trees.lean`   | The 14 FORS multipliers are each tree's leaf index (from those indices) times the constant, and the authentication paths' the leaf times theirs; at every level and for every leaf they give FIPS 205's tree index and the bit that sets the node order; each level's writes (index, authentication node, the hash below) leave exactly that index and order in the buffer H hashes. |
| `VerifierProofs/Adrs.lean`    | Every compressed address the verifier writes (FORS_TREE in each height's buffer, FORS_ROOTS, WOTS_HASH with its chain and hash-address bytes, WOTS_PK, TREE over the FORS buffers) is FIPS 205's `ADRSc` of the address the standard sets there, with `PK.seed`'s padding left zero, in the chains' buffer too, which overlaps the leaf buffer; stepping a tree index up is a shift right. |
| `VerifierProofs/Mem.lean`, `Ops.lean` | No theorems but frame lemmas: byte memory, and the memory operations `yul2lean.py` translates straight-line code into (the FORS section, `Model.forsOps`), run with SHA-256 any function. |
| `VerifierProofs/Layout.lean`  | Where the FORS section's writes land, for any memory and any hash function. `fors`: the generated FORS code (`Model.forsOps`) makes exactly FIPS 205's 183 SHA-256 calls: each tree's F over its secret value and its 12 levels over the buffer's prefix, the tree index and the node and authentication node in FIPS 205's order (its signature bytes at s + 16 + 208 · i in calldata), then `T_k` over T's prefix, the FORS_ROOTS address and the 14 roots. Built from one level (`level`), a walk of levels by induction (`walk`), a tree (`tree`), and the 14 trees, the prefills and the signature's four copies into SIG chained with their frame facts checked by evaluation. |
| `VerifierProofs/FipsLayout.lean` | `fors_fips`: run from memory zero below SIG, with any hash function, the generated FORS code makes exactly Algorithm 17's calls in FIPS 205's terms: for tree i, with x = i · 2^12 + its index from md, F over PK.seed ‖ 0^48 ‖ ADRSc(FORS_TREE, idx_tree, idx_leaf, 0, x) ‖ its secret value, then at each height k, H over PK.seed ‖ 0^48 ‖ ADRSc(FORS_TREE, …, k, x >>> k) ‖ the node below and the authentication node in the order bit k − 1 of x gives, and last T_k over PK.seed ‖ 0^48 ‖ ADRSc(FORS_ROOTS, …) ‖ the 14 roots; the secret values and authentication nodes are the signature's bytes, each node the first 16 bytes of the hash below. |
| `VerifierProofs/AuthLayout.lean` | `auth_fips`: a hypertree layer's generated authentication-path code (`Model.authOps`) makes exactly Algorithm 11's calls in FIPS 205's terms, for any hash function: T_len over PK.seed ‖ 0^48 ‖ ADRSc(WOTS_PK, layer, tree, leaf) ‖ the 35 chain ends in T, then at each height k = 1..9, H over PK.seed ‖ 0^48 ‖ ADRSc(TREE, layer, tree, k, leaf >>> k) ‖ the node below and authentication node k − 1 in the order bit k − 1 of the leaf gives; the layer's node is left at 0x56. It takes the height buffers' seed, padding and heights as the FORS prefill leaves them. |
| `VerifierProofs/HmsgLayout.lean` | `hmsg`: the generated `H_msg` code (`Model.hmsgOps`, slhVerify's first lines) makes two SHA-256 calls, over R ‖ PK.seed ‖ PK.root ‖ M′ (R the signature's first 16 bytes, M′ what the dispatch left at 0x82e) and over R ‖ PK.seed ‖ that hash ‖ toByte(0, 4), and the digest it reads back is the second hash, whose first 30 bytes are FIPS 205's H_msg (MGF1-SHA-256's first block), for any hash function. `mprime`: verify's generated dispatch code (`Model.mprimeOps`) leaves exactly M′ = toByte(0, 1) ‖ toByte(\|ctx\|, 1) ‖ ctx ‖ M at 0x82e, ctx and M from calldata. |
| `VerifierProofs/Memory.lean`  | the root comparison is 1 exactly when all 128 bits of `PK.root` match; `bytesArg` refuses or returns an argument wholly within the calldata; `verify`'s decoding goes on only for keys of 32 to 287 bytes and 7,856-byte signatures within the calldata, the sums not wrapping.                       |

## What they don't cover

- **The memory layout, beyond FORS and the authentication paths.**
  `FipsLayout.fors_fips` and `AuthLayout.auth_fips` prove those sections',
  on the generated code, in FIPS 205's terms, and `HmsgLayout.hmsg`
  `H_msg`'s and M′'s. Still to do: the WOTS+ chains (raw bytecode, their memory effects to be modelled from
  `check_chains.py`'s template) and T_len's chain ends, and composing the
  sections over the 7 layers (each layer's prefixes as FORS left them, its
  node from the one before). There, where each value is written is still
  restated by hand: the theorems about buffers take windows of bytes at fixed
  addresses (`mstore(B + 0x52, X)` and the like), and `check-sync.sh` fails
  unless each line they restate (`modelled-lines.txt`) is still in the
  source verbatim. That each level's writes land in the buffer the next
  hash reads (B + 0x52, B + 0x56, B + 0x66 for that level's B), and that the
  buffers don't overlap where it matters, is checked by review and the
  tests, not proved: the proofs take one buffer at a time.
- **The generator.** `yul2lean.py` is trusted to translate the Yul it
  accepts faithfully: a small parser and one rule per builtin, refusing
  anything else. It is short enough to review whole.
- **FIPS 205's definitions** in `Fips205.lean` are written from the standard
  and checked by review and by the tests (NIST's vectors), not proved.
- **The raw bytecode of the chains.** It isn't Yul, so it can't be stated
  here. `../script/check_chains.py` holds every byte of it to an
  opcode-level template; the template's layout (offset 16 j + 19 is the step
  with hash address j) is what `Wots.lean`'s entry offsets are proved
  against; the tests run it on every digit.
- **The algorithm as a whole**: that the verifier calls these pieces in
  FIPS 205's order, chains and trees included. The test suite and the
  differential harness (`../harness/`) cover that. SHA-256 is the
  precompile's.
- **The proof checker.** `bv_decide` trusts Lean's compiled LRAT checker,
  not only its kernel.
