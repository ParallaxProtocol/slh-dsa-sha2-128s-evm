# SLH-DSA-SHA2-128s verifier for the EVM

A stateless verifier for SLH-DSA-SHA2-128s signatures (FIPS 205, the
standardized SPHINCS+), written in Yul and tuned for gas. It implements
ERC-7913 `verify` for pure SLH-DSA (FIPS 205 Algorithm 24) over a 32-byte
digest. The signing context is part of the key, so one deployment serves
every application, each under its own context.

**Status: not audited.** The tests and proofs below are extensive, but no
external audit has reviewed this code yet. Use it at your own risk.

| What                                                         | Gas / size   |
| ------------------------------------------------------------ | ------------ |
| `verify`, average of 32 random signatures (cold)             | ≈ 529k       |
| `verify`, forced worst case, verifier only, 255-byte context | 920,246      |
| `verify`, forced worst case, through a Solidity call (cold)  | 946,216      |
| `VERIFY_GAS_BOUND`, for any context of 0 to 255 bytes        | 950,000      |
| runtime code                                                 | 17,970 bytes |

Measured with solc 0.8.30 for Berlin, Foundry 1.2.3. For comparison,
Everleaf's Solidity library, the reference the tests check this one
against, averaged about 935k on the same 32 signatures under the same
build settings.

## Interface

```solidity
interface ISlhDsaSha2_128sVerifier {
    // 0x024ad318 when `signature` (7,856 bytes) is valid for `hash` under
    // `key` (PK.seed || PK.root || ctx: 32 bytes, then a context of 0 to 255),
    // else 0xffffffff. Never reverts on its input, including calldata that
    // isn't strictly ABI-encoded.
    function verify(bytes calldata key, bytes32 hash, bytes calldata signature) external view returns (bytes4);
    function validKey(bytes calldata key) external pure returns (bool); // 32 to 287 bytes
    function VERIFY_GAS_BOUND() external pure returns (uint256); // most gas verify can cost
    // slh_verify_internal (Algorithm 20) over any M', for NIST's vectors.
    // Not domain-separated and not bounded by VERIFY_GAS_BOUND: never use it
    // to authorise anything.
    function verifyInternal(bytes32 pk, bytes calldata mPrime, bytes calldata signature) external view returns (bool);
}
```

`verify` checks the signature over M' = `0x00 || len(ctx) || ctx || hash`,
`ctx` being the key's bytes past the first 32. The verifier has no storage,
no owner and no constructor arguments, and calls nothing but the SHA-256
precompile. Its gas depends only on the WOTS+ chain lengths and the key's
length, never on an early exit, so `VERIFY_GAS_BOUND`, measured with the
longest key, is a true upper bound that a contract can forward as a fixed
gas limit. The code uses no opcode newer than Berlin, so it runs on any EVM
chain from Berlin on.

## Contexts

The context separates applications: a signature made under one context is
refused under a key carrying any other, so the same SLH-DSA key can sign for
two applications without one's signatures being replayed to the other.

The verifier takes the context from the key and checks nothing else about
it. Whoever stores the key chooses the context, once: a caller of `verify`
passes only a hash. So an application must store, or accept, only keys that
end in its own context, for example by building the key itself from the
public key and its context, and refusing any other. Parallax Wallet's
accounts use `"parallax/account/v1"`, a 51-byte key.

`test/Contexts.t.sol` checks keys with an empty context, a 31-byte one and a
255-byte one: each accepts signatures under its own context only, and
`VERIFY_GAS_BOUND` holds for the longest.

## How it's tested

- **NIST**: every SLH-DSA-SHA2-128s verification case in ACVP-Server's
  sample vectors (399: releases v1.1.0.37, .38, .40, .44 and .44's
  `-tr1` sets, which share no signature), through `verifyInternal`:
  sigVer's valid and invalid cases (R, FORS or hypertree changed, message
  changed, signature a byte short or long) and sigGen's signatures, for
  the internal interface, pure SLH-DSA with a context, and HashSLH-DSA
  over each of FIPS 205's 12 pre-hash functions, M′ computed by
  `testdata/extract_acvp.py` (`testdata/acvp-sha2-128s.json.gz`).
- **The SPHINCS+ team's KATs**: the 100 of their reference
  implementation's FIPS 205 branch verify; 25 each of SPHINCS+ 3.1 and
  round 3 are refused, valid SPHINCS+ but not FIPS 205, which reads the
  FORS indices' bits in the other order (`testdata/extract_sphincs.py`,
  `testdata/sphincs-sha2-128s.json.gz`). The harness runs both files
  through the verifier, Everleaf and RustCrypto too.
  CI checks both files are what the extractors make from their sources
  (`script/check-vectors.sh`): each fetched at a pinned release or commit
  and checked against a pinned hash, the SPHINCS+ KATs rebuilt from the
  reference at pinned commits, the FIPS 205 branch's matching the SHA-256
  it publishes.
- **Three other implementations**: signatures from
  [circl](https://github.com/cloudflare/circl) (through `tools/pqsign` and
  `vm.ffi`, over random keys, digests and randomizers), from OpenSSL
  (`testdata/openssl-sha2-128s.json`, made by `testdata/gen_openssl.py`), and
  differential fuzzing against Everleaf's pq-verifiers (MIT), vendored
  unmodified in `test/vendor/everleaf` (commit in `COMMIT`). Everleaf is now
  Qloak, and the library is at
  [Qloak-ai/pq-verifiers](https://github.com/Qloak-ai/pq-verifiers). Its
  history was rewritten, so the commit in `COMMIT` is no longer published,
  but `SlhDsaSha2.sol` there (d93cab9) is byte-identical to the vendored copy.
- **Every byte and bit**: a change to any one of the signature's 7,856 bytes,
  or a flip of any bit of the key or the digest, is refused, checked
  exhaustively, not sampled. A test copy (below) shows the comparison with
  `PK.root` covers all 128 bits.
- **The digest's edge cases**: vectors signed with randomizers chosen so that
  `md`, `idx_tree` and `idx_leaf` land where a wrong mask or offset fails.
- **Strict decoding**: an argument not wholly inside the calldata is refused,
  never read past its end.
- **Stateless**: `script/check-opcodes.sh` refuses any opcode that reads or
  changes state or reads the block or transaction, and a test records a
  verification calling only the SHA-256 precompile.
- **Raw bytecode**: the 35 WOTS+ chains are `verbatim` bytecode that jumps to
  the step a chain's digit starts at. `script/check_chains.py` requires them
  to be, byte for byte, an opcode-level template it prints with `--show`.
- **Gas**: `VERIFY_GAS_BOUND` is measured on a copy with every chain forced
  to its full length, and must sit within 2% above it.
- **Differential and coverage harness** (`harness/`, Rust): random keys,
  contexts and digests signed by RustCrypto's `slh-dsa`, OpenSSL and circl,
  which must give the same bytes for the same randomizer; every signature
  then run, unchanged and changed some 30 ways (bits, blocks, swapped
  layers and FORS trees, parts of another signature by the same key, the
  key's seed, root and context, lengths, the calldata laid out otherwise
  or cut short), through the verifier's deployed code in revm and through
  RustCrypto, OpenSSL, circl and Everleaf, which must all agree. Every call
  must answer one of the two values, never revert, and stay under
  `VERIFY_GAS_BOUND`; every well-formed one must enter all 245 chains, its
  first layer's 35 digits FIPS 205's (`harness/src/fips205.rs`) whether it
  is accepted or not. It records what of the bytecode ran, and
  `--require-coverage` fails unless every instruction (but the chains'
  `INVALID` padding) ran, every `JUMPI` went both ways, and every chain was
  entered at every digit, by refused inputs and by accepted signatures.
  Chain 33, the checksum's middle nibble, rarely takes most of its digits:
  refused inputs are searched for each run, and valid signatures for
  digits 3 to 10 were searched for once (`harness/vectors/chain33.json`,
  made by `--grind-valid`) and are signed again every run, with a valid
  signature ending in a zero byte: cut from the calldata, that byte reads
  back as the same 0, so only the bounds check refuses it.
  Raw calldata (`harness/src/raw.rs`, `--raw R` calls per signature):
  arbitrary bytes for every entry point, unknown selectors, calldata under
  4 bytes and calls with value, the signed arguments placed at random
  offsets among junk, overlapping, out of order or cut short, offsets and
  lengths at the decoding rules' limits (2^32, 32 and 287 bytes, 7,856,
  2^16, all ones), each judged by an independent decoder written from the
  rules the verifier states and RustCrypto: it must return exactly that,
  or revert exactly where that says. `--require-coverage` also holds raw
  calls to reach acceptance by both `verify` and `verifyInternal`, and
  every entry point.
  Gas is checked where a caller meets it, through a contract that forwards
  an exact amount: for every valid signature and some other inputs, the
  least amount that answers, that `VERIFY_GAS_BOUND` answers, and that less
  fails rather than answers wrong (the verifier forwards `gas()` to SHA-256,
  so a short call could otherwise lose a hash and go on); and for the
  forced worst-case copy, the least amount at every context length, 0 to
  255, which the bound must cover. `--gas-sweep` forwards every amount from
  0 up to past that least one, for a few inputs.
  `--mutation-score N` checks the harness itself: N copies of the verifier,
  each one byte changed (a constant, or an opcode swapped for a kin), must
  each draw a finding from a short pass that the unchanged code passes
  clean; it lists the survivors, and fails if there are any. CI runs 150
  copies at a fixed seed (`make mutation-score`) and the gas sweep
  (`make gas-sweep`), and requires the harness to pass `cargo fmt` and
  `clippy`.
- **Symbolic checks** (`test/symbolic`, halmos): the deployed code, every
  calldata byte a check doesn't fix symbolic, every call a STATICCALL.
  For `verify` and `verifyInternal`, at several layouts (the arguments in
  any order, at odd offsets, junk between and after them), a signature
  with its top layer's 704 bytes symbolic is answered exactly as Everleaf
  answers it, without reverting: acceptance goes through the root those
  bytes give. Earlier layers can't be symbolic, as their roots pick the
  next layer's chain entry points. With every length symbolic, anything
  but a 32- to 287-byte key and a 7,856-byte signature within the calldata
  gets 0xffffffff (for `verifyInternal`, false), also at offsets of 2^32
  and over. `validKey` is exact, `VERIFY_GAS_BOUND` returns its bound, and
  any other selector, calldata under 4 bytes, or a call with value
  reverts. halmos leaves SHA-256 uninterpreted even on a concrete input;
  `script/halmos_sha256.py` computes it there, and fixes halmos 0.3.3's
  width for a symbolic input. Each verifier copy with one decoding rule
  loosened, or the root comparison one bit short, fails a check (CI runs
  them, `script/symbolic-mutants.sh`). The only one that passes drops the
  key offset's 2^32 bound, which doesn't change the answer: a wrapped
  offset reads a length that is refused.
- **Lean 4 proofs** (`proofs/`): for any hash function, the verifier's
  runtime code returns what its ABI promises in FIPS 205's terms:
  `verify` 0x024ad318 exactly when its arguments decode and slh_verify
  (Algorithm 24, written from the standard) accepts, else 0xffffffff;
  `verifyInternal` 1 exactly when slh_verify_internal accepts
  (`Dispatch.lean`, on `Compose.slhVerify_fips`). Under it, the
  verifier's word arithmetic (the WOTS+
  checksum and the chains' entry offsets, the digest's fields, the FORS and
  authentication-path indices, every compressed address, `H_msg`'s inputs,
  the root comparison, and the decoding's bounds) computes what FIPS 205
  defines, for every input, proved with `bv_decide`; and section by
  section (`H_msg` and M′, the FORS trees, each layer's WOTS+ chains, run
  as raw bytecode, and its authentication path), the hash calls the code
  makes are FIPS 205's, for any hash function. The code they reason about
  is generated from the Yul (`proofs/yul2lean.py`), the chains' bytecode
  included, not restated by hand; CI fails if the generated model is
  stale. See [proofs/README.md](proofs/README.md) for what they don't
  cover.

`script/gen-test-copies.sh` builds the test copies of the verifier
(`test/utils/VerifierCopies.json`): the forced worst case, the root-comparison
copy. CI regenerates them and fails if they
changed.

## Build and test

Needs Foundry 1.2.3, Go 1.27 (for the test signer), Python 3 and jq;
`make test-ci` also network access, git, unzip and a C compiler (to fetch
the test vectors' sources and build the SPHINCS+ KATs). The
proofs need [elan](https://github.com/leanprover/elan), the harness Rust
1.85 or later, Perl and make (it builds its own OpenSSL, 3.5 or later being
needed for SLH-DSA), the symbolic checks halmos 0.3.3.

```sh
git clone --recursive <this repository>
make test      # builds tools/bin/pqsign, runs forge test
make test-ci   # CI: more fuzzing, opcode gate, chain template, test vectors' sources, test copies current
make proofs    # the Lean model generated from the Yul, the proofs, then their axioms
make symbolic  # halmos over the deployed code
make symbolic-mutants  # each verifier copy in script/symbolic-mutants.sh fails a symbolic check
make diff      # differential and coverage harness; DIFF_ARGS="--keys 2000 --seed 5" for a longer run
make mutation-score    # 150 one-byte verifier copies, each must draw a harness finding
make gas-sweep         # every gas amount to a few inputs fails or answers right
```

Forge builds one Yul file per project and can't `new` it:
`script/VerifierCode.sol` deploys it from its build artifact.

## License

MIT. See [LICENSE](LICENSE). The vendored Everleaf library in
`test/vendor/everleaf` is MIT too, under its own copyright.
