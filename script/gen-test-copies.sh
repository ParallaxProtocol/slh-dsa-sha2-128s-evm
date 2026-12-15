#!/usr/bin/env bash
# Generates test/utils/VerifierCopies.json: copies of the verifier
# (src/SlhDsaSha2_128sVerifier.yul), each changed in one place for a test.
#
#   worstCase  every WOTS+ message digit forced to 0, so the checksum is 480
#              and every chain runs its full length but the checksum's: 510
#              hashes per layer, the most any signature can need. The
#              verifier's gas depends on nothing else a signature controls,
#              so VERIFY_GAS_BOUND is measured on it (test/VerifierGas.t.sol).
#              The forced digits are ORed into wotsDigits' result ANDed with calldataload past the
#              calldata's end: 0 when it runs, but not a constant the
#              optimizer can fold, so the copy still computes the digits and
#              every entry from them as a real signature does. (Forced to a
#              plain constant, the optimizer folds that work away and the
#              copy costs 454 gas less than a real worst case.)
#   rootDelta  the top layer's computed root XORed with the last 32 bytes of
#              the calldata before it is compared with PK.root, so a test can
#              check that a difference in any of the root's 128 bits is
#              refused (Verifier.t.sol, test_RootComparedInFull). No real
#              signature can show that: PK.root is also hashed into H_msg.
#
# CI regenerates the file and fails if it changed. Forge builds one Yul file
# per project, so this compiles the copies with the pinned solc itself, after
# checking that solc and these flags reproduce Forge's build of the verifier
# byte for byte.
set -euo pipefail
cd "$(dirname "$0")/.."
src=src/SlhDsaSha2_128sVerifier.yul
out=test/utils/VerifierCopies.json
source script/solc.sh
check_reproduces

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# copy <name> <source> <line to find, exactly once> <its replacement>
copy() {
  [ "$(grep -cF -- "$3" "$2")" = 1 ] || { echo "$2: expected one '$3'" >&2; exit 1; }
  python3 -I -c 'import sys; s = open(sys.argv[1]).read(); open(sys.argv[2], "w").write(s.replace(sys.argv[3], sys.argv[4]))' \
    "$2" "$tmp/$1.yul" "$3" "$4"
  echo "0x$(bin "$tmp/$1.yul")"
}
forceWorst=('let dd := wotsDigits(shr(128, mload(0x56)))'
  'let dd := or(and(wotsDigits(shr(128, mload(0x56))), calldataload(calldatasize())), 480)')
worst=$(copy worstCase "$src" "${forceWorst[@]}")
root=$(copy rootDelta "$src" 'ok := eq(shr(128, mload(0x56)), ' \
  'ok := eq(xor(shr(128, mload(0x56)), calldataload(sub(calldatasize(), 32))), ')
jq -n --arg by "script/gen-test-copies.sh from $src: do not edit" \
  --arg worst "$worst" --arg root "$root" \
  '{generatedBy: $by, worstCase: $worst, rootDelta: $root}' > "$out"
echo "wrote $out"
