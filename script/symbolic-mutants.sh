#!/usr/bin/env bash
# Checks the symbolic checks (test/symbolic) can fail: each copy of the
# verifier below, changed in one place, must fail at least one of them, and
# the unchanged verifier must pass them all. A copy is run by putting its
# code in the verifier's build artifact, which is restored after.
#
# Not here: dropping verify's key-offset bound (lt(or(kRel, sRel), 2^32) to
# lt(sRel, 2^32)), which changes no answer: a key offset of 2^32 or more
# reads, or wraps to, a length no check accepts.
#
# Usage: script/symbolic-mutants.sh   (make symbolic-mutants)
set -euo pipefail
cd "$(dirname "$0")/.."
src=src/SlhDsaSha2_128sVerifier.yul
art=out/SlhDsaSha2_128sVerifier.yul/SlhDsaSha2_128sVerifier.json
source script/solc.sh
check_reproduces

tmp=$(mktemp -d)
cp "$art" "$tmp/artifact.json"
trap 'cp "$tmp/artifact.json" "$art"; rm -rf "$tmp"' EXIT

checks=$(grep -c '^    function check_' test/symbolic/Symbolic.t.sol)
# run: the symbolic checks over the artifact as it stands; prints how many
# failed, and fails itself unless halmos ran all of them.
run() {
  local out
  out=$(FOUNDRY_PROFILE=halmos ${HALMOS_PYTHON:-python3} -I script/halmos_sha256.py --root . \
    --forge-build-out out-halmos --ffi --match-contract SymbolicTest 2>&1 || true)
  local line
  line=$(grep -o 'Symbolic test result: [0-9]* passed; [0-9]* failed' <<<"$out" || true)
  [ -n "$line" ] || { echo "$out" | tail -20 >&2; echo "halmos didn't run the checks" >&2; exit 1; }
  local passed failed
  read -r passed failed < <(sed 's/.*: \([0-9]*\) passed; \([0-9]*\) failed/\1 \2/' <<<"$line")
  [ $((passed + failed)) = "$checks" ] || { echo "halmos ran $((passed + failed)) checks, not $checks" >&2; exit 1; }
  echo "$failed"
}

set_code() {
  python3 -I -c 'import json, sys; a = json.load(open(sys.argv[1])); a["bytecode"]["object"] = "0x" + sys.argv[2]; json.dump(a, open(sys.argv[1], "w"))' \
    "$art" "$1"
}

control=$(run)
[ "$control" = 0 ] || { echo "the unchanged verifier fails $control symbolic checks" >&2; exit 1; }
echo "unchanged: passes all $checks"

survivors=0
# mutant <name> <text to find, exactly once> <its replacement>
mutant() {
  [ "$(grep -cF -- "$2" "$src")" = 1 ] || { echo "$src: expected one '$2'" >&2; exit 1; }
  python3 -I -c 'import sys; s = open(sys.argv[1]).read(); open(sys.argv[2], "w").write(s.replace(sys.argv[3], sys.argv[4]))' \
    "$src" "$tmp/m.yul" "$2" "$3"
  set_code "$(bin "$tmp/m.yul")"
  local failed
  failed=$(run)
  if [ "$failed" = 0 ]; then
    echo "$1: SURVIVED"
    survivors=$((survivors + 1))
  else
    echo "$1: fails $failed of $checks checks"
  fi
  cp "$tmp/artifact.json" "$art"
}

mutant "key length 288 taken" \
  'and(lt(cLen, 256), eq(calldataload(add(sRel, 4)), 7856))' \
  'and(lt(cLen, 257), eq(calldataload(add(sRel, 4)), 7856))'
mutant "signature end unchecked" 'iszero(gt(add(sOff, 7856), calldatasize()))' '1'
mutant "key end unchecked" 'iszero(gt(add(kOff, kLen), calldatasize()))' '1'
mutant "verifyInternal: 7,857-byte signature" \
  'go := and(eq(sLen, 7856), lt(msgLen, 0x10000))' 'go := and(eq(sLen, 7857), lt(msgLen, 0x10000))'
mutant "validKey: 288 bytes" 'mstore(0, lt(sub(kLen, 32), 256))' 'mstore(0, lt(sub(kLen, 32), 257))'
mutant "validKey: 31 bytes" 'mstore(0, lt(sub(kLen, 32), 256))' 'mstore(0, lt(sub(kLen, 31), 257))'
mutant "value taken" 'if callvalue() { revert(0, 0) }' ''
mutant "root compared but its last bit" \
  'ok := eq(shr(128, mload(0x56)), and(pk, 0xffffffffffffffffffffffffffffffff))' \
  'ok := eq(shr(129, mload(0x56)), shr(1, and(pk, 0xffffffffffffffffffffffffffffffff)))'
mutant "unknown selector answered" 'default { revert(0, 0) }' 'default { mstore(0, 0) return(0, 32) }'
mutant "gas bound off by one" 'mstore(0, 950000)' 'mstore(0, 950001)'

[ "$survivors" = 0 ] || { echo "$survivors mutants survived the symbolic checks" >&2; exit 1; }
echo "every mutant fails a symbolic check"
