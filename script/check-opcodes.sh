#!/usr/bin/env bash
# Disassembles the verifier's creation and runtime code, and fails on any
# post-Berlin opcode or any opcode that reads or changes state or reads the
# block or the transaction: see check_opcodes.py. (A creation code embeds its
# runtime code; the constructor only copies it out.)
set -euo pipefail
cd "$(dirname "$0")/.."
forge build >/dev/null
python3 -I script/check_opcodes.py --self-test
a=out/SlhDsaSha2_128sVerifier.yul/SlhDsaSha2_128sVerifier.json
args=("stateless:SlhDsaSha2_128sVerifier.runtime=$(jq -r .deployedBytecode.object "$a")"
  "stateless:SlhDsaSha2_128sVerifier.creation=$(jq -r .bytecode.object "$a")")
python3 -I script/check_opcodes.py "${args[@]}"
