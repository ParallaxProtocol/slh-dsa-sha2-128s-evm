.PHONY: all tools build test test-ci check-opcodes check-chains test-copies proofs diff clean

all: build test

# The Go test signer the Foundry tests call through vm.ffi.
tools: tools/bin/pqsign
tools/bin/pqsign: tools/pqsign/main.go tools/pqsign/go.mod
	cd tools/pqsign && go build -o ../bin/pqsign .

build:
	forge build

test: tools
	forge test

# CI: more fuzzing, the opcode gate, the chains' template, and the test
# copies current.
test-ci: tools test-copies check-opcodes check-chains
	FOUNDRY_PROFILE=ci forge test
	git diff --exit-code test/utils/VerifierCopies.json

check-opcodes: build
	./script/check-opcodes.sh

# The verifier's raw-bytecode WOTS+ chains are exactly the template in
# script/check_chains.py (--show prints it).
check-chains:
	python3 -I script/check_chains.py

test-copies:
	./script/gen-test-copies.sh

# The Lean proofs of the verifier's word arithmetic (proofs/, needs elan):
# the model they reason about generated from the Yul first, and a check that
# the lines they still restate by hand (the memory layout) are in the source.
proofs:
	python3 -I proofs/yul2lean.py
	cd proofs && lake build
	./proofs/check-sync.sh

# The differential and coverage harness (harness/, needs Rust): the deployed
# code against RustCrypto, OpenSSL, circl and Everleaf, mutated inputs, and
# the coverage it must reach. DIFF_ARGS for a longer or other run, e.g.
# DIFF_ARGS="--keys 2000 --seed 5".
diff: build tools
	cd harness && cargo test --release && cargo run --release -- --require-coverage $(DIFF_ARGS)

clean:
	forge clean
	rm -rf tools/bin
