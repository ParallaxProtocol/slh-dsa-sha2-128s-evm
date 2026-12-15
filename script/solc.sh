# Sourced by the scripts that compile the verifier themselves (Forge builds
# one Yul file per project): sets $solc to the solc that foundry.toml pins
# (or $SOLC) and $flags to the flags that reproduce Forge's build, and
# defines bin <file.yul>, which prints the creation code without 0x.
version=$(sed -n 's/^solc_version = "\(.*\)"$/\1/p' foundry.toml)
solc=${SOLC:-}
# Forge installs the pinned solc the first time it builds (on a fresh CI
# runner, nothing has yet).
[ -n "$solc" ] || forge build >/dev/null
if [ -z "$solc" ]; then
  for d in "$HOME/.svm" "${XDG_DATA_HOME:-$HOME/.local/share}/svm"; do
    if [ -x "$d/$version/solc-$version" ]; then solc="$d/$version/solc-$version"; break; fi
  done
fi
[ -n "$solc" ] || { echo "solc $version not found where Forge installs it: set SOLC" >&2; exit 1; }
flags=(--strict-assembly --evm-version "$(sed -n 's/^evm_version = "\(.*\)"$/\1/p' foundry.toml)"
  --optimize --optimize-runs "$(sed -n 's/^optimizer_runs = \(.*\)$/\1/p' foundry.toml)" --bin)
bin() { "$solc" "${flags[@]}" "$1" | awk '/^Binary representation:$/ { getline; print }'; }

# Fails unless solc with these flags reproduces Forge's build of the source.
check_reproduces() {
  forge build >/dev/null
  local built
  built=$(jq -r .bytecode.object out/SlhDsaSha2_128sVerifier.yul/SlhDsaSha2_128sVerifier.json)
  if [ "0x$(bin src/SlhDsaSha2_128sVerifier.yul)" != "$built" ]; then
    echo "solc $version with ${flags[*]} doesn't reproduce Forge's build of src/SlhDsaSha2_128sVerifier.yul" >&2
    exit 1
  fi
}
