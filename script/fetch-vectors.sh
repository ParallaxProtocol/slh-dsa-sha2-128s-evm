#!/usr/bin/env bash
# Fetches the sources of testdata/acvp-sha2-128s.json.gz and
# testdata/sphincs-sha2-128s.json.gz into a cache directory, for
# testdata/extract_acvp.py and testdata/extract_sphincs.py, which check
# each file against its pinned hash:
#   - NIST's ACVP-Server sample vectors (internalProjection.json) at the
#     releases extract_acvp.py lists;
#   - the SPHINCS+ round 3 NIST submission package (its SHA-256 pinned
#     here), for the sha256-128s-simple KATs;
#   - sphincs/sphincsplus at two pinned commits, the last SPHINCS+ (3.1)
#     and the FIPS 205 branch, whose KAT generators it builds (cc, make)
#     and runs.
# A file already in the cache is kept.
#
# Usage: script/fetch-vectors.sh <cache dir>
set -euo pipefail
cd "$(dirname "$0")/.."
dir=${1:?usage: fetch-vectors.sh <cache dir>}
mkdir -p "$dir"
dir=$(cd "$dir" && pwd)

# ACVP: the (tag, directory) pairs extract_acvp.py lists.
python3 -I -c 'import sys; sys.path.insert(0, "testdata"); import extract_acvp as e; [print(t, n) for t, n, _ in e.FILES]' |
  while read -r tag name; do
    f="$dir/$tag-$name.json"
    [ -s "$f" ] || curl -sSfL -o "$f" \
      "https://raw.githubusercontent.com/usnistgov/ACVP-Server/$tag/gen-val/json-files/$name/internalProjection.json"
  done

# SPHINCS+ round 3: the submission package of 1 Oct 2020.
if [ ! -s "$dir/sphincs-r3.rsp" ]; then
  zip="$dir/sphincs-round3.zip"
  [ -s "$zip" ] || curl -sSfL -o "$zip" "https://sphincs.org/data/sphincs+-round3-submission-nist.zip"
  echo "2cdc72b93d793020296d8b3076a268bd84e9d43060d1c7965c598ed305eeef46  $zip" | sha256sum -c --quiet
  unzip -p "$zip" NIST-PQ-Submission-SPHINCS-20201001/KAT/sphincs-sha256-128s-simple/PQCsignKAT_64.rsp \
    >"$dir/sphincs-r3.rsp"
  rm "$zip"
fi

# kat <name> <commit>: builds the reference's KAT generator for
# sha2-128s-simple at that commit and runs it.
kat() {
  [ -s "$dir/sphincs-$1.rsp" ] && return
  local src="$dir/sphincsplus-$1"
  rm -rf "$src"
  git init -q "$src"
  git -C "$src" fetch -q --depth 1 https://github.com/sphincs/sphincsplus.git "$2"
  git -C "$src" checkout -q FETCH_HEAD
  make -s -C "$src/ref" PARAMS=sphincs-sha2-128s THASH=simple PQCgenKAT_sign >/dev/null 2>&1
  (cd "$src/ref" && ./PQCgenKAT_sign >/dev/null)
  mv "$src/ref/PQCsignKAT_64.rsp" "$dir/sphincs-$1.rsp"
  rm -rf "$src"
}
kat r3.1 7ec789ace6874d875f4bb84cb61b81155398167e
kat fips205 ef36d20ff3588324ad69f844507b8217f008f35a
