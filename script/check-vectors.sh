#!/usr/bin/env bash
# Fails unless testdata/acvp-sha2-128s.json.gz and
# testdata/sphincs-sha2-128s.json.gz hold what testdata/extract_acvp.py and
# testdata/extract_sphincs.py make from their pinned sources, fetched by
# script/fetch-vectors.sh (cached in $VECTORS_CACHE). The JSON is compared,
# not the gzip, whose bytes depend on the zlib.
#
# With --update, writes the files instead.
set -euo pipefail
cd "$(dirname "$0")/.."
cache=${VECTORS_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/slh-dsa-sha2-128s-vectors}
./script/fetch-vectors.sh "$cache"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for src in acvp sphincs; do
  python3 -I "testdata/extract_$src.py" "$cache" "$tmp/$src.json.gz" >/dev/null
  if [ "${1:-}" = --update ]; then
    cp "$tmp/$src.json.gz" "testdata/$src-sha2-128s.json.gz"
  else
    python3 -I -c 'import gzip, json, sys; sys.exit(json.load(gzip.open(sys.argv[1])) != json.load(gzip.open(sys.argv[2])))' \
      "testdata/$src-sha2-128s.json.gz" "$tmp/$src.json.gz" ||
      { echo "testdata/$src-sha2-128s.json.gz isn't what testdata/extract_$src.py makes from its sources" >&2; exit 1; }
  fi
done
echo "test vectors: as extracted from their pinned sources"
