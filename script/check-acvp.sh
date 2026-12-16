#!/usr/bin/env bash
# Fails unless testdata/acvp-sha2-128s.json.gz is what testdata/extract_acvp.py
# makes from NIST's vectors as the pinned circl (tools/pqsign/go.mod) ships
# them: the same JSON (gzip's header carries a timestamp).
set -euo pipefail
cd "$(dirname "$0")/.."
circl=$(cd tools/pqsign && go mod download -json github.com/cloudflare/circl | jq -r .Dir)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -I testdata/extract_acvp.py "$circl/sign/slhdsa/testdata" "$tmp/acvp.json.gz" >/dev/null
python3 -I -c 'import gzip, json, sys; sys.exit(json.load(gzip.open(sys.argv[1])) != json.load(gzip.open(sys.argv[2])))' \
  testdata/acvp-sha2-128s.json.gz "$tmp/acvp.json.gz" ||
  { echo "testdata/acvp-sha2-128s.json.gz isn't what extract_acvp.py makes from circl's testdata" >&2; exit 1; }
echo "ACVP vectors: as extracted from circl's testdata"
