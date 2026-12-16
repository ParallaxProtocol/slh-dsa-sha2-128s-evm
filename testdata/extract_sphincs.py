"""Extracts the SPHINCS+ team's SHA2-128s known-answer tests into one gzipped
file, in the cases format extract_acvp.py writes.

  fips205   the reference implementation's FIPS 205 branch
            (sphincs/sphincsplus bas/fips205, ef36d20), whose KATs sign
            pure SLH-DSA with an empty context: M' = 0x00 || 0x00 || M.
            The file's SHA-256 is the one the branch publishes in
            SHA256SUMS. All 100 must verify.
  r3.1      SPHINCS+ 3.1, the last submission (sphincsplus master, 7ec789a),
            sha2-128s-simple, signing M itself.
  r3        SPHINCS+ round 3 (the NIST submission package of 1 Oct 2020,
            KAT/sphincs-sha256-128s-simple), signing M itself.
            Neither verifies under FIPS 205, which reads the FORS indices'
            bits in the other order (base_2b, Algorithm 4): each must be
            refused as slh_verify_internal over M, though each is valid
            SPHINCS+. The first 25 of each are kept.

Each .rsp file must have the SHA-256 pinned below. script/fetch-vectors.sh
fetches the round 3 package and builds the two branches' KAT generators.

Usage: python3 -I extract_sphincs.py <dir> <out.json.gz>, <dir> holding
sphincs-<fips205|r3.1|r3>.rsp.
"""
import gzip
import hashlib
import json
import sys

SOURCES = [
    ("fips205", "0fd0f1d5ee6246373a11f89ecf3ff06ae68127f10528f3e8dff7647a08de02bb", 100),
    ("r3.1", "65942fac8e225fde77dd277d297e68c94c2e25a2a4089f88be4b56fa92b18a84", 25),
    ("r3", "09de6bf324951c107035ea3eb53a2ff52ad7ab0822b5c76a87a639d01317c07d", 25),
]
NAMES = {
    "fips205": "SPHINCS+ reference, FIPS 205 branch (ef36d20)",
    "r3.1": "SPHINCS+ 3.1 reference (7ec789a)",
    "r3": "SPHINCS+ round 3 submission KAT",
}


def kats(text):
    out, cur = [], {}
    for line in text.splitlines():
        if " = " in line:
            k, v = line.split(" = ", 1)
            cur[k] = v
            if k == "sm":
                out.append(cur)
                cur = {}
    return out


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: extract_sphincs.py <dir> <out.json.gz>")
    src, out = sys.argv[1], sys.argv[2]
    cases, files = [], []
    for name, want, keep in SOURCES:
        with open(f"{src}/sphincs-{name}.rsp", "rb") as f:
            raw = f.read()
        got = hashlib.sha256(raw).hexdigest()
        if got != want:
            sys.exit(f"extract_sphincs: sphincs-{name}.rsp has SHA-256 {got}, not {want}")
        files.append({"name": NAMES[name], "sha256": want})
        all_kats = kats(raw.decode())
        if len(all_kats) != 100:
            sys.exit(f"extract_sphincs: {name}: {len(all_kats)} KATs, not 100")
        for t in all_kats[:keep]:
            msg, sm, pk = bytes.fromhex(t["msg"]), bytes.fromhex(t["sm"]), bytes.fromhex(t["pk"])
            sig = sm[: len(sm) - len(msg)]
            if len(sig) != 7856 or sm[len(sig) :] != msg or len(msg) != int(t["mlen"]) or len(pk) != 32:
                sys.exit(f"extract_sphincs: {name} count {t['count']}: not a signature followed by its message")
            c = {"id": f"{NAMES[name]} count {t['count']}", "pk": pk.hex(), "signature": sig.hex()}
            if name == "fips205":
                c |= {"kind": "pure", "mPrime": (b"\0\0" + msg).hex(), "context": "", "message": msg.hex(), "valid": True}
            else:
                c |= {"kind": "internal", "mPrime": msg.hex(), "valid": False,
                      "reason": "valid SPHINCS+, whose FORS indices FIPS 205 reads in the other bit order"}
            cases.append(c)
    data = {"source": "SPHINCS+ known-answer tests", "parameterSet": "SLH-DSA-SHA2-128s", "files": files, "cases": cases}
    with open(out, "wb") as raw_out, gzip.GzipFile(fileobj=raw_out, mode="wb", mtime=0) as f:
        f.write(json.dumps(data, separators=(",", ":")).encode())
    print("cases", len(cases), "valid", sum(c["valid"] for c in cases))


if __name__ == "__main__":
    main()
