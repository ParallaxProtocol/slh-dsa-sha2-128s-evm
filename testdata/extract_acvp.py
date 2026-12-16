"""Extracts every SLH-DSA-SHA2-128s verification case from NIST's ACVP
sample vectors into one gzipped file, its M' computed for each.

ACVP-Server publishes new sample vectors in some releases; the SHA2-128s
cases of these sets share no signature:

  v1.1.0.37            the first set with SHA2-128s, before the signature
                       interfaces: every case is slh_verify_internal's
  v1.1.0.38            internal, external pure and external pre-hash
  v1.1.0.40            the same groups, new vectors
  v1.1.0.44            the same groups, new vectors
  v1.1.0.44 -tr1       the same groups, new vectors

From each, the internalProjection.json of SLH-DSA-sigVer-FIPS205 (valid and
invalid cases, each with its reason) and of SLH-DSA-sigGen-FIPS205 (the
signatures produced, all valid). Each file must have the git blob hash
pinned below, so a file can only be the one ACVP-Server published.

M' is what slh_verify_internal (FIPS 205 Algorithm 20) is run over:
  internal   the message itself
  pure       0x00 || |ctx| || ctx || M                    (Algorithm 24)
  preHash    0x01 || |ctx| || ctx || OID || PH(M)         (Algorithm 25)
with PH and its DER OID as FIPS 205 §10.2.2 lists them.

Usage: python3 -I extract_acvp.py <dir> <out.json.gz>, <dir> holding each
file as <tag>-<directory>.json (script/fetch-vectors.sh fetches them).
"""
import gzip
import hashlib
import json
import sys

PS = "SLH-DSA-SHA2-128s"
URL = "https://github.com/usnistgov/ACVP-Server/raw/{tag}/gen-val/json-files/{name}/internalProjection.json"
FILES = [
    ("v1.1.0.37", "SLH-DSA-sigVer-FIPS205", "67ce4f7fef84815d22fee9d179207b10e2b930a8"),
    ("v1.1.0.37", "SLH-DSA-sigGen-FIPS205", "6d2be516af333eb4781dd9751d9a6bfd50d3d190"),
    ("v1.1.0.38", "SLH-DSA-sigVer-FIPS205", "53dcf4060b91d8cea36dd28325f4880720350bc6"),
    ("v1.1.0.38", "SLH-DSA-sigGen-FIPS205", "72d06a773412cc8bdd5f2985183996cae76bc7ed"),
    ("v1.1.0.40", "SLH-DSA-sigVer-FIPS205", "0805107118f6d2c171f15b005e0b2bb0ec1ddcc1"),
    ("v1.1.0.40", "SLH-DSA-sigGen-FIPS205", "5ff182bc29ae00b02a219cf68fff370d9963a12c"),
    ("v1.1.0.44", "SLH-DSA-sigVer-FIPS205", "cb2d817dd92a877f9c5ab4cb9c985d1bef2427f7"),
    ("v1.1.0.44", "SLH-DSA-sigGen-FIPS205", "c09afaf43cee614562b538bb4f6d92ccefb9b31e"),
    ("v1.1.0.44", "SLH-DSA-sigVer-FIPS205-tr1", "7eb76bd3260af30d0220a4b2ec24af3e76292ee7"),
    ("v1.1.0.44", "SLH-DSA-sigGen-FIPS205-tr1", "bdd469b7fa603f68b9fcda06dc57bfd95d650ae5"),
]

# FIPS 205 §10.2.2: each pre-hash function, its output, and its DER OID's
# last byte (the OIDs are 06 09 60 86 48 01 65 03 04 02 xx).
PREHASH = {
    "SHA2-224": (lambda m: hashlib.sha224(m).digest(), 0x04),
    "SHA2-256": (lambda m: hashlib.sha256(m).digest(), 0x01),
    "SHA2-384": (lambda m: hashlib.sha384(m).digest(), 0x02),
    "SHA2-512": (lambda m: hashlib.sha512(m).digest(), 0x03),
    "SHA2-512/224": (lambda m: hashlib.new("sha512_224", m).digest(), 0x05),
    "SHA2-512/256": (lambda m: hashlib.new("sha512_256", m).digest(), 0x06),
    "SHA3-224": (lambda m: hashlib.sha3_224(m).digest(), 0x07),
    "SHA3-256": (lambda m: hashlib.sha3_256(m).digest(), 0x08),
    "SHA3-384": (lambda m: hashlib.sha3_384(m).digest(), 0x09),
    "SHA3-512": (lambda m: hashlib.sha3_512(m).digest(), 0x0A),
    "SHAKE-128": (lambda m: hashlib.shake_128(m).digest(32), 0x0B),
    "SHAKE-256": (lambda m: hashlib.shake_256(m).digest(64), 0x0C),
}


def blob(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def m_prime(kind, ctx, msg, hash_alg):
    if kind == "internal":
        return msg
    if len(ctx) > 255:
        sys.exit(f"extract_acvp: a context of {len(ctx)} bytes")
    if kind == "pure":
        return bytes([0, len(ctx)]) + ctx + msg
    ph, oid = PREHASH[hash_alg]
    return bytes([1, len(ctx)]) + ctx + bytes.fromhex("06096086480165030402") + bytes([oid]) + ph(msg)


def cases(tag, name, data):
    out = []
    for g in data["testGroups"]:
        if g.get("parameterSet") != PS:
            continue
        # v1.1.0.37 predates the interfaces: its cases are internal ones.
        interface = g.get("signatureInterface", "internal")
        pre = g.get("preHash", "none")
        if (interface, pre) not in (("internal", "none"), ("external", "pure"), ("external", "preHash")):
            sys.exit(f"extract_acvp: {tag} {name} tgId {g['tgId']}: interface {interface!r}, preHash {pre!r}")
        kind = "internal" if interface == "internal" else pre
        for t in g["tests"]:
            sk = bytes.fromhex(t.get("sk", ""))
            pk = bytes.fromhex(t["pk"]) if "pk" in t else sk[32:]
            # sk = SK.seed || SK.prf || PK.seed || PK.root (FIPS 205 §9.1)
            if len(pk) != 32 or (sk and (len(sk) != 64 or sk[32:] != pk)):
                sys.exit(f"extract_acvp: {tag} {name} tcId {t['tcId']}: pk and sk don't match")
            ctx = bytes.fromhex(t.get("context", ""))
            msg = bytes.fromhex(t["message"])
            alg = t.get("hashAlg") if kind == "preHash" else None
            c = {
                "id": f"{tag} {name.removeprefix('SLH-DSA-').replace('-FIPS205', '')} tgId {g['tgId']} tcId {t['tcId']}",
                "kind": kind,
                "pk": pk.hex(),
                "mPrime": m_prime(kind, ctx, msg, alg).hex(),
                "signature": t["signature"].lower(),
                "valid": t["testPassed"] if "sigVer" in name else True,
            }
            if kind == "pure":
                c["context"], c["message"] = ctx.hex(), msg.hex()
            if alg:
                c["hashAlg"] = alg
            if "reason" in t:
                c["reason"] = t["reason"]
            out.append(c)
    return out


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: extract_acvp.py <dir> <out.json.gz>")
    src, out = sys.argv[1], sys.argv[2]
    files, all_cases = [], []
    for tag, name, want in FILES:
        with open(f"{src}/{tag}-{name}.json", "rb") as f:
            raw = f.read()
        if blob(raw) != want:
            sys.exit(f"extract_acvp: {tag} {name}: git blob {blob(raw)}, not {want}")
        files.append({"url": URL.format(tag=tag, name=name), "blob": want})
        all_cases += cases(tag, name, json.loads(raw))
    if len({c["signature"] for c in all_cases}) != len(all_cases):
        sys.exit("extract_acvp: a signature repeats")
    data = {"source": "usnistgov/ACVP-Server sample vectors", "parameterSet": PS, "files": files, "cases": all_cases}
    # mtime 0, so the file is the same bytes whenever it's made
    with open(out, "wb") as raw_out, gzip.GzipFile(fileobj=raw_out, mode="wb", mtime=0) as f:
        f.write(json.dumps(data, separators=(",", ":")).encode())
    by = {}
    for c in all_cases:
        k = (c["id"].split(" tgId")[0], c["kind"], c["valid"])
        by[k] = by.get(k, 0) + 1
    for k in sorted(by):
        print(*k, by[k])
    print("cases", len(all_cases), "valid", sum(c["valid"] for c in all_cases))


if __name__ == "__main__":
    main()
