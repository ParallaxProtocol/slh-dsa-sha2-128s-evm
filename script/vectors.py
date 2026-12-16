# Serves the standard test vectors to the Foundry tests (vm.ffi), from
# testdata/acvp-sha2-128s.json.gz (NIST's ACVP, made by
# testdata/extract_acvp.py) or testdata/sphincs-sha2-128s.json.gz (the
# SPHINCS+ team's KATs, made by testdata/extract_sphincs.py). Every case is
# slh_verify_internal (FIPS 205 Algorithm 20) over the M' the extractor
# computed, valid or not.
#
#   python3 -I vectors.py <file> count        → 0x<abi.encode(uint256 n)>
#   python3 -I vectors.py <file> <from> <to>  → 0x<abi.encode(Vector[])>,
#       cases from to to - 1, Vector being (string id, uint8 kind
#       (0 internal, 1 pure, 2 preHash), bytes32 pk, bytes mPrime,
#       bytes signature, bool valid)
#
# The output is always 0x-prefixed hex, which vm.ffi decodes to bytes.
import gzip
import json
import sys

KINDS = {"internal": 0, "pure": 1, "preHash": 2}


def word(n):
    return n.to_bytes(32, "big")


def dynamic(b):
    return word(len(b)) + b + b"\0" * (-len(b) % 32)


def tuple_(fields):
    """abi encoding of a tuple; a field is (True, encoding) if dynamic."""
    head, tail = b"", b""
    for is_dynamic, enc in fields:
        if is_dynamic:
            head += word(32 * len(fields) + len(tail))
            tail += enc
        else:
            head += enc
    return head + tail


def vector(c):
    pk = bytes.fromhex(c["pk"])
    if len(pk) != 32:
        sys.exit(f"vectors: {c['id']}: pk is {len(pk)} bytes, not 32")
    return tuple_([
        (True, dynamic(c["id"].encode())),
        (False, word(KINDS[c["kind"]])),
        (False, pk),
        (True, dynamic(bytes.fromhex(c["mPrime"]))),
        (True, dynamic(bytes.fromhex(c["signature"]))),
        (False, word(1 if c["valid"] else 0)),
    ])


def main():
    with gzip.open(sys.argv[1], "rt") as f:
        cases = json.load(f)["cases"]
    if sys.argv[2:] == ["count"]:
        out = word(len(cases))
    elif len(sys.argv) == 4:
        items = [vector(c) for c in cases[int(sys.argv[2]) : int(sys.argv[3])]]
        # abi.encode(Vector[]): the array's offset, its length, then each
        # element's offset from the first one's slot
        heads, tails = b"", b""
        for it in items:
            heads += word(32 * len(items) + len(tails))
            tails += it
        out = word(32) + word(len(items)) + heads + tails
    else:
        sys.exit("usage: vectors.py <file> count|<from> <to>")
    sys.stdout.write("0x" + out.hex())


if __name__ == "__main__":
    main()
