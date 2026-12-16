"""halmos, with SHA-256 computed on concrete inputs (make symbolic).

halmos 0.3.3 leaves every SHA-256 (the 0x02 precompile) uninterpreted, even
of a concrete input, so the verifier's WOTS+ digits, read from hashes, would
all be symbolic and every chain's computed jump would be too. Here a hash of
a concrete input is the real SHA-256, and only a hash of a symbolic input
stays uninterpreted. A check that passes then holds for every hash function
that agrees with SHA-256 on the concrete inputs the run hashes.

It also fixes the uninterpreted function's input sort, which halmos gives
the input's length in bytes as its width in bits, so any symbolic input
made z3 refuse the call.

Patches halmos's internals: it refuses any other version.
"""
import hashlib
import sys
from importlib.metadata import version

if version("halmos") != "0.3.3":
    sys.exit(f"script/halmos_sha256.py patches halmos 0.3.3, not {version('halmos')}")

import z3
import halmos.sevm as sevm
from halmos.__main__ import main

_function = sevm.Function


class _Sha256:
    def __init__(self, f):
        self.f = f

    def __call__(self, x):
        if z3.is_bv_value(x):
            data = x.as_long().to_bytes(x.size() // 8, "big")
            return z3.BitVecVal(int.from_bytes(hashlib.sha256(data).digest(), "big"), 256)
        return self.f(x)


def _wrapped(name, *sorts):
    if not name.startswith("f_sha256_"):
        return _function(name, *sorts)
    # halmos names the function by its input's length in bytes, and gives the
    # input that many bits: a sort no symbolic input has.
    nbytes = int(name.removeprefix("f_sha256_"))
    return _Sha256(_function(name, z3.BitVecSort(8 * nbytes), sorts[1]))


sevm.Function = _wrapped

if __name__ == "__main__":
    sys.exit(main())
