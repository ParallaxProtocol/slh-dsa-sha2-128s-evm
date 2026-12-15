import Std.Tactic.BVDecide

/-!
# The EVM's word operations where Lean's BitVec differs

What proofs/yul2lean.py translates Yul into, besides `+`, `-`, `*`, `&&&`,
`|||`, `^^^`, `~~~`, and shifts by a literal or a word (which, like the
EVM's, give 0 at 256 or more). Lean's `x % 0` is `x` and the EVM's
`mod(x, 0)` is 0; comparisons give a word, 0 or 1; `byte(i, x)` is 0 for
i ≥ 32.
-/
namespace Evm

def div (a b : BitVec 256) : BitVec 256 := if b = 0 then 0 else a / b
def mod (a b : BitVec 256) : BitVec 256 := if b = 0 then 0 else a % b
def lt (a b : BitVec 256) : BitVec 256 := if a < b then 1 else 0
def gt (a b : BitVec 256) : BitVec 256 := if b < a then 1 else 0
def eq (a b : BitVec 256) : BitVec 256 := if a = b then 1 else 0
def iszero (a : BitVec 256) : BitVec 256 := if a = 0 then 1 else 0
def byte (i x : BitVec 256) : BitVec 256 :=
  if i < 32 then (x >>> (8 * (31 - i))) &&& 0xff else 0

end Evm
