import VerifierProofs.Fips205
import VerifierProofs.Bytecode

/-!
# FIPS 205's verification, SLH-DSA-SHA2-128s

slh_verify_internal (Algorithm 20) and what it calls, written from the
standard, not from the verifier: H_msg and the tweakable hashes F, H and T
for the SHA2 sets at security category 1 (§11.2.1), chain (Algorithm 5),
wots_pkFromSig (Algorithm 8), xmss_pkFromSig (Algorithm 11), ht_verify
(Algorithm 12) and fors_pkFromSig (Algorithm 17), with n = 16, h = 63,
d = 7, h' = 9, a = 12, k = 14, lg_w = 4, len = 35, m = 30.

`Hs` is SHA-256, any function from bytes to bytes: the verifier is shown to
agree with this for every hash function. An ADRS is the word
`Fips205.adrs` builds; a byte string is a list of bytes, and where the
standard reads one as numbers (base_2b, toInt) it is held in a word as
Fips205.lean does.
-/
namespace Spec
open Mem Fips205

variable (Hs : List Byte → List Byte)

/-- X[a : a + n]. -/
def slice (X : List Byte) (a n : Nat) : List Byte := (X.drop a).take n

/-- F, H and T_l (§11.2.1, category 1): the first n = 16 bytes of
SHA-256(PK.seed ‖ toByte(0, 64 − n) ‖ ADRSc ‖ M). -/
def th (seed : List Byte) (A : BitVec 256) (M : List Byte) : List Byte :=
  (Hs (seed ++ List.replicate 48 (0 : Byte) ++ (bytes (adrsc A)).drop 10 ++ M)).take 16

/-- H_msg(R, PK.seed, PK.root, M) (§11.2.1, category 1): MGF1-SHA-256(R ‖
PK.seed ‖ SHA-256(R ‖ PK.seed ‖ PK.root ‖ M), m = 30), whose first block,
SHA-256 of the seed and toByte(0, 4), is enough. -/
def hmsg (R seed root M : List Byte) : List Byte :=
  (Hs (R ++ seed ++ Hs (R ++ seed ++ root ++ M) ++ List.replicate 4 (0 : Byte))).take 30

/-- Algorithm 5, chain(X, i, s, PK.seed, ADRS), `adrsAt j` the ADRS with
hash address j. -/
def chain (seed : List Byte) (adrsAt : Nat → BitVec 256) : List Byte → Nat → Nat → List Byte
  | X, _, 0 => X
  | X, i, s + 1 => chain seed adrsAt (th Hs seed (adrsAt i) X) (i + 1) s

/-- Algorithm 8, wots_pkFromSig(sig, M, PK.seed, ADRS), ADRS's layer,
tree and key pair given: the 35 digits of M (a 16-byte string, held in a
word's low 128 bits as Fips205.digits reads it), each chain from its
signature element, then T_len over the chain ends with WOTS_PK's
address. -/
def wotsPk (sig M seed : List Byte) (layer tree kp : BitVec 256) : List Byte :=
  let msg := digits (Bytecode.ofBytes (List.replicate 16 (0 : Byte) ++ M))
  let tmp := (List.range 35).flatMap fun i =>
    let d := (msg.getD i 0).toNat
    chain Hs seed (fun j => adrs layer tree WOTS_HASH kp (BitVec.ofNat 256 i) (BitVec.ofNat 256 j))
      (slice sig (16 * i) 16) d (15 - d)
  th Hs seed (adrs layer tree WOTS_PK kp 0 0) tmp

/-- A tree's climb from height k, n more levels (Algorithm 11, lines 8-19,
and Algorithm 17, lines 8-17): at height k + 1, if ⌊idx / 2^k⌋ mod 2 = 0
the tree index halves and the node is H(node ‖ AUTH[k]), else the index
becomes (index − 1) / 2 and the node H(AUTH[k] ‖ node). `mk h i` is the
ADRS with tree height h and tree index i. -/
def climb (seed : List Byte) (mk : Nat → BitVec 256 → BitVec 256) (idx : BitVec 256) (auth : Nat → List Byte) :
    Nat → Nat → List Byte → BitVec 256 → List Byte
  | 0, _, node, _ => node
  | n + 1, k, node, ti =>
    if (idx >>> k) % 2 = 0 then
      climb seed mk idx auth n (k + 1) (th Hs seed (mk (k + 1) (ti / 2)) (node ++ auth k)) (ti / 2)
    else
      climb seed mk idx auth n (k + 1) (th Hs seed (mk (k + 1) ((ti - 1) / 2)) (auth k ++ node)) ((ti - 1) / 2)

/-- Algorithm 11, xmss_pkFromSig(idx, SIG_XMSS, M, PK.seed, ADRS), ADRS's
layer and tree given: the WOTS+ public key from the 35 signature elements,
then the climb over the 9 authentication nodes, with TREE addresses. -/
def xmssPk (idx : BitVec 256) (sigX M seed : List Byte) (layer tree : BitVec 256) : List Byte :=
  let node := wotsPk Hs (slice sigX 0 560) M seed layer tree idx
  climb Hs seed (fun h ti => adrs layer tree TREE 0 (BitVec.ofNat 256 h) ti) idx
    (fun k => slice sigX (560 + 16 * k) 16) 9 0 node idx

/-- Algorithm 12's loop, from layer j, n more layers: idx_leaf ← idx_tree
mod 2^h', idx_tree ← idx_tree ≫ h', the node from layer j's XMSS
signature. -/
def htGo (sigHT seed : List Byte) : Nat → Nat → List Byte → BitVec 256 → List Byte
  | 0, _, node, _ => node
  | n + 1, j, node, t =>
    htGo sigHT seed n (j + 1)
      (xmssPk Hs (t % 512) (slice sigHT (704 * j) 704) node seed (BitVec.ofNat 256 j) (t >>> 9)) (t >>> 9)

/-- Algorithm 12, ht_verify(M, SIG_HT, PK.seed, idx_tree, idx_leaf,
PK.root). -/
def htVerify (M sigHT seed root : List Byte) (idxTree idxLeaf : BitVec 256) : Bool :=
  let node := xmssPk Hs idxLeaf (slice sigHT 0 704) M seed 0 idxTree
  htGo Hs sigHT seed 6 1 node idxTree == root

/-- Algorithm 17, fors_pkFromSig(SIG_FORS, md, PK.seed, ADRS), ADRS's tree
and key pair given (layer 0). `md` gives the digest's bytes, of which
base_2b(md, a, k) reads the first ⌈k a / 8⌉ = 21. -/
def forsPk (sigF : List Byte) (md : Nat → BitVec 256) (seed : List Byte) (idxTree idxLeaf : BitVec 256) :
    List Byte :=
  let indices := base2b md 12 14
  let root := fun i =>
    let ind := indices.getD i 0
    let ti := BitVec.ofNat 256 i * 4096 + ind
    let node := th Hs seed (adrs 0 idxTree FORS_TREE idxLeaf 0 ti) (slice sigF (208 * i) 16)
    climb Hs seed (fun h t => adrs 0 idxTree FORS_TREE idxLeaf (BitVec.ofNat 256 h) t) ind
      (fun j => slice sigF (208 * i + 16 + 16 * j) 16) 12 0 node ti
  th Hs seed (adrs 0 idxTree FORS_ROOTS idxLeaf 0 0) ((List.range 14).flatMap root)

/-- **Algorithm 20, slh_verify_internal(M, SIG, PK)**, PK the 32-byte word
PK.seed ‖ PK.root. The digest's 30 bytes are held in a word (two zero
bytes after them, which nothing reads) for toInt and base_2b. -/
def slhVerifyInternal (M SIG : List Byte) (pk : BitVec 256) : Bool :=
  if SIG.length ≠ 7856 then false else
  let seed := (bytes pk).take 16
  let root := (bytes pk).drop 16
  let R := slice SIG 0 16
  let sigF := slice SIG 16 2912
  let sigHT := slice SIG 2928 4928
  let digest := hmsg Hs R seed root M
  let dg := Bytecode.ofBytes (digest ++ [0, 0])
  let idxTree := toInt dg 21 28 % 0x40000000000000
  let idxLeaf := toInt dg 28 30 % 0x200
  let pkF := forsPk Hs sigF (byte dg) seed idxTree idxLeaf
  htVerify Hs pkF sigHT seed root idxTree idxLeaf

/-- **Algorithm 24, slh_verify(M, SIG, ctx, PK)**, pure SLH-DSA: false for
a context over 255 bytes, else slh_verify_internal over M′ = toByte(0, 1)
‖ toByte(|ctx|, 1) ‖ ctx ‖ M. -/
def slhVerify (M SIG ctx : List Byte) (pk : BitVec 256) : Bool :=
  if ctx.length > 255 then false
  else slhVerifyInternal Hs ([0, BitVec.ofNat 8 ctx.length] ++ ctx ++ M) SIG pk

end Spec
