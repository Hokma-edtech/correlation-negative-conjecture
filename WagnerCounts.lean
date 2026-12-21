import Std

/-! Exact coefficient counts for the cycle Gram obstruction on the
eight-vertex Möbius ladder. Bit positions in ascending order are
a,b,u,v,w,x,p,q,r,s. The ordered marks are 01 and 23.
All finite reductions in this file use the Lean kernel. -/
namespace WagnerCounts
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000
def edges : List (Nat × Nat) :=
  [(0,2),(1,3),(0,7),(1,6),(2,5),(3,4),(4,6),(4,7),(5,6),(5,7)]

/-- Each vertex has an eight-bit lane storing its component as a bit set.
A zero state records a cycle. -/
def start : Nat := 0x8040201008040201
def component (x i : Nat) := (x >>> (8*i)) &&& 255
def lanes (x : Nat) :=
  (x &&& 1) + ((x &&& 2) <<< 7) + ((x &&& 4) <<< 14) +
  ((x &&& 8) <<< 21) + ((x &&& 16) <<< 28) + ((x &&& 32) <<< 35) +
  ((x &&& 64) <<< 42) + ((x &&& 128) <<< 49)
def merge (x a b : Nat) :=
  let u := component x a
  let v := component x b
  if u == v then 0 else x + lanes u * v + lanes v * u

def walk : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, x => x
  | (a,b)::es, m, x =>
    if x == 0 then 0 else
      walk es (m >>> 1) (if m % 2 == 0 then x else merge x a b)

/-- Low four bits encode forest, accepts e, accepts f and accepts both. -/
def table (bits : Nat) :=
  let x := walk edges bits start
  let y := merge x 0 1
  (if x == 0 then 0 else 1) + (if y == 0 then 0 else 2) +
    (if merge x 2 3 == 0 then 0 else 4) +
    (if merge y 2 3 == 0 then 0 else 8)

/-- The cycle is recovered by testing which single-edge deletions
destroy separate but not joint acceptance. -/
def cycle (m : Nat) :=
  if table m != 7 then 0 else
    [1,2,4,8,16,32,64,128,256,512].foldl (fun r i =>
      if (m &&& i) != 0 && table (m-i) != 7 then r+i else r) 0

-- The cycle supports in index order are ab, avxp, uvwxqr, buwpqr,
-- buws, uvwxps, avxqrs. Index 0 indicates no such cycle.
def names : List Nat := [0,3,105,444,470,534,636,937]

/-- Packed four-bit lookup tables, checked against all graph masks below. -/
def countTable : Nat := 0x10013010313330015007f153f7fff0105135f070f7fff15557fff7fff7fff00010013010313330015007f153f7fff0105135f070f7fff15557fff7fff7fff0105135f070f7fff15557fff7fff7fff0105135f070f7fff15557fff7fff7fff00010013010313330015007f153f7fff0105135f070f7fff15557fff7fff7fff0103133301031333153f7fff153f7fff070f7fff070f7fff7fff7fff7fff7fff0007007f070f7fff007f007f7fff7fff070f7fff070f7fff7fff7fff7fff7fff070f7fff070f7fff7fff7fff7fff7fff070f7fff070f7fff7fff7fff7fff7fff00010013010313330015007f153f7fff0105135f070f7fff15557fff7fff7fff0117135f153f7fff153f7fff153f7fff135f135f7fff7fff7fff7fff7fff7fff0013001313331333007f007f7fff7fff135f135f7fff7fff7fff7fff7fff7fff135f135f7fff7fff7fff7fff7fff7fff135f135f7fff7fff7fff7fff7fff7fff0015007f153f7fff0015007f153f7fff15557fff7fff7fff15557fff7fff7fff153f7fff153f7fff153f7fff153f7fff7fff7fff7fff7fff7fff7fff7fff7fff007f007f7fff7fff007f007f7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff
def coreTable : Nat := 0x70000010000000000005001000000010001000100000000000000000000000002000001000000000000500100000001000100010000000000005001000000010001000100000000000050010000000100010001000000000000000000000000020000010000000000005001000000010001000100000000000000000000000100000001000050010000500100010001000100010000006002005001000002000201000100005001000050010001000100010001000050010000500100010001000100010000500100005001000100010001000100000000000000000000000002000001000000000000400100000001000100010000003000000001000000010000000100000000000100010001000100010001000000000000000000000200020100010000000000010001000100010001000100000000000100010001000100010001000000000001000100010001000100010000000002000001000000000200000100000001000100010000000100010001000000010000000100000001000000010001000100010001000100010001000100000200020100010000020002010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000
def lookup (t i : Nat) := (t >>> (4*i)) % 16
def fields (m : Nat) := lookup countTable m
def idx (m : Nat) := lookup coreTable m
def getCycle (m : Nat) := names[idx m]?.getD 0

def chunk (first : Nat) :=
  (List.range 128).all (fun i =>
    let m := first+i
    fields m == table m && idx m < names.length && getCycle m == cycle m)

theorem catalogue : chunk 0 ∧ chunk 128 ∧ chunk 256 ∧ chunk 384 ∧
    chunk 512 ∧ chunk 640 ∧ chunk 768 ∧ chunk 896 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- All subsets of the given ten-bit mask, including the empty set. -/
def subs (m : Nat) : List Nat :=
  [1,2,4,8,16,32,64,128,256,512].foldl (fun xs i =>
    if m &&& i == 0 then xs else xs ++ xs.map (· + i)) [0]

abbrev Term := Nat × Nat × Nat
def bits (p d : Nat) : Nat × Nat :=
  (subs p).foldl (fun z j =>
    let u := fields (p-j+d)
    let v := fields (j+d)
    (z.1 + (u / 2 % 2) * (v / 4 % 2), z.2 + (u % 2) * (v / 8))) (0,0)

/-- Fix the right forest j ∪ d. The common set s can only occur in
the single-exponent part of its cycle. The left forest then uses
the other single edges, s, and the doubled edges d. -/
def terms (p d : Nat) : List Term :=
  (subs p).flatMap (fun j =>
    let c := getCycle (j+d)
    if c == 0 then [] else
      (subs (c &&& p)).filterMap (fun s =>
        let a := getCycle (p-j+s+d)
        if a == 0 || a &&& s != s then none else
          some (names.idxOf a, names.idxOf c, s)))

def check (p d l r diag : Nat) (cross : List (Term × Nat)) : Bool :=
  let ts := terms p d
  let named := cross.all (fun z =>
    let (i,j,s) := z.1
    i < j && ts.count (i,j,s) == z.2 && ts.count (j,i,s) == z.2)
  let n := (cross.map Prod.snd).sum
  (p &&& d == 0) && bits p d == (l,r) &&
    (ts.filter (fun t => t.1 == t.2.1)).length == diag &&
    (cross.map Prod.fst).eraseDups.length == cross.length &&
    ts.length == diag+2*n && named

-- The masks in each row are the single and double exponents.
-- The coefficient list records (i,j,s) for i < j and its multiplicity
-- in either order, so each listed inner product is counted twice.

theorem abr : check 259 212 4 2 0 [((1,4,2),1)] := by decide +kernel

theorem abs : check 515 424 4 2 0 [((1,7,1),1)] := by decide +kernel

theorem abwxps : check 627 12 36 20 4
    [((1,6,0),1),((2,5,0),1),((1,2,1),2),((1,5,2),2)] := by decide +kernel

theorem bvxpqr : check 490 20 32 34 0 [((3,4,384),1)] := by decide +kernel

theorem auwqrs : check 917 40 32 34 0 [((3,7,384),1)] := by decide +kernel

theorem allEdges : check 1023 0 372 298 28 [
    ((1,3,0),1),((1,6,0),1),((2,5,0),4),((1,2,1),10),((1,7,1),1),
    ((1,4,2),1),((1,5,2),10),((2,4,64),1),((4,7,384),1),((5,7,512),1)] := by
  decide +kernel

end WagnerCounts
