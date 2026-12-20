import Gluing
/-!
# Checking the fifteen-state multiplication rule by merging blocks

Each four-terminal partition is encoded by a spanning tree in each
nontrivial block. Insert edges of the two codes in turn, rejecting an edge
whose ends are already identified. The following calculation covers all
225 ordered products, including the normalization and zero products.
-/
namespace ForestGluing.RankConvolution

abbrev Edge := Nat × Nat
abbrev Labels := Nat × Nat × Nat × Nat

def word : Nat → List Edge
  | 0 => []
  | 1 => [(0,1)]
  | 2 => [(2,3)]
  | 3 => [(0,2)]
  | 4 => [(0,3)]
  | 5 => [(1,2)]
  | 6 => [(1,3)]
  | 7 => [(0,2),(0,3)]
  | 8 => [(1,2),(1,3)]
  | 9 => [(0,1),(0,2)]
  | 10 => [(0,1),(0,3)]
  | 11 => [(0,1),(2,3)]
  | 12 => [(0,2),(1,3)]
  | 13 => [(0,3),(1,2)]
  | _ => [(0,1),(0,2),(0,3)]

def read (p : Labels) : Nat → Nat
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | _ => p.2.2.2

/-- Six bits encode the connected pairs in the order 01,23,02,03,12,13. -/
def code (p : Labels) : Nat :=
  let (a,b,c,d) := p
  (if a=b then 1 else 0) + (if c=d then 2 else 0) +
  (if a=c then 4 else 0) + (if a=d then 8 else 0) +
  (if b=c then 16 else 0) + (if b=d then 32 else 0)

/-- 64 denotes rejection. It is outside the range of six bits. -/
def run (p : Labels) : List Edge → Nat
  | [] => code p
  | e :: es =>
    let a := read p e.1
    let b := read p e.2
    let f := fun i => if i = a then b else i
    if a = b then 64 else run (f p.1,f p.2.1,f p.2.2.1,f p.2.2.2) es

def idx := List.range 15

def routes (target : Nat) : List (Nat × Nat) :=
  let c := run (0,1,2,3) (word target)
  idx.flatMap fun i => idx.filterMap fun j =>
    if run (0,1,2,3) (word i ++ word j) = c then some (i,j) else none

def weight (p : Table) : Nat → Rat
  | 0 => 1
  | 1 => p.m
  | 2 => p.n
  | 3 => p.x
  | 4 => p.y
  | 5 => p.z
  | 6 => p.w
  | 7 => p.f
  | 8 => p.g
  | 9 => p.j
  | 10 => p.k
  | 11 => p.d
  | 12 => p.e
  | 13 => p.l
  | _ => p.c

def entry (p q : Table) (target : Nat) : Rat :=
  (routes target).foldr (fun ij z => weight p ij.1*weight q ij.2 + z) 0

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem routes0 : routes 0 =
    [(0, 0)] := by decide +kernel
private theorem routes1 : routes 1 =
    [(0, 1), (1, 0)] := by decide +kernel
private theorem routes2 : routes 2 =
    [(0, 2), (2, 0)] := by decide +kernel
private theorem routes3 : routes 3 =
    [(0, 3), (3, 0)] := by decide +kernel
private theorem routes4 : routes 4 =
    [(0, 4), (4, 0)] := by decide +kernel
private theorem routes5 : routes 5 =
    [(0, 5), (5, 0)] := by decide +kernel
private theorem routes6 : routes 6 =
    [(0, 6), (6, 0)] := by decide +kernel
private theorem routes7 : routes 7 =
    [(0, 7), (2, 3), (2, 4), (3, 2), (3, 4), (4, 2), (4, 3), (7, 0)] := by decide +kernel
private theorem routes8 : routes 8 =
    [(0, 8), (2, 5), (2, 6), (5, 2), (5, 6), (6, 2), (6, 5), (8, 0)] := by decide +kernel
private theorem routes9 : routes 9 =
    [(0, 9), (1, 3), (1, 5), (3, 1), (3, 5), (5, 1), (5, 3), (9, 0)] := by decide +kernel
private theorem routes10 : routes 10 =
    [(0, 10), (1, 4), (1, 6), (4, 1), (4, 6), (6, 1), (6, 4), (10, 0)] := by decide +kernel
private theorem routes11 : routes 11 =
    [(0, 11), (1, 2), (2, 1), (11, 0)] := by decide +kernel
private theorem routes12 : routes 12 =
    [(0, 12), (3, 6), (6, 3), (12, 0)] := by decide +kernel
private theorem routes13 : routes 13 =
    [(0, 13), (4, 5), (5, 4), (13, 0)] := by decide +kernel
private theorem routes14 : routes 14 =
    [(0, 14), (1, 7), (1, 8), (1, 12), (1, 13), (2, 9), (2, 10), (2, 12), (2, 13), (3, 8), (3, 10), (3, 11), (3, 13), (4, 8), (4, 9), (4, 11), (4, 12), (5, 7), (5, 10), (5, 11), (5, 12), (6, 7), (6, 9), (6, 11), (6, 13), (7, 1), (7, 5), (7, 6), (8, 1), (8, 3), (8, 4), (9, 2), (9, 4), (9, 6), (10, 2), (10, 3), (10, 5), (11, 3), (11, 4), (11, 5), (11, 6), (12, 1), (12, 2), (12, 4), (12, 5), (13, 1), (13, 2), (13, 3), (13, 6), (14, 0)] := by decide +kernel

/-- The normalized product remains normalized. -/
theorem normalized (p q : Table) : entry p q 0 = 1 := by
  unfold entry
  rw [routes0]
  simp only [List.foldr_cons, List.foldr_nil, weight]
  grind only

def convolve (p q : Table) : Table :=
  let m := entry p q
  ⟨m 1,m 2,m 3,m 4,m 5,m 6,m 7,m 8,m 9,m 10,m 11,m 12,m 13,m 14⟩

theorem convolve_eq_join (p q : Table) : convolve p q = p.join q := by
  simp only [convolve, Table.join, Table.mk.injEq]
  repeat' apply And.intro
  · simp only [entry, routes1, List.foldr_cons, List.foldr_nil, weight]
    grind only
  · simp only [entry, routes2, List.foldr_cons, List.foldr_nil, weight]
    grind only
  · simp only [entry, routes3, List.foldr_cons, List.foldr_nil, weight]
    grind only
  · simp only [entry, routes4, List.foldr_cons, List.foldr_nil, weight]
    grind only
  · simp only [entry, routes5, List.foldr_cons, List.foldr_nil, weight]
    grind only
  · simp only [entry, routes6, List.foldr_cons, List.foldr_nil, weight]
    grind only
  · simp only [entry, routes7, List.foldr_cons, List.foldr_nil, weight]
    grind only
  · simp only [entry, routes8, List.foldr_cons, List.foldr_nil, weight]
    grind only
  · simp only [entry, routes9, List.foldr_cons, List.foldr_nil, weight]
    grind only
  · simp only [entry, routes10, List.foldr_cons, List.foldr_nil, weight]
    grind only
  · simp only [entry, routes11, List.foldr_cons, List.foldr_nil, weight]
    grind only
  · simp only [entry, routes12, List.foldr_cons, List.foldr_nil, weight]
    grind only
  · simp only [entry, routes13, List.foldr_cons, List.foldr_nil, weight]
    grind only
  · simp only [entry, routes14, List.foldr_cons, List.foldr_nil, weight, Table.cross]
    grind only

def products : List Piece → Table
  | [] => Table.empty
  | p :: ps => convolve p.coordinates.eval (products ps)

theorem products_eq (ps : List Piece) : products ps = glue ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [products, glue, convolve_eq_join, ih]

theorem products_negative (ps : List Piece) (h : ∀ p ∈ ps, p.atom.Admissible) :
    (products ps).all * (products ps).both ≤ (products ps).first * (products ps).second := by
  rw [products_eq]
  exact glued_rayleigh ps h

end ForestGluing.RankConvolution
