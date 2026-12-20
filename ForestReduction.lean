import Std

/-!
# Deletion and the four-terminal criterion for weighted unrooted forests

Lean 4.36, standard library only. Edges are indexed by their position in a list.
There can be loops and parallel edges. Every edge carries a natural number
weight, so assigning the weight 1 throughout gives uniform counting.

The statement `negative_iff_fourTerminal` is a reduction, not an assertion
of the conjecture. The remaining inequality concerns only the forest law
on the graph with both marked edges deleted.
-/

namespace ForestReduction

variable {V : Type} [DecidableEq V]

structure Edge (V : Type) where
  a : V
  b : V
  w : Nat := 1

/-- Connectivity is the least equivalence relation containing every edge. -/
def Linked (g : List (Edge V)) (x y : V) : Prop :=
  ∀ r : V → V → Prop, Equivalence r → (∀ e ∈ g, r e.a e.b) → r x y

/-- The next edge is admissible exactly when it joins distinct components. -/
def Acyclic : List (Edge V) → Prop
  | [] => True
  | e :: g => Acyclic g ∧ ¬ Linked g e.a e.b

def select : List (Edge V) → List Bool → List (Edge V)
  | e :: g, true :: t  => e :: select g t
  | _ :: g, false :: t => select g t
  | _, _ => []

def weight : List (Edge V) → Nat
  | [] => 1
  | e :: g => e.w * weight g

structure State (V : Type) where
  c : V → V
  bits : List Bool
  w : Nat

def merge (c : V → V) (e : Edge V) (x : V) : V :=
  if c x = c e.b then c e.a else c x

def skip (s : State V) : State V := ⟨s.c, false :: s.bits, s.w⟩
def take (e : Edge V) (s : State V) : State V :=
  ⟨merge s.c e, true :: s.bits, e.w * s.w⟩

def branch (e : Edge V) (s : State V) : List (State V) :=
  if s.c e.a = s.c e.b then [skip s] else [skip s, take e s]

/-- Process edges from right to left, recording all legal inclusion vectors. -/
def forests : List (Edge V) → List (State V)
  | [] => [⟨id, [], 1⟩]
  | e :: g => (forests g).flatMap (branch e)

section Semantics

omit [DecidableEq V] in
private theorem linked_nil (x y : V) : Linked [] x y ↔ x = y := by
  constructor
  · intro h
    exact h Eq ⟨Eq.refl, Eq.symm, Eq.trans⟩ (by simp)
  · rintro rfl r hr _
    exact hr.refl x

private theorem merge_correct {g : List (Edge V)} {c : V → V}
    (h : ∀ x y, Linked g x y ↔ c x = c y) (e : Edge V) (x y : V) :
    Linked (e :: g) x y ↔ merge c e x = merge c e y := by
  constructor
  · intro hp
    apply hp (fun a b => merge c e a = merge c e b)
    · exact ⟨fun _ => rfl, fun h' => h'.symm, fun h' h'' => h'.trans h''⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · simp [merge]
      · have hfg : Linked g f.a f.b := fun _ _ hg => hg f hf
        simp only [merge, (h _ _).mp hfg]
  · intro hm r hr hg
    have same : ∀ {a b}, c a = c b → r a b :=
      fun {a b} hab => (h a b).mpr hab r hr (fun f hf => hg f (List.mem_cons_of_mem e hf))
    have edge := hg e (by simp)
    unfold merge at hm
    split at hm <;> split at hm
    · rename_i hx hy
      exact same (hx.trans hy.symm)
    · rename_i hx _
      exact hr.trans (same hx) (hr.trans (hr.symm edge) (same hm))
    · rename_i _ hy
      exact hr.trans (same hm) (hr.trans edge (hr.symm (same hy)))
    · exact same hm

/-- Every output is a forest. Its stored label and weight are exact. -/
theorem sound (g : List (Edge V)) (s : State V) (hs : s ∈ forests g) :
    s.bits.length = g.length ∧ Acyclic (select g s.bits) ∧
    s.w = weight (select g s.bits) ∧
    ∀ x y, Linked (select g s.bits) x y ↔ s.c x = s.c y := by
  induction g generalizing s with
  | nil =>
    simp only [forests, List.mem_singleton] at hs
    subst s
    exact ⟨rfl, trivial, rfl, linked_nil⟩
  | cons e g ih =>
    obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨hl, ha, hw, hc⟩ := ih t ht
    have hstep : s = skip t ∨ (s = take e t ∧ t.c e.a ≠ t.c e.b) := by
      unfold branch at hs
      split at hs <;> simp at hs <;> grind
    rcases hstep with rfl | ⟨rfl, hne⟩
    · exact ⟨congrArg Nat.succ hl, ha, hw, hc⟩
    · exact ⟨congrArg Nat.succ hl, ⟨ha, fun h => hne ((hc _ _).mp h)⟩,
             congrArg (e.w * ·) hw, merge_correct hc e⟩

/-- Each acyclic subset of the edge positions occurs. -/
theorem complete (g : List (Edge V)) (t : List Bool) (hl : t.length = g.length)
    (ha : Acyclic (select g t)) : ∃ s ∈ forests g, s.bits = t := by
  induction g generalizing t with
  | nil =>
    cases t <;> simp_all [forests]
  | cons e g ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      cases b with
      | false =>
        obtain ⟨s, hs, he⟩ := ih t hl ha
        exact ⟨skip s, List.mem_flatMap.mpr ⟨s, hs, by unfold branch; split <;> simp⟩,
               congrArg (false :: ·) he⟩
      | true =>
        obtain ⟨s, hs, he⟩ := ih t hl ha.1
        have hc := (sound g s hs).2.2.2
        rw [he] at hc
        have hn : s.c e.a ≠ s.c e.b := fun h => ha.2 ((hc _ _).mpr h)
        exact ⟨take e s, List.mem_flatMap.mpr ⟨s, hs, by simp [branch, hn]⟩,
               congrArg (true :: ·) he⟩

private theorem nodup_step (e : Edge V) (L : List (State V))
    (h : (L.map State.bits).Nodup) :
    ((L.flatMap (branch e)).map State.bits).Nodup := by
  induction L with
  | nil => simp
  | cons s L ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨by unfold branch; split <;> simp [skip, take], ih h.2, ?_⟩
    intro x hx y hy hxy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨s', hs', hu⟩ := List.mem_flatMap.mp hu
    have aux : ∀ (p q : State V), p ∈ branch e q → p.bits.tail = q.bits := by
      intro p q hp
      unfold branch at hp
      split at hp <;> simp at hp <;> grind [skip, take, List.tail_cons]
    have he := congrArg List.tail hxy
    rw [aux t s ht, aux u s' hu] at he
    exact h.1 (List.mem_map.mpr ⟨s', hs', he.symm⟩)

/-- No acyclic subset of the edge positions is counted twice. -/
theorem nodup (g : List (Edge V)) : ((forests g).map State.bits).Nodup := by
  induction g with
  | nil => simp [forests]
  | cons e g ih => exact nodup_step e (forests g) ih

end Semantics

section Counts

def mass (L : List (State V)) (p : State V → Bool) : Nat :=
  (L.map (fun s => if p s then s.w else 0)).sum

def total (L : List (State V)) : Nat := mass L (fun _ => true)

/-- Partition function, including the empty forest of weight 1. -/
def Z (g : List (Edge V)) : Nat := total (forests g)

def kept (i : Nat) (s : State V) : Bool := s.bits[i]? == some true

def Negative (e f : Edge V) (H : List (Edge V)) : Prop :=
  let L := forests (e :: f :: H)
  mass L (fun s => kept 0 s && kept 1 s) * total L ≤
  mass L (kept 0) * mass L (kept 1)

def apart (e : Edge V) (s : State V) : Bool := s.c e.a != s.c e.b

/-- Exactly the two crossed matchings of the four terminals, in distinct blocks. -/
def crossed (e f : Edge V) (s : State V) : Bool :=
  apart e s && apart f s &&
    ((s.c e.a == s.c f.a && s.c e.b == s.c f.b) ||
     (s.c e.a == s.c f.b && s.c e.b == s.c f.a))

def joint (e f : Edge V) (s : State V) : Bool :=
  apart e s && apart f s && !crossed e f s

def fourTerminal (e f : Edge V) (H : List (Edge V)) : Prop :=
  let L := forests H
  mass L (joint e f) * total L ≤ mass L (apart e) * mass L (apart f)

private theorem merge_apart (e f : Edge V) (s : State V) (hf : s.c f.a ≠ s.c f.b) :
    (merge s.c f e.a ≠ merge s.c f e.b) ↔ joint e f s = true := by
  simp only [merge, joint, crossed, apart, Bool.and_eq_true,
             Bool.not_eq_true', bne_iff_ne]
  split <;> split <;> grind

omit [DecidableEq V] in
private theorem mass_append (L K : List (State V)) (p : State V → Bool) :
    mass (L ++ K) p = mass L p + mass K p := by
  simp [mass]

def extensions (e f : Edge V) (L : List (State V)) : List (State V) :=
  (L.flatMap (branch f)).flatMap (branch e)

/-- Local partition of the four possibilities for the two marked edges. -/
private theorem local_counts (e f : Edge V) (s : State V) :
    let L := extensions e f [s]
    let b := e.w * mass [s] (apart e)
    let c := f.w * mass [s] (apart f)
    let d := e.w * f.w * mass [s] (joint e f)
    total L = total [s] + b + c + d ∧
    mass L (kept 0) = b + d ∧ mass L (kept 1) = c + d ∧
    mass L (fun t => kept 0 t && kept 1 t) = d := by
  by_cases hf : s.c f.a = s.c f.b
  · by_cases he : s.c e.a = s.c e.b <;>
      simp [extensions, total, mass, branch, kept, skip, take, joint, apart, hf, he]
  · have hmerge := merge_apart e f s hf
    by_cases he : s.c e.a = s.c e.b
    · have hn : joint e f s = false := by simp [joint, apart, he]
      have hm : merge s.c f e.a = merge s.c f e.b := by simp [merge, he]
      simp [extensions, total, mass, branch, kept, skip, take, apart, hf, he, hm, hn]
    · by_cases hm : merge s.c f e.a = merge s.c f e.b
      · have hn : joint e f s = false := by grind
        simp [extensions, total, mass, branch, kept, skip, take, apart, hf, he, hm, hn, Nat.add_assoc]
      · have hn := hmerge.mp hm
        simp [extensions, total, mass, branch, kept, skip, take, apart, hf, he, hm, hn]
        <;> grind

/-- Summing the local partition yields the full weighted enumeration. -/
theorem deletion_counts (e f : Edge V) (K : List (State V)) :
    let L := extensions e f K
    let b := e.w * mass K (apart e)
    let c := f.w * mass K (apart f)
    let d := e.w * f.w * mass K (joint e f)
    total L = total K + b + c + d ∧
    mass L (kept 0) = b + d ∧ mass L (kept 1) = c + d ∧
    mass L (fun t => kept 0 t && kept 1 t) = d := by
  induction K with
  | nil => simp [total, extensions, mass]
  | cons s K ih =>
    have hs := local_counts e f s
    have he : extensions e f (s :: K) = extensions e f [s] ++ extensions e f K := by
      simp [extensions]
    have hk : ∀ p, mass (s :: K) p = mass [s] p + mass K p := fun p =>
      mass_append [s] K p
    simp only [total, he, mass_append, hk] at *
    grind

private theorem cancellation (a b c d x y : Nat) (hx : 0 < x) (hy : 0 < y) :
    x*y*d * (a + x*b + y*c + x*y*d) ≤ (x*b + x*y*d) * (y*c + x*y*d) ↔
    d * a ≤ b * c := by
  let t := x*y*d * (x*b + y*c + x*y*d)
  have hl : x*y*d * (a + x*b + y*c + x*y*d) = x*y*(d*a) + t := by
    unfold t
    grind
  have hr : (x*b + x*y*d) * (y*c + x*y*d) = x*y*(b*c) + t := by
    unfold t
    grind
  rw [hl, hr, Nat.add_le_add_iff_right]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.mul_pos hx hy), Nat.mul_le_mul_left _⟩

/-- Main reduction. No adjacency, symmetry, or planarity is needed. -/
theorem negative_iff_fourTerminal (e f : Edge V) (H : List (Edge V))
    (he : 0 < e.w) (hf : 0 < f.w) : Negative e f H ↔ fourTerminal e f H := by
  obtain ⟨ha, hb, hc, hd⟩ := deletion_counts e f (forests H)
  unfold Negative
  change (mass (extensions e f (forests H)) _ * total (extensions e f (forests H)) ≤
          mass (extensions e f (forests H)) _ * mass (extensions e f (forests H)) _) ↔ _
  rw [ha, hb, hc, hd]
  exact cancellation _ _ _ _ _ _ he hf

/-- The empty forest contributes 1. -/
theorem Z_pos (g : List (Edge V)) : 0 < Z g := by
  induction g with
  | nil => exact Nat.zero_lt_succ 0
  | cons e g ih =>
    suffices aux : ∀ K : List (State V), total K ≤ total (K.flatMap (branch e)) by
      exact Nat.lt_of_lt_of_le ih (aux (forests g))
    intro K
    induction K with
    | nil => exact Nat.le_refl _
    | cons s K ih =>
      rw [List.flatMap_cons]
      unfold total at *
      rw [mass_append]
      have h : s.w ≤ mass (branch e s) (fun _ => true) := by
        unfold branch
        split <;> simp [mass, skip]
      exact Nat.add_le_add h ih

def linked (e : Edge V) (s : State V) : Bool := !apart e s
def bothLinked (e f : Edge V) (s : State V) : Bool := linked e s && linked f s

def crossingBound (e f : Edge V) (H : List (Edge V)) : Prop :=
  let K := forests H
  mass K (bothLinked e f) * total K ≤
  mass K (linked e) * mass K (linked f) + mass K (crossed e f) * total K

private theorem split_mass (K : List (State V)) (e : Edge V) :
    mass K (apart e) + mass K (linked e) = total K := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    simp only [total, mass, List.map_cons, List.sum_cons, ite_true] at *
    cases h : apart e s <;> simp [linked, h] <;> simp [linked] at ih <;> omega

private theorem partition_identity (K : List (State V)) (e f : Edge V) :
    mass K (joint e f) + mass K (crossed e f) + mass K (linked e) + mass K (linked f) =
    total K + mass K (bothLinked e f) := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    have hs : mass [s] (joint e f) + mass [s] (crossed e f) +
      mass [s] (linked e) + mass [s] (linked f) = total [s] + mass [s] (bothLinked e f) := by
      cases he : apart e s <;> cases hf : apart f s <;> cases hx : crossed e f s
      all_goals simp [mass, total, joint, bothLinked, linked, he, hf, hx]
      all_goals simp [crossed, he, hf] at hx
    have hk : ∀ p, mass (s :: K) p = mass [s] p + mass K p := fun p =>
      mass_append [s] K p
    simp only [total, hk] at *
    omega

/-- Exact identity. The covariance of the connectivity indicators is bounded
by the probability of a crossed pairing precisely when the two marked edges
are negatively correlated. -/
theorem covariance_identity (K : List (State V)) (e f : Edge V) :
    mass K (joint e f) * total K +
      (mass K (linked e) * mass K (linked f) + mass K (crossed e f) * total K) =
    mass K (apart e) * mass K (apart f) + mass K (bothLinked e f) * total K := by
  have h₁ := split_mass K e
  have h₂ := split_mass K f
  have h₃ := partition_identity K e f
  grind

theorem negative_iff_crossingBound (e f : Edge V) (H : List (Edge V))
    (he : 0 < e.w) (hf : 0 < f.w) : Negative e f H ↔ crossingBound e f H := by
  rw [negative_iff_fourTerminal e f H he hf]
  have hid := covariance_identity (forests H) e f
  unfold fourTerminal crossingBound
  dsimp only
  omega

end Counts

section Obstructions

/-!
Fix three edge indicators e, f, g. List their eight masses in the order
000, 100, 010, 110, 001, 101, 011, 111. For forest counting these masses
are obtained by summing over all other edges. The following arithmetic
statement applies to any such table. A failure for the pair e,f plus
four valid conditional inequalities forces both other pairs to have
strictly negative correlation.
-/

private theorem cross_product {a b c d f h : Nat}
    (hb : 0 < b) (had : a*d ≤ b*c) (hbh : b*h ≤ d*f) : a*h ≤ c*f := by
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    b * (a*h) = a * (b*h) := by grind
    _ ≤ a * (d*f) := Nat.mul_le_mul_left _ hbh
    _ = a*d*f := by grind
    _ ≤ b*c*f := Nat.mul_le_mul_right _ had
    _ = b*(c*f) := by grind

private theorem directed_product {a b c d e f : Nat}
    (hb : 0 < b) (had : a*d ≤ b*c) (hde : c*f < d*e) : a*f < b*e := by
  apply Nat.lt_of_mul_lt_mul_left (a := d)
  calc
    d * (a*f) = a*d*f := by grind
    _ ≤ b*c*f := Nat.mul_le_mul_right _ had
    _ = b*(c*f) := by grind
    _ < b*(d*e) := Nat.mul_lt_mul_of_pos_left hde hb
    _ = d*(b*e) := by grind

theorem cube_obstruction (a b c d e f g h : Nat)
    (hb : 0 < b) (hc : 0 < c)
    (h₀ : a*d ≤ b*c) (h₁ : e*h ≤ f*g)
    (he : b*h ≤ d*f) (hf : c*h ≤ d*g)
    (bad : (b+f)*(c+g) < (a+e)*(d+h)) :
    c*f < d*e ∧ b*g < d*e ∧ a*f < b*e ∧ a*g < c*e ∧
    (a+c)*(f+h) < (b+d)*(e+g) ∧
    (a+b)*(g+h) < (c+d)*(e+f) := by
  have hc₁ := cross_product hb h₀ he
  have h₀' : a*d ≤ c*b := by rw [Nat.mul_comm c b]; exact h₀
  have hc₂ := cross_product hc h₀' hf
  have gap : c*f + b*g < d*e + a*h := by
    simp only [Nat.add_mul, Nat.mul_add] at bad
    rw [Nat.mul_comm e d, Nat.mul_comm f c] at bad
    omega
  have hcf : c*f < d*e := by omega
  have hbg : b*g < d*e := by omega
  have haf := directed_product hb h₀ hcf
  have hag := directed_product hc h₀' hbg
  refine ⟨hcf, hbg, haf, hag, ?_, ?_⟩ <;>
    simp only [Nat.add_mul, Nat.mul_add] <;> omega

/-- The eight cells are obtained from the actual first three inclusion bits. -/
def cell (K : List (State V)) (i j k : Bool) : Nat :=
  mass K (fun s => (kept 0 s == i) && (kept 1 s == j) && (kept 2 s == k))

structure Cube where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat

def table (K : List (State V)) : Cube :=
  ⟨cell K false false false, cell K true false false,
   cell K false true false, cell K true true false,
   cell K false false true, cell K true false true,
   cell K false true true, cell K true true true⟩

def Cube.conditions (T : Cube) : Prop :=
  T.a * T.d ≤ T.b * T.c ∧ T.e * T.h ≤ T.f * T.g ∧
  T.b * T.h ≤ T.d * T.f ∧ T.c * T.h ≤ T.d * T.g

omit [DecidableEq V] in
private theorem grouped (K : List (State V)) :
    let T := table K
    total K = T.a + T.b + T.c + T.d + T.e + T.f + T.g + T.h ∧
    mass K (kept 0) = T.b + T.d + T.f + T.h ∧
    mass K (kept 1) = T.c + T.d + T.g + T.h ∧
    mass K (kept 2) = T.e + T.f + T.g + T.h ∧
    mass K (fun s => kept 0 s && kept 1 s) = T.d + T.h ∧
    mass K (fun s => kept 0 s && kept 2 s) = T.f + T.h ∧
    mass K (fun s => kept 1 s && kept 2 s) = T.g + T.h := by
  induction K with
  | nil => simp [table, cell, mass, total]
  | cons s K ih =>
    have hk : ∀ p, mass (s :: K) p = mass [s] p + mass K p := fun p =>
      mass_append [s] K p
    simp only [table, total, cell, hk] at *
    have hs : ∀ p, mass [s] p = if p s then s.w else 0 := fun p => by simp [mass]
    cases h₀ : kept 0 s <;> cases h₁ : kept 1 s <;> cases h₂ : kept 2 s <;>
      simp [hs, h₀, h₁, h₂] at ih ⊢ <;> omega

omit [DecidableEq V] in
private theorem mass_pos {K : List (State V)} {s : State V} (p : State V → Bool)
    (hs : s ∈ K) (hw : 0 < s.w) (hp : p s = true) : 0 < mass K p := by
  induction K with
  | nil => simp at hs
  | cons t K ih =>
    rw [show mass (t :: K) p = mass [t] p + mass K p from mass_append [t] K p]
    rcases List.mem_cons.mp hs with rfl | hs
    · simp [mass, hp]
      omega
    · exact Nat.add_pos_right _ (ih hs)

omit [DecidableEq V] in
private theorem empty_select (H : List (Edge V)) :
    select H (List.replicate H.length false) = [] := by
  induction H with
  | nil => rfl
  | cons e H ih => simp [List.replicate_succ, select, ih]

private theorem cells_pos (x y z : Edge V) (H : List (Edge V))
    (hx : 0 < x.w) (hy : 0 < y.w) (nx : x.a ≠ x.b) (ny : y.a ≠ y.b) :
    let T := table (forests (x :: y :: z :: H))
    0 < T.b ∧ 0 < T.c := by
  let g := x :: y :: z :: H
  let t := List.replicate H.length false
  have h₁ : select g (true :: false :: false :: t) = [x] := by
    simp [g, t, select, empty_select]
  have h₂ : select g (false :: true :: false :: t) = [y] := by
    simp [g, t, select, empty_select]
  constructor
  · obtain ⟨s, hs, ht⟩ := complete g (true :: false :: false :: t)
      (by simp [t, g]) (by rw [h₁]; simp [Acyclic, linked_nil, nx])
    have hw := (sound g s hs).2.2.1
    rw [ht, h₁] at hw
    apply mass_pos _ hs
    · simpa [hw, weight] using hx
    · simp [kept, ht]
  · obtain ⟨s, hs, ht⟩ := complete g (false :: true :: false :: t)
      (by simp [t, g]) (by rw [h₂]; simp [Acyclic, linked_nil, ny])
    have hw := (sound g s hs).2.2.1
    rw [ht, h₂] at hw
    apply mass_pos _ hs
    · simpa [hw, weight] using hy
    · simp [kept, ht]

/-- Under the four conditional inequalities, a bad pair forces both correlations
with any third edge to be strictly negative. -/
theorem third_edge_obstruction (x y z : Edge V) (H : List (Edge V))
    (hx : 0 < x.w) (hy : 0 < y.w) (nx : x.a ≠ x.b) (ny : y.a ≠ y.b)
    (conditional : (table (forests (x :: y :: z :: H))).conditions)
    (bad : ¬ Negative x y (z :: H)) :
    let K := forests (x :: y :: z :: H)
    mass K (fun s => kept 0 s && kept 2 s) * total K < mass K (kept 0) * mass K (kept 2) ∧
    mass K (fun s => kept 1 s && kept 2 s) * total K < mass K (kept 1) * mass K (kept 2) := by
  let K := forests (x :: y :: z :: H)
  let T := table K
  obtain ⟨hb, hc⟩ := cells_pos x y z H hx hy nx ny
  obtain ⟨h₀, h₁, he, hf⟩ := conditional
  obtain ⟨hK, hx', hy', hz', hxy, hxz, hyz⟩ := grouped K
  unfold Negative at bad
  dsimp only at bad ⊢
  rw [hK, hx', hy', hxy] at bad
  rw [hK, hx', hy', hz', hxz, hyz]
  have bad' : (T.b + T.f) * (T.c + T.g) < (T.a + T.e) * (T.d + T.h) := by
    unfold T
    grind
  obtain ⟨_, _, _, _, hxz', hyz'⟩ := cube_obstruction _ _ _ _ _ _ _ _ hb hc h₀ h₁ he hf bad'
  grind

/-- Six strict conditional inequalities alone do not imply the conjecture.
This is an abstract table, not a graph. Its marginal products are 256 and 258. -/
theorem local_tests_insufficient :
    ∃ T : Cube,
      0 < T.h ∧ T.h < T.d ∧ T.h < T.f ∧ T.h < T.g ∧
      T.a * T.d < T.b * T.c ∧ T.e * T.h < T.f * T.g ∧
      T.a * T.g < T.c * T.e ∧ T.b * T.h < T.d * T.f ∧
      T.a * T.f < T.b * T.e ∧ T.c * T.h < T.d * T.g ∧
      (T.b+T.f)*(T.c+T.g) < (T.a+T.e)*(T.d+T.h) := by
  exact ⟨⟨28, 12, 12, 5, 15, 4, 4, 1⟩, by decide⟩

end Obstructions

section Checks

/-- Exact computation for the opposite edges 01 and 23 of the complete
graph on four vertices. The Rayleigh difference is 9² − 15 ⋅ 5 = 6. -/
theorem K4_opposite :
    let x : Edge Nat := ⟨0,1,1⟩
    let y : Edge Nat := ⟨2,3,1⟩
    let H : List (Edge Nat) := [⟨0,2,1⟩, ⟨0,3,1⟩, ⟨1,2,1⟩, ⟨1,3,1⟩]
    let K := forests H
    Z H = 15 ∧ mass K (apart x) = 9 ∧ mass K (apart y) = 9 ∧
    mass K (joint x y) = 5 ∧ Negative x y H := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  apply (negative_iff_fourTerminal _ _ _ (by decide) (by decide)).mpr
  unfold fourTerminal
  dsimp only
  decide

end Checks

end ForestReduction

namespace ForestReduction

/-- Pull an approximate inequality for the four masses back to the graph.
This is an implication. Its mass hypothesis for 81/80 is proved in the note
using an external polynomial certificate, not by this Lean theorem. -/
theorem approximate_of_mass_bound {V : Type} [DecidableEq V]
    (e f : Edge V) (H : List (Edge V)) (N M : Nat) (hmn : M ≤ N)
    (bound : M * mass (forests H) (joint e f) * total (forests H) ≤
      N * mass (forests H) (apart e) * mass (forests H) (apart f)) :
    let K := forests (e :: f :: H)
    M * mass K (fun s => kept 0 s && kept 1 s) * total K ≤
      N * mass K (kept 0) * mass K (kept 1) := by
  change M * mass (extensions e f (forests H)) _ * total (extensions e f (forests H)) ≤
    N * mass (extensions e f (forests H)) _ * mass (extensions e f (forests H)) _
  obtain ⟨ha, hb, hc, hd⟩ := deletion_counts e f (forests H)
  rw [ha, hb, hc, hd]
  let r := e.w * mass (forests H) (apart e)
  let s := f.w * mass (forests H) (apart f)
  let t := e.w * f.w * mass (forests H) (joint e f)
  have h₀ := Nat.mul_le_mul_left (e.w*f.w) bound
  have h₁ := Nat.mul_le_mul_right (t * (r + s + t)) hmn
  have h₂ := Nat.add_le_add h₀ h₁
  unfold t r s at h₂
  grind

end ForestReduction


/-!
An abstract law on the 15 partitions of four terminals.
It passes every two-probe test after conditioning the third probe
to be absent or present, but fails a marginal negative correlation test.
This is not a graph or a counterexample to the forest conjecture.
-/

namespace TerminalObstruction

abbrev Labels := Nat × Nat × Nat × Nat
def blocks : List Labels :=
  [(0,0,0,0),(0,0,0,1),(0,0,1,0),(0,0,1,1),(0,0,1,2),
   (0,1,0,0),(0,1,0,1),(0,1,0,2),(0,1,1,0),(0,1,1,1),
   (0,1,1,2),(0,1,2,0),(0,1,2,1),(0,1,2,2),(0,1,2,3)]

def wt (p : Labels) : Nat := if p = (0,0,1,1) then 5 else 1
def replace (a b x : Nat) : Nat := if x = b then a else x

/-- The probes are processed in the order 12, 34, 13. -/
def legal (p : Labels) (x y z : Bool) : Bool :=
  let (a,b,c,d) := p
  let c' := if x then replace a b c else c
  let d' := if x then replace a b d else d
  let a' := if y then replace c' d' a else a
  (!x || a != b) && (!y || c' != d') && (!z || a' != c')

def mass (x y z : Bool) : Nat :=
  (blocks.map (fun p => if legal p x y z then wt p else 0)).sum

theorem counts :
    [mass false false false, mass true false false, mass false true false,
     mass true true false, mass false false true, mass true false true,
     mass false true true, mass true true true] = [19,10,10,5,14,4,4,1] := by decide

theorem witness :
    let a := mass false false false
    let b := mass true false false
    let c := mass false true false
    let d := mass true true false
    let e := mass false false true
    let f := mass true false true
    let g := mass false true true
    let h := mass true true true
    a*d < b*c ∧ e*h < f*g ∧ a*f < b*e ∧ c*h < d*g ∧ a*g < c*e ∧ b*h < d*f ∧
    (b+f)*(c+g) < (a+e)*(d+h) := by decide

end TerminalObstruction

/-! An algebraic obstruction to the entire four-parameter test.
This does not describe a graph. The 15 determinants giving the coefficients
are expanded in ForestCertificate.py. All numbers below are exact. -/
namespace SymmetricProbe

private def sq (v : Rat) := v * v

private theorem sq_nonneg (v : Rat) : 0 ≤ sq v := by
  unfold sq
  rcases (show 0 ≤ v ∨ v ≤ 0 from Rat.le_total) with h | h
  · exact Rat.mul_nonneg h h
  · have hh : 0 ≤ -v := by grind
    have h' := Rat.mul_nonneg hh hh
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h'

/-- The entries here are the coefficients of 128 times the forest polynomial
of the second abstract table in the note. The fifth coordinate d is t*s-c². -/
def diff (t s c d : Rat) : Rat :=
  (392 + 784*t + 1008*s + 416*c + 1664*d) *
  (392 + 1008*t + 784*s + 416*c + 1664*d) -
  (809 + 2452*t + 2452*s + 1432*c + 5344*d) *
  (176 + 320*t + 320*s + 128*c + 512*d)

private def certificate (t s c d : Rat) : Rat :=
  5599557 * sq (705 + 376*t + 376*s - 920*c + 32*d) +
  118615968 * sq (71*t + 56*s - 160*c + 232*d) +
  14009760 * sq (127*s - 160*c + 232*d) +
  568000 * sq (1863*c + 988*d) +
  386233456640 * sq d

set_option maxHeartbeats 800000 in
theorem square_identity (t s c : Rat) :
    3947687685 * diff t s c (t*s-c*c) =
    16 * certificate t s c (t*s-c*c) := by
  unfold diff certificate sq
  grind

private theorem cert_nonneg (t s c d : Rat) : 0 ≤ certificate t s c d := by
  unfold certificate
  repeat' apply Rat.add_nonneg
  all_goals apply Rat.mul_nonneg
  all_goals first | decide | exact sq_nonneg _

private theorem cancel_pos (x : Rat) (hx : 0 ≤ 3947687685 * x) : 0 ≤ x := by
  grind

/-- No rational choice in this symmetric family rules out this table. -/
theorem all_symmetric_tests (t s c : Rat) : 0 ≤ diff t s c (t*s-c*c) := by
  have h := Rat.mul_nonneg (show (0:Rat) ≤ 16 from by decide) (cert_nonneg t s c (t*s-c*c))
  rw [← square_identity] at h
  exact cancel_pos _ h

/-- Here the four unnormalized masses are n=809, u=192, A=B=392. -/
theorem violates_target : 809*192 > 392*392 ∧
    809*192*2401 = 392*392*2427 := by decide

end SymmetricProbe
