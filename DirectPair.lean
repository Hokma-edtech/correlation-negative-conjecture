import Mixture

/-!
# An exact test with two free edge activities

The four tables are obtained by skipping or forcing each of two edges.
The first free activity is represented by the integer pair p,q. The
second activity has integer pair r,s. The proof includes zero skip
weights (the limit of forced edges) and arbitrary initial identifications.
-/
namespace DirectPair
open ForestReduction ForestMixture

structure Table where
  a : Masses
  b : Masses
  c : Masses
  d : Masses

namespace Table

def value (T : Table) (p q r s : Nat) : Masses :=
  (T.a.mix T.b p q).mix (T.c.mix T.d p q) r s

def low (T : Table) (p q : Int) :=
  form T.a.delta (T.a.middle T.b) T.b.delta p q

def high (T : Table) (p q : Int) :=
  form T.c.delta (T.c.middle T.d) T.d.delta p q

def mid (T : Table) (p q : Int) :=
  form (T.a.middle T.c) (T.a.middle T.d + T.b.middle T.c)
    (T.b.middle T.d) p q

theorem mixed (T : Table) (p q : Nat) :
    (T.a.mix T.b p q).middle (T.c.mix T.d p q) = T.mid p q := by
  unfold mid form Masses.middle Masses.mix
  simp only [Int.natCast_mul, Int.natCast_add]
  grind only

theorem expand (T : Table) (p q r s : Nat) :
    (T.value p q r s).delta =
      form (T.low p q) (T.mid p q) (T.high p q) r s := by
  unfold value low high
  rw [Masses.expand, mixed, Masses.expand, Masses.expand]

/-- Only one conditional quartic remains after the tests on the two axes. -/
def Test (T : Table) : Prop :=
  (0 ≤ T.a.delta ∧ 0 ≤ T.b.delta ∧ T.a.Mixed T.b) ∧
  (0 ≤ T.c.delta ∧ 0 ≤ T.d.delta ∧ T.c.Mixed T.d) ∧
  ∀ p q : Nat, T.mid p q < 0 →
    T.mid p q * T.mid p q ≤ 4*T.low p q*T.high p q

theorem iff_test (T : Table) :
    (∀ p q r s : Nat, 0 ≤ (T.value p q r s).delta) ↔ T.Test := by
  unfold Test
  simp only [expand, form_iff]
  constructor
  · intro H
    refine ⟨(Masses.mix_iff _ _).mp ?_, (Masses.mix_iff _ _).mp ?_, ?_⟩
    · intro p q
      rw [Masses.expand]
      exact (H p q).1
    · intro p q
      rw [Masses.expand]
      exact (H p q).2.1
    · intro p q hn
      exact (H p q).2.2.resolve_left (by omega)
  · rintro ⟨ha, hc, h⟩ p q
    have u := (Masses.mix_iff _ _).mpr ha p q
    have v := (Masses.mix_iff _ _).mpr hc p q
    rw [Masses.expand] at u v
    refine ⟨u,v,?_⟩
    by_cases hb : 0 ≤ T.mid p q
    · exact Or.inl hb
    · exact Or.inr (h p q (by omega))
end Table

variable {V : Type} [DecidableEq V]

def pair (e f : Edge V) (H : List (Step V)) (c : V → V)
    (i j k l : V) : Table :=
  let m := merge c (⟨k,l,1⟩ : Edge V)
  ⟨evaluate e f H c,
   if c i = c j then Masses.zero else evaluate e f H (merge c ⟨i,j,1⟩),
   if c k = c l then Masses.zero else evaluate e f H m,
   if c k = c l then Masses.zero else
     if m i = m j then Masses.zero else evaluate e f H (merge m ⟨i,j,1⟩)⟩

theorem count (e f : Edge V) (H : List (Step V)) (c : V → V)
    (i j k l : V) (p q r s : Nat) :
    evaluate e f (⟨k,l,r,s⟩ :: ⟨i,j,p,q⟩ :: H) c =
      (pair e f H c i j k l).value p q r s := by
  by_cases he : c k = c l
  · simp only [evaluate, Step.edge, he, ite_true, pair, Table.value]
    have hz : Masses.zero.mix Masses.zero p q = Masses.zero := by
      simp [Masses.mix, Masses.zero]
    rw [hz]
    rfl
  · simp only [evaluate, Step.edge, he, ite_false, pair, Table.value]
    rfl

theorem graph_iff (e f : Edge V) (H : List (Step V)) (c : V → V)
    (i j k l : V) :
    (∀ p q r s : Nat, 0 ≤
      (evaluate e f (⟨k,l,r,s⟩ :: ⟨i,j,p,q⟩ :: H) c).delta) ↔
      (pair e f H c i j k l).Test := by
  simp only [count, Table.iff_test]

/-- Return to the forest enumeration and the original joint probability. -/
theorem negative (e f : Edge V) (G : List (Edge V)) (i j k l : V)
    (p q : Nat) (he : 0 < e.w) (hf : 0 < f.w)
    (h : (pair e f (G.reverse.map ordinary) id i j k l).Test) :
    Negative e f (G ++ [⟨i,j,p⟩, ⟨k,l,q⟩]) := by
  apply (negative_iff_evaluate _ _ _ he hf).mpr
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, ordinary]
  exact (graph_iff _ _ _ _ _ _ _ _).mpr h 1 p 1 q

end DirectPair
