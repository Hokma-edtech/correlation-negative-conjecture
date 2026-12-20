import ForestReduction

/-!
# A pinned two-by-two test for negative forest correlation

All graph masses are natural numbers. Derivatives and differences are
signed integers, without any division. The test is sufficient, and its
exact slack is recorded separately. The test itself is not assumed as an
axiom or claimed for all graphs.
-/

namespace ForestPinned

open ForestReduction

variable {V : Type} [DecidableEq V]

/-- The mass of forests connecting i to j. -/
def C (G : List (Edge V)) (i j : V) : Nat :=
  mass (forests G) (fun s => s.c i == s.c j)

/-- A permissible extra edge f must join different components. Its own
activity is omitted from this sum. -/
def after (G : List (Edge V)) (f : Edge V) (i j : V) : Nat :=
  mass (forests G) (fun s =>
    apart f s && (merge s.c f i == merge s.c f j))

/-- Numerator of the derivative of the connection probability when f is
added at activity zero. The denominator is (Z G)². -/
def c (G : List (Edge V)) (f : Edge V) (i j : V) : Int :=
  (Z G : Int) * after G f i j -
    (mass (forests G) (apart f) : Int) * C G i j

private theorem add_before (e : Edge V) (K : List (State V)) :
    mass K (apart e) + mass K (fun s => s.c e.a == s.c e.b) = total K := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    simp only [total, mass, List.map_cons, List.sum_cons, ite_true] at *
    by_cases h : s.c e.a = s.c e.b
    · simp [apart, h] at *
      omega
    · simp [apart, h] at *
      omega

private theorem allowed_after (e f : Edge V) (s : State V)
    (hf : s.c f.a ≠ s.c f.b) :
    merge s.c f e.a ≠ merge s.c f e.b ↔ joint e f s = true := by
  simp only [merge, joint, crossed, apart, Bool.and_eq_true,
    Bool.not_eq_true', bne_iff_ne]
  split <;> split <;> grind

private theorem add_after (e f : Edge V) (K : List (State V)) :
    mass K (joint e f) +
    mass K (fun s => apart f s && (merge s.c f e.a == merge s.c f e.b)) =
    mass K (apart f) := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    simp only [mass, List.map_cons, List.sum_cons] at *
    by_cases hf : s.c f.a = s.c f.b
    · have hf' : apart f s = false := by simp [apart, hf]
      have hj : joint e f s = false := by simp [joint, hf']
      simp only [hf',hj,Bool.false_and,Bool.false_eq_true,ite_false,Nat.zero_add]
      exact ih
    · have hf' : apart f s = true := by simp [apart, hf]
      have h := allowed_after e f s hf
      by_cases hm : merge s.c f e.a = merge s.c f e.b
      · have hj : joint e f s = false := by grind
        simp [hf',hm,hj] at ih ⊢
        omega
      · have hj := h.mp hm
        simp [hf',hm,hj] at ih ⊢
        omega

/-- The two connected masses are the complementary terms in the ordinary
deletion and permitted-contraction counts. -/
theorem complements (G : List (Edge V)) (e f : Edge V) :
    mass (forests G) (apart e) + C G e.a e.b = Z G ∧
    mass (forests G) (joint e f) + after G f e.a e.b =
      mass (forests G) (apart f) :=
  ⟨add_before e (forests G), add_after e f (forests G)⟩

private theorem difference (n A B u P Q : Nat) (h : A + P = n) (k : u + Q = B) :
    (n : Int)*Q - (B : Int)*P = (A : Int)*B - (n : Int)*u := by
  subst n B
  simp only [Int.natCast_add]
  grind

/-- If n,A,B,u are the total, the two individual admissible masses and the
joint admissible mass, the signed connection derivative is AB−nu. -/
theorem connection_identity (G : List (Edge V)) (e f : Edge V) :
    c G f e.a e.b =
      (mass (forests G) (apart e) : Int) * mass (forests G) (apart f) -
      (Z G : Int) * mass (forests G) (joint e f) := by
  obtain ⟨h,k⟩ := complements G e f
  exact difference _ _ _ _ _ _ h k

theorem negative_iff_connection (G : List (Edge V)) (e f : Edge V)
    (he : 0 < e.w) (hf : 0 < f.w) :
    Negative e f G ↔ 0 ≤ c G f e.a e.b := by
  rw [negative_iff_fourTerminal e f G he hf, connection_identity]
  unfold fourTerminal Z
  dsimp only
  rw [Nat.mul_comm (mass _ (joint e f)), ← Int.ofNat_le, Int.natCast_mul, Int.natCast_mul]
  omega

/-- Unit probe from the first endpoint of f to i. -/
def probe (f : Edge V) (i : V) : Edge V := ⟨f.a,i,1⟩

def v (G : List (Edge V)) (f : Edge V) (i : V) : Nat := C G f.a i

def d (G : List (Edge V)) (f : Edge V) (i : V) : Int := c G f f.a i

theorem incident_iff (G : List (Edge V)) (f : Edge V) (i : V)
    (hf : 0 < f.w) : Negative (probe f i) f G ↔ 0 ≤ d G f i :=
  negative_iff_connection G (probe f i) f (Nat.zero_lt_succ 0) hf

def E (G : List (Edge V)) (f : Edge V) (i j : V) : Int :=
  (v G f i : Int) * d G f j + (v G f j : Int) * d G f i -
    (Z G : Int) * c G f i j

def skew (G : List (Edge V)) (f : Edge V) (i j : V) : Int :=
  (v G f i : Int) * d G f j - (v G f j : Int) * d G f i

theorem connection_diagonal (G : List (Edge V)) (f : Edge V) (i : V) :
    c G f i i = 0 := by
  simp [c, after, C, Z, total, Int.mul_comm]

theorem E_diagonal (G : List (Edge V)) (f : Edge V) (i : V) :
    E G f i i = 2 * (v G f i : Int) * d G f i := by
  unfold E
  rw [connection_diagonal]
  grind

theorem slack_identity (G : List (Edge V)) (f : Edge V) (i j : V) :
    E G f i i * E G f j j + (skew G f i j)^2 =
      ((v G f i : Int) * d G f j + (v G f j : Int) * d G f i)^2 := by
  rw [E_diagonal, E_diagonal]
  unfold skew
  grind

private theorem zero_weight (G : List (Edge V)) (e f : Edge V)
    (h : e.w = 0 ∨ f.w = 0) : Negative e f G := by
  unfold Negative
  change mass (extensions e f (forests G)) _ * total (extensions e f (forests G)) ≤
    mass (extensions e f (forests G)) _ * mass (extensions e f (forests G)) _
  rw [(deletion_counts e f (forests G)).2.2.2]
  rcases h with h | h <;> simp [h]

private theorem cross_nonneg (G : List (Edge V)) (f : Edge V) (i j : V)
    (hi : 0 ≤ d G f i) (hj : 0 ≤ d G f j) :
    0 ≤ (v G f i : Int) * d G f j + (v G f j : Int) * d G f i :=
  Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) hj)
    (Int.mul_nonneg (Int.natCast_nonneg _) hi)

/-- A failure of negative correlation forces a strictly positive off-diagonal
entry, and violates the minor test by more than the entire slack term. -/
theorem pinned_obstruction (G : List (Edge V)) (e f : Edge V)
    (hi : 0 ≤ d G f e.a) (hj : 0 ≤ d G f e.b) (bad : ¬ Negative e f G) :
    0 < E G f e.a e.b ∧
    E G f e.a e.a * E G f e.b e.b + (skew G f e.a e.b)^2 <
      (E G f e.a e.b)^2 := by
  have he : 0 < e.w := Nat.pos_of_ne_zero (fun h => bad (zero_weight G e f (Or.inl h)))
  have hf : 0 < f.w := Nat.pos_of_ne_zero (fun h => bad (zero_weight G e f (Or.inr h)))
  have hneg : c G f e.a e.b < 0 :=
    Int.not_le.mp (fun h => bad ((negative_iff_connection G e f he hf).mpr h))
  have hz : (0 : Int) < Z G := by have h := Z_pos G; omega
  have hgap := Int.mul_pos hz (show 0 < -c G f e.a e.b by omega)
  rw [Int.mul_neg] at hgap
  have h₀ := cross_nonneg G f e.a e.b hi hj
  have h₁ : (v G f e.a : Int) * d G f e.b + (v G f e.b : Int) * d G f e.a <
      E G f e.a e.b := by unfold E; omega
  refine ⟨by omega,?_⟩
  rw [slack_identity]
  have h₂ := Int.mul_self_lt_mul_self h₀ h₁
  simpa [Int.pow_succ] using h₂

/-- In particular, a counterexample forces a strictly negative two-by-two
principal determinant and a strictly positive off-diagonal entry. -/
theorem negative_minor_of_failure (G : List (Edge V)) (e f : Edge V)
    (hi : 0 ≤ d G f e.a) (hj : 0 ≤ d G f e.b) (bad : ¬ Negative e f G) :
    0 < E G f e.a e.b ∧
    E G f e.a e.a * E G f e.b e.b < (E G f e.a e.b)^2 := by
  obtain ⟨h,k⟩ := pinned_obstruction G e f hi hj bad
  have hsq := Int.sq_nonneg (skew G f e.a e.b)
  exact ⟨h, by omega⟩

/-- Only a positive off-diagonal entry needs testing. -/
theorem negative_of_one_sided (G : List (Edge V)) (e f : Edge V)
    (hi : 0 ≤ d G f e.a) (hj : 0 ≤ d G f e.b)
    (test : 0 < E G f e.a e.b →
      (E G f e.a e.b)^2 ≤ E G f e.a e.a * E G f e.b e.b) : Negative e f G := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨hp,hlt⟩ := negative_minor_of_failure G e f hi hj bad
  exact (Int.not_le.mpr hlt) (test hp)

/-- A nonnegative two-by-two principal determinant suffices. -/
theorem negative_of_pinned_minor (G : List (Edge V)) (e f : Edge V)
    (hi : 0 ≤ d G f e.a) (hj : 0 ≤ d G f e.b)
    (test : (E G f e.a e.b)^2 ≤ E G f e.a e.a * E G f e.b e.b) : Negative e f G :=
  negative_of_one_sided G e f hi hj (fun _ => test)

/-- With the two incident signs available, the only additional hypothesis
is the positive-entry test. -/
theorem negative_of_incident_and_pinned (G : List (Edge V)) (e f : Edge V)
    (hi : Negative (probe f e.a) f G) (hj : Negative (probe f e.b) f G)
    (test : 0 < E G f e.a e.b →
      (E G f e.a e.b)^2 ≤ E G f e.a e.a * E G f e.b e.b) : Negative e f G := by
  by_cases hf : f.w = 0
  · exact zero_weight G e f (Or.inr hf)
  · have hf' := Nat.pos_of_ne_zero hf
    exact negative_of_one_sided G e f ((incident_iff G f e.a hf').mp hi)
      ((incident_iff G f e.b hf').mp hj) test

/-- Including the skew square turns the one-sided test into an equivalence.
The other theorems do not use the forward implication. -/
theorem negative_iff_with_slack (G : List (Edge V)) (e f : Edge V)
    (he : 0 < e.w) (hf : 0 < f.w) (hi : 0 ≤ d G f e.a) (hj : 0 ≤ d G f e.b) :
    Negative e f G ↔
      (0 < E G f e.a e.b →
        (E G f e.a e.b)^2 ≤ E G f e.a e.a * E G f e.b e.b + (skew G f e.a e.b)^2) := by
  constructor
  · intro good hp
    have h := (negative_iff_connection G e f he hf).mp good
    have hh := Int.mul_nonneg (Int.natCast_nonneg (Z G)) h
    rw [slack_identity]
    have hu : E G f e.a e.b ≤
        (v G f e.a : Int) * d G f e.b + (v G f e.b : Int) * d G f e.a := by
      unfold E
      omega
    simpa [Int.pow_succ] using Int.mul_self_le_mul_self (Int.le_of_lt hp) hu
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨hp,hlt⟩ := pinned_obstruction G e f hi hj bad
    exact (Int.not_le.mpr hlt) (h hp)

end ForestPinned
