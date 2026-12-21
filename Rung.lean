import Std

/-!
# Two-endpoint block compression for the rung derivative

The paper derives the block form and reduces to the spectrum of
its compression. The lemmas here check the noncommutative square
and sum all scalar eigenbasis contributions.
-/

namespace ForestRung

open Lean.Grind Std

section Blocks
variable {R : Type} [Ring R]

/-- The compressed operator, up to its common scalar multiple,
has diagonal QS and off-diagonal entries QB and QA. -/
theorem compression (Q S A B : R)
    (hQ : Q*Q = 1) (hS : Q*S = -(S*Q))
    (hAQ : A*Q = Q*A) (hBQ : B*Q = Q*B)
    (hAS : A*S = S*A) (hBS : B*S = S*B)
    (hAB : A*B = B*A) :
    Q*S*(Q*S)+Q*B*(Q*A) = A*B-S*S ∧
    Q*S*(Q*B)+Q*B*(Q*S) = 0 ∧
    Q*A*(Q*S)+Q*S*(Q*A) = 0 ∧
    Q*A*(Q*B)+Q*S*(Q*S) = A*B-S*S := by
  have h₁ : Q*S*Q = -S := by
    rw [hS, Ring.neg_mul, Semiring.mul_assoc, hQ, Semiring.mul_one]
  have h₂ : Q*A*Q = A := by
    rw [Semiring.mul_assoc, hAQ, ← Semiring.mul_assoc, hQ, Semiring.one_mul]
  have h₃ : Q*B*Q = B := by
    rw [Semiring.mul_assoc, hBQ, ← Semiring.mul_assoc, hQ, Semiring.one_mul]
  simp only [← Semiring.mul_assoc, h₁, h₂, h₃, Ring.neg_mul, hAS, hBS, hAB]
  grind

end Blocks

section Spectrum
variable {R I : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem scalar (a b s x : R)
    (ha : a = 0 ∨ a^2 = s) (hb : b = 0 ∨ b^2 = s) :
    0 ≤ b*(b-a)*x^2 := by
  have h : 0 ≤ b*(b-a) := by
    have h₀ := OrderedRing.sq_nonneg (a := b)
    have h₁ := OrderedRing.sq_nonneg (a := b-a)
    grind
  exact OrderedRing.mul_nonneg h OrderedRing.sq_nonneg

private theorem sum_nonneg (L : List I) (f : I → R)
    (h : ∀ i ∈ L, 0 ≤ f i) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h₁ := h i (by simp)
    have h₂ := ih (fun j hj => h j (by simp [hj]))
    grind

theorem eigenbasis (L : List I) (u : I → R) (V : I → I → R)
    (s : R) (hs : ∀ i ∈ L, u i = 0 ∨ (u i)^2 = s) :
    0 ≤ (L.map (fun i =>
      (L.map (fun j => u j*(u j-u i)*(V i j)^2)).sum)).sum := by
  apply sum_nonneg
  intro i hi
  apply sum_nonneg
  intro j hj
  exact scalar _ _ _ _ (hs i hi) (hs j hj)

end Spectrum
end ForestRung
