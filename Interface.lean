import Std

/-!
# Interface inequalities for weighted forest calculations

The proof is exact over the rational numbers and uses only Lean's standard
library. No assumption of strict positivity is needed, including for sums
that would appear as denominators in a proof by division.
-/

namespace ForestInterface

/-- Bounds on a defect associated with two nonnegative parameters. -/
structure Admissible (X Y F : Rat) : Prop where
  x_nonneg : 0 ≤ X
  y_nonneg : 0 ≤ Y
  nonneg : 0 ≤ F
  le_x : F ≤ X
  le_y : F ≤ Y
  bound : (X + Y) * F ≤ X * Y

private theorem sq_nonneg (v : Rat) : 0 ≤ v^2 := by
  have he : v^2 = v * v := by grind
  rw [he]
  rcases (show 0 ≤ v ∨ v ≤ 0 from Rat.le_total) with h | h
  · exact Rat.mul_nonneg h h
  · have hh : 0 ≤ -v := by grind
    have h' := Rat.mul_nonneg hh hh
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h'

variable {X Y F z w G : Rat}

private theorem zero_case (h : Admissible X Y F) (hs : ¬ 0 < X + Y) :
    X = 0 ∧ Y = 0 ∧ F = 0 := by
  obtain ⟨_, _, _, _, _, _⟩ := h
  grind

/-- The quadratic estimate in fact holds for arbitrary rational z and w. -/
theorem quadratic (h : Admissible X Y F) (z w : Rat) :
    (z + w)^2 * F ≤ X * w^2 + Y * z^2 := by
  by_cases hs : 0 < X + Y
  · apply Rat.le_of_mul_le_mul_left _ hs
    have h₁ := Rat.mul_le_mul_of_nonneg_left h.bound (sq_nonneg (z + w))
    have h₂ := sq_nonneg (X*w - Y*z)
    calc
      (X+Y) * ((z+w)^2 * F) = (z+w)^2 * ((X+Y) * F) := by grind
      _ ≤ (z+w)^2 * (X*Y) := h₁
      _ ≤ (z+w)^2 * (X*Y) + (X*w - Y*z)^2 := by grind
      _ = (X+Y) * (X*w^2 + Y*z^2) := by grind
  · obtain ⟨rfl, rfl, rfl⟩ := zero_case h hs
    grind

/-- The exact mixed identity after clearing both denominators. -/
theorem mixed_identity (X Y F z w G : Rat) :
    ((X+Y)*(z+w)) * (X*w + Y*z - (z+w)*F - (X+Y)*G) =
    (X*w - Y*z)^2 + (z+w)^2 * (X*Y - (X+Y)*F) +
      (X+Y)^2 * (z*w - (z+w)*G) := by grind

theorem mixed (h : Admissible X Y F) (k : Admissible z w G) :
    0 ≤ X*w + Y*z - (z+w)*F - (X+Y)*G := by
  by_cases hs : 0 < X + Y
  · by_cases ht : 0 < z + w
    · apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos hs ht)
      rw [Rat.mul_zero, mixed_identity]
      have h₁ := h.bound
      have h₂ := k.bound
      exact Rat.add_nonneg
        (Rat.add_nonneg (sq_nonneg _) (Rat.mul_nonneg (sq_nonneg _) (by grind)))
        (Rat.mul_nonneg (sq_nonneg _) (by grind))
    · obtain ⟨rfl, rfl, rfl⟩ := zero_case k ht
      grind
  · obtain ⟨rfl, rfl, rfl⟩ := zero_case h hs
    grind

theorem product (hf : F ≤ Y) (hg : G ≤ z) : 0 ≤ (Y-F)*(z-G) :=
  Rat.mul_nonneg (by grind) (by grind)

/-- A three-parameter inequality suffices to verify every admissibility bound. -/
theorem admissible_of_schubr {H d : Rat}
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hh : 0 ≤ H) (hd : 0 ≤ d)
    (h : d^2 + d * (X*Y + H*(X+Y)) ≤ X*Y*H) :
    Admissible X Y d := by
  have hsq := sq_nonneg d
  have hxy := Rat.mul_nonneg hx hy
  have hprod := Rat.mul_nonneg hd hxy
  have hs := Rat.add_nonneg hx hy
  have hterm := Rat.mul_nonneg hd (Rat.mul_nonneg hh hs)
  by_cases hp : 0 < H
  · have hb : (X+Y) * d ≤ X*Y := by
      apply Rat.le_of_mul_le_mul_right _ hp
      have he : (X+Y)*d*H = d*(X*Y + H*(X+Y)) - d*(X*Y) := by grind
      rw [he]
      grind
    by_cases ht : 0 < X + Y
    · refine ⟨hx, hy, hd, ?_, ?_, hb⟩
      · apply Rat.le_of_mul_le_mul_left _ ht
        have he : (X+Y)*X = X*Y + X^2 := by grind
        rw [he]
        have := sq_nonneg X
        grind
      · apply Rat.le_of_mul_le_mul_left _ ht
        have he : (X+Y)*Y = X*Y + Y^2 := by grind
        rw [he]
        have := sq_nonneg Y
        grind
    · have h0 : X = 0 ∧ Y = 0 := by grind
      obtain ⟨rfl, rfl⟩ := h0
      have hz : d = 0 := by
        by_cases hv : 0 < d
        · have hvv := Rat.mul_pos hv hv
          have he : d^2 = d*d := by grind
          simp at h
          grind
        · grind
      subst d
      exact ⟨hx, hy, hd, hx, hy, hb⟩
  · have h0 : H = 0 := by grind
    subst H
    have hz : d = 0 := by
      by_cases hv : 0 < d
      · have hvv := Rat.mul_pos hv hv
        have he : d^2 = d*d := by grind
        simp at h
        grind
      · grind
    subst d
    exact ⟨hx, hy, hd, hx, hy, by simpa using hxy⟩

end ForestInterface
