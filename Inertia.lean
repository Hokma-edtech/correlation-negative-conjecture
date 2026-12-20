import Std

/-!
# Inertia and the mixed entry of a symmetric form

For two vectors x,y in a symmetric bilinear form K, write
a = xᵀKx, b = yᵀKy, c = xᵀKy. The row sums a+c and b+c are
xᵀKm and yᵀKm for m=x+y. All calculations in this module are over
the rationals. No matrix-theoretic assertion about forests is assumed
or built into these definitions.
-/

namespace ForestInertia

/-- The form on px+qy in the ordered basis x,y. The vectors themselves
need not be independent for the identity to hold. -/
def Q (a b c p q : Rat) : Rat :=
  a*(p*p) + 2*c*p*q + b*(q*q)

/-- The restriction of a hyperplane inequality to the two directions.
Here r and s denote the values of the linear functional on x and y. -/
def NonpositiveOnKernel (a b c r s : Rat) : Prop :=
  ∀ p q : Rat, r*p + s*q = 0 → Q a b c p q ≤ 0

theorem energy_identity (a b c p q : Rat) :
    Q a b c p q = (a+c)*(p*p) + (b+c)*(q*q) + (-c)*((p-q)*(p-q)) := by
  unfold Q
  grind

theorem determinant_identity (a b c : Rat) :
    (a+c)*(b+c) - c*((a+c)+(b+c)) = a*b - c*c := by grind

private theorem sq_nonneg (p : Rat) : 0 ≤ p*p := by
  rcases (show 0 ≤ p ∨ p ≤ 0 from Rat.le_total) with h | h
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -p := by grind
    have hp := Rat.mul_nonneg hn hn
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hp

private theorem sq_pos (p : Rat) (hp : p ≠ 0) : 0 < p*p := by
  rcases (show 0 ≤ p ∨ p ≤ 0 from Rat.le_total) with h | h
  · have hpos := Rat.lt_of_le_of_ne h (Ne.symm hp)
    exact Rat.mul_pos hpos hpos
  · have hn : 0 < -p := by grind
    have hpos := Rat.mul_pos hn hn
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hpos

variable {a b c r s : Rat}

/-- Every direction with p≠q has positive energy when the mixed
entry is negative. The total row sum is allowed to vanish here. -/
theorem positive_off_diagonal (ha : 0 ≤ a+c) (hb : 0 ≤ b+c) (hc : c < 0)
    (p q : Rat) (hpq : p ≠ q) : 0 < Q a b c p q := by
  rw [energy_identity]
  have h₁ := Rat.mul_nonneg ha (sq_nonneg p)
  have h₂ := Rat.mul_nonneg hb (sq_nonneg q)
  have h₃ := Rat.mul_pos (show 0 < -c by grind) (sq_pos (p-q) (by grind))
  grind

/-- A negative mixed entry with strictly positive total row sum
forces strict positivity on the entire two-dimensional coefficient plane. -/
theorem positive_definite_of_negative (ha : 0 ≤ a+c) (hb : 0 ≤ b+c)
    (ht : 0 < (a+c)+(b+c)) (hc : c < 0)
    (p q : Rat) (hne : p ≠ 0 ∨ q ≠ 0) : 0 < Q a b c p q := by
  by_cases hpq : p = q
  · subst q
    have h : Q a b c p p = ((a+c)+(b+c))*(p*p) := by unfold Q; grind
    rw [h]
    exact Rat.mul_pos ht (sq_pos p (by grind))
  · exact positive_off_diagonal ha hb hc p q hpq

/-- Strict positivity also appears as a strict determinant inequality. -/
theorem determinant_positive_of_negative (ha : 0 ≤ a+c) (hb : 0 ≤ b+c)
    (ht : 0 < (a+c)+(b+c)) (hc : c < 0) : 0 < a*b - c*c := by
  rw [← determinant_identity]
  have hp := Rat.mul_nonneg ha hb
  have hq := Rat.mul_pos (show 0 < -c by grind) ht
  rw [Rat.neg_mul] at hq
  grind

/-- In particular a nonpositive determinant suffices whenever mᵀKm > 0. -/
theorem mixed_of_determinant (ha : 0 ≤ a+c) (hb : 0 ≤ b+c)
    (ht : 0 < (a+c)+(b+c)) (hd : a*b - c*c ≤ 0) : 0 ≤ c := by
  by_cases hc : c < 0
  · have hp := determinant_positive_of_negative ha hb ht hc
    grind
  · grind

/-- A hyperplane whose functional does not vanish on m suffices,
even when mᵀKm = 0. We test the vector sx−ry. -/
theorem mixed_of_transverse_kernel (ha : 0 ≤ a+c) (hb : 0 ≤ b+c)
    (hk : NonpositiveOnKernel a b c r s) (hrs : r+s ≠ 0) : 0 ≤ c := by
  by_cases hc : c < 0
  · have hp := positive_off_diagonal ha hb hc s (-r) (by grind)
    have hn := hk s (-r) (by grind)
    grind
  · grind

/-- Hyperplane test for a positive total row sum. It also works when
the functional vanishes on the entire span. -/
theorem mixed_of_kernel (ha : 0 ≤ a+c) (hb : 0 ≤ b+c)
    (ht : 0 < (a+c)+(b+c)) (hk : NonpositiveOnKernel a b c r s) : 0 ≤ c := by
  by_cases hrs : r+s = 0
  · have hm := hk 1 1 (by grind)
    have h : Q a b c 1 1 = (a+c)+(b+c) := by unfold Q; grind
    grind
  · exact mixed_of_transverse_kernel ha hb hk hrs

/-- A single criterion including the degenerate total row sum. -/
theorem mixed_of_inertia (ha : 0 ≤ a+c) (hb : 0 ≤ b+c)
    (h : ∃ r s : Rat, NonpositiveOnKernel a b c r s ∧
      (0 < (a+c)+(b+c) ∨ r+s ≠ 0)) : 0 ≤ c := by
  obtain ⟨r,s,hk,ht|ht⟩ := h
  · exact mixed_of_kernel ha hb ht hk
  · exact mixed_of_transverse_kernel ha hb hk ht

/-- The zero-total case really needs extra information. Q=(p−q)²
is zero on p=q, and has nonnegative row sums but negative mixed entry. -/
theorem zero_total_obstruction :
    let a : Rat := 1
    let b : Rat := 1
    let c : Rat := -1
    a+c = 0 ∧ b+c = 0 ∧ NonpositiveOnKernel a b c 1 (-1) ∧ c < 0 := by
  refine ⟨by grind,by grind,?_,by grind⟩
  intro p q hpq
  have he : p = q := by grind
  subst q
  unfold Q
  grind

end ForestInertia
