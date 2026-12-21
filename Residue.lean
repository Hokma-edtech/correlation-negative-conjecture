import Std

/-!
# The pole at negative edge activity

Division-free algebra for the residue of the marked connection
matrix and the decomposition of the remaining mixed direction.
A graph supplies all parameters and the mixed derivative bound.
-/

namespace Residue

open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- At the root x = -1/q, the two expansions of the same block give
x T = b (1+a x) K. The displayed conclusion is the residue formula. -/
theorem identity (x q a b T K : R) (hx : x*q = -1)
    (h : x*T = b*(1+a*x)*K) : -T = b*(q-a)*K := by
  have h1 := congrArg (fun u : R => u*q) h
  have h2 := congrArg (fun u : R => u*T) hx
  have h3 := congrArg (fun u : R => u*(a*b*K)) hx
  grind only

/-- sigma = sum p_j, A = sum p_j z_j, B = sum p_j z_j^2 and y=z_i.
The first bracket is the expansion of sum p_j (z_j-c y)^2. -/
theorem defect (sigma s c A B y : R) (hc : s=(1+sigma)*c) :
    B-s*y^2+(A-s*y)^2 =
      (B-2*c*y*A+sigma*c^2*y^2)+(A-sigma*c*y)^2-s*(1-c)*y^2 := by
  rw [hc]
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem cancel (p q : R) (hp : 0 < p) (h : 0 ≤ p*q) : 0 ≤ q := by
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos hp (show 0 < -q by grind)
  grind

/-- The probability bound gives c >= 1 and removes the negative term. -/
theorem coefficient (sigma s c q : R)
    (hsigma : 0 ≤ sigma) (hs : 0 < s) (hc : s=(1+sigma)*c)
    (hq : s*q=1) (h : (1+sigma)*q ≤ 1) : 1 ≤ c := by
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ s by grind)
    (show 0 ≤ 1-(1+sigma)*q by grind)
  have h2 := congrArg (fun u : R => (1+sigma)*u) hq
  have h3 := cancel (1+sigma) (c-1) (by grind) (by grind)
  grind

/-- Nonnegativity of the direction from the sum of squares. -/
theorem direction (sigma s c A B y : R)
    (hs : 0 ≤ s) (hc : s=(1+sigma)*c) (h : 1 ≤ c)
    (hB : 0 ≤ B-2*c*y*A+sigma*c^2*y^2) :
    0 ≤ B-s*y^2+(A-s*y)^2 := by
  rw [defect sigma s c A B y hc]
  have h1 : 0 ≤ (A-sigma*c*y)^2 := OrderedRing.sq_nonneg
  have h2 := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg hs (show 0 ≤ c-1 by grind))
    (show 0 ≤ y^2 from OrderedRing.sq_nonneg)
  grind

/-- The strict three-terminal difference after deleting vi and vo. -/
theorem adjacent (X Y H d : R) (hH : 0 < H) (hd : d ≤ H) :
    0 < (1+Y+H)*(1+X+H)-(1+X+Y+H+(d+X*Y+H*(X+Y))) := by
  have := OrderedRing.mul_pos hH hH
  grind

/-- Apply the mixed derivative bound at the real shift to each test
vector. The nonnegative scalar K comes from matrix stability. -/
theorem sign (x q a b T K : R) (hx : x*q = -1)
    (h : x*T = b*(1+a*x)*K) (ha : a ≤ q) (hb : 0 ≤ b) (hk : 0 ≤ K) :
    T ≤ 0 := by
  have h1 := identity x q a b T K hx h
  have h2 := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg hb (show 0 ≤ q-a by grind)) hk
  grind

end Residue
