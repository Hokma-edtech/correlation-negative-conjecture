import Std

/-!
# The two-dimensional path inequality

The graph transfer and the Hilbert space projection are external inputs.
This file works with the entries of the projected Gram matrix E.
It checks the sign at (1,−1), the determinant of the corrected
form after clearing denominators, and the bound on the path cost.
-/

namespace PathHilbert
open Lean.Grind Std

variable {R : Type} [CommRing R]

/-- The entries of det(E) R₀, with R₀ as in the manuscript. -/
theorem cleared (e f g d h B : R) (hd : d = e*g-f^2) :
    let a := g
    let b := -f-h*d
    let c := e-B*d
    a+c-2*b = e+2*f+g+(2*h-B)*d ∧
    a*c-b^2 = d*(1-2*h*f-B*g-h^2*d) := by
  dsimp
  rw [hd]
  grind only

/-- Lagrange's identity for one fixed direction in a symmetric binary form. -/
theorem square (a b c x y : R) :
    (a+c-2*b)*(a*x^2+2*b*x*y+c*y^2) =
    (a*c-b^2)*(x+y)^2 + ((a-b)*x+(b-c)*y)^2 := by grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem cancel (a b c : R) (hc : 0 < c) (h : c*a ≤ c*b) : a ≤ b := by
  apply Classical.byContradiction
  intro h'
  have := OrderedRing.mul_lt_mul_of_pos_left (show b < a by grind) hc
  grind

private theorem factor_pos (c a : R) (hc : 0 < c) (h : 0 < c*a) : 0 < a := by
  apply Classical.byContradiction
  intro h'
  have := OrderedRing.mul_nonneg (show 0 ≤ c by grind) (show 0 ≤ -a by grind)
  grind

/-- Looking only in direction (1,−1), the inverse Gram lower bound
from the projection makes the corresponding minor strictly positive. -/
theorem sign (A B k h T e f g d : R)
    (hA : 0 < A) (hB : 0 < B) (hk : 0 ≤ k) (hh : 0 < h)
    (hT : 0 < T) (hd : 0 < d)
    (hproj : (A+2*k+B*(1+T))*d ≤ T*(e+2*f+g)) :
    0 < e+2*f+g+(2*h-B)*d := by
  have h1 := OrderedRing.mul_pos (show 0 < A+2*k+B by grind) hd
  have h2 := OrderedRing.mul_pos (OrderedRing.mul_pos hh hT) hd
  apply factor_pos T _ hT
  grind

/-- Denominator-free version of the comparison between the binary
form and the square of the sum of the two coordinates.
The local energy L dominates the binary form divided by d. -/
theorem bound (a b c x y h d p s L : R)
    (hd : 0 < d) (hp : 0 < p)
    (ht : 0 < a+c-2*b) (hz : a*c-b^2 = d*p)
    (hcost : h^2*(a+c-2*b) ≤ s*p)
    (hL : a*x^2+2*b*x*y+c*y^2 ≤ d*L) :
    0 ≤ L ∧ (h*(x+y))^2 ≤ s*L := by
  have hsq : 0 ≤ ((a-b)*x+(b-c)*y)^2 := OrderedRing.sq_nonneg
  have h1 := square a b c x y
  rw [hz] at h1
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ a+c-2*b by grind)
    (show 0 ≤ d*L-(a*x^2+2*b*x*y+c*y^2) by grind)
  have h3 : p*(x+y)^2 ≤ (a+c-2*b)*L := by
    apply cancel _ _ d hd
    grind
  have h4 : 0 ≤ L := by
    apply cancel _ _ (a+c-2*b) ht
    have := OrderedRing.mul_nonneg (show 0 ≤ p by grind)
      (show 0 ≤ (x+y)^2 from OrderedRing.sq_nonneg)
    grind
  have h5 := OrderedRing.mul_nonneg (show 0 ≤ h^2 from OrderedRing.sq_nonneg)
    (show 0 ≤ (a+c-2*b)*L-p*(x+y)^2 by grind)
  have h6 := OrderedRing.mul_nonneg (show 0 ≤ s*p-h^2*(a+c-2*b) by grind) h4
  refine ⟨h4,?_⟩
  apply cancel _ _ p hp
  grind

/-- Here e,f,g are E₁₁,E₁₂,E₂₂ and d=det(E). The factor w is m₀ det C
and s is the allocation c_*. The last two hypotheses are the scalar
projection bound and the comparison between the local energy and R₀. -/
theorem path_cost (A B k T h e f g d w N Z s x y L : R)
    (hA : 0 < A) (hB : 0 < B) (hk : 0 ≤ k) (hT : 0 < T)
    (hh : 0 < h) (hd : d = e*g-f^2) (hd' : 0 < d)
    (hw : 0 < w) (hs : 0 < s)
    (hN : N = w*h^2*(e+2*f+g+(2*h-B)*d))
    (hZ : Z = w*(1-2*h*f-B*g-h^2*d)) (hbudget : N ≤ s*Z)
    (hproj : (A+2*k+B*(1+T))*d ≤ T*(e+2*f+g))
    (hL : g*x^2+2*(-f-h*d)*x*y+(e-B*d)*y^2 ≤ d*L) :
    0 < N ∧ 0 < Z ∧ 0 ≤ L ∧ (h*(x+y))^2 ≤ s*L := by
  have hsign := sign A B k h T e f g d hA hB hk hh hT hd' hproj
  have hn : 0 < N := by
    rw [hN]
    have hp : 0 < h^2 := by have := OrderedRing.mul_pos hh hh; grind
    exact OrderedRing.mul_pos (OrderedRing.mul_pos hw hp) hsign
  have hz := factor_pos s Z hs (by grind)
  have hp := factor_pos w (1-2*h*f-B*g-h^2*d) hw (by rw [← hZ]; exact hz)
  obtain ⟨h1,h2⟩ := cleared e f g d h B hd
  refine ⟨hn,hz,?_⟩
  apply bound g (-f-h*d) (e-B*d) x y h d _ s L hd' hp (by rw [h1]; exact hsign) h2 _ hL
  apply cancel _ _ w hw
  rw [h1]
  grind

end PathHilbert
