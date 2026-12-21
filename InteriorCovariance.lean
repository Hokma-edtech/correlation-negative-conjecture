import Std
/-!
# A covariance test for opposite direct edges

The paper derives the common correction for two disjoint pairs by
conditioning on the interior forest. This file proves the resulting
defect identity and the sign test in a two-dimensional span.
-/
namespace InteriorCovariance
open Lean.Grind Std
variable {K : Type} [CommRing K]

/-- Triples are indexed by the omitted terminal. P, Q and R are
the excesses for 01|23, 02|13 and 03|12 over the pair products. -/
theorem ordering (t0 t1 t2 t3 P Q R : K) :
    (t0+t1+Q+R)+(t2+t3+Q+R) -
      ((t0+t2+P+R)+(t1+t3+P+R)) = 2*(Q-P) := by grind only

/-- The contribution from taking four attachments on the same tree
drops out. Constants in either conditional mass also drop out. -/
theorem common (a b c d x y u v p q k : K) :
    (a*b+a*y+x*b+p-k-(a+x)*(b+y)) -
    (c*d+c*v+u*d+q-k-(c+u)*(d+v)) =
    (p-x*y)-(q-u*v) := by grind only

/-- Polarization of the difference of the two pairing products
for a centered symmetric form with entries A, C, D. -/
theorem orientation (A C D r s t u : K) :
    (t*A+u*C)*(r*C+s*D) - (r*A+s*C)*(t*C+u*D) =
      (r*u-s*t)*(C^2-A*D) := by grind only

def form (A C D a b c d : K) : K := a*c*A+(a*d+b*c)*C+b*d*D

theorem minors (A C D a b c d e f g h : K) :
    form A C D a b e f * form A C D c d g h -
    form A C D a b c d * form A C D e f g h =
      (a*h-b*g)*(c*f-d*e)*(C^2-A*D) := by
  unfold form
  grind only

theorem center (A C D a c d : K) :
    (c-C)^2-(a-A)*(d-D) =
       (c^2-a*d)-2*C*c+C^2+a*D+A*d-A*D := by grind only

theorem rayleigh (A D C h s : K) :
    A*D-h*(1+2*C*s-h*s^2) =
      A*D-C^2-h+(h*s-C)^2 := by grind only

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem variance (A D C h s : K) (hh : h*s = C)
    (hR : 0 ≤ A*D-h*(1+2*C*s-h*s^2)) :
    0 ≤ A*D-C^2-h := by
  rw [rayleigh,hh] at hR
  grind

theorem exclusion (r s t u A D C h : K) (hd : r*u ≤ s*t)
    (hk : 0 ≤ A*D-C^2-h) :
    (r*u-s*t)*(A*D-C^2-h) ≤ 0 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ s*t-r*u by grind) hk
  grind

theorem nested (l p q r t : K) (hl : l ≤ p) (hp : p ≤ r) (hr : r ≤ t) (hq : 0 ≤ q) :
    (r-l)*(p-t)*q ≤ 0 ∧ (p-l)*(r-t)*q ≤ 0 := by
  have h := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ r-l by grind) (show 0 ≤ t-p by grind)) hq
  have k := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ p-l by grind) (show 0 ≤ t-r by grind)) hq
  constructor <;> grind

end InteriorCovariance
