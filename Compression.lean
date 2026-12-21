import Std

/-! Scalar minimization for the imaginary-part obstruction.
The matrix compression, inertia and graph interpretation are proved in the article. -/
namespace Compression
open Lean.Grind Std

variable {R : Type} [CommRing R]

theorem pair_square (a b x y : R) :
    (a+b)*(a*(x+y)^2+b*(x-y)^2) =
    ((a+b)*x+(a-b)*y)^2+4*a*b*y^2 := by grind only

theorem objective (l u x : R) :
    u^2 - l*(2*u*x-l*x^2) = (u-l*x)^2 := by grind only

theorem inverse (d e : R) (h : d*e=1) :
    (1+e)*d = d+1 := by grind only

theorem coefficient (a b x y : R) (ha : a*x=1) (hb : b*y=1) :
    (x+y)*a*b = a+b := by grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem minimum (a b x y : R) :
    4*a*b*y^2 ≤ (a+b)*(a*(x+y)^2+b*(x-y)^2) := by
  rw [pair_square]
  have h : 0 ≤ ((a+b)*x+(a-b)*y)^2 := OrderedRing.sq_nonneg
  grind

theorem schur (f j l c : R) (hj : 0 ≤ j)
    (hl : f ≤ l) (hc : c ≤ f*j) : c ≤ l*j := by
  have := OrderedRing.mul_nonneg (show 0 ≤ l-f by grind) hj
  grind

theorem trace (u v : R) (hu : 0 ≤ u) (hv : v ≤ 0) :
    ((u-v)^2 : R) ≥ (u^2 : R) := by
  have := OrderedRing.mul_nonneg (show 0 ≤ -v by grind)
    (show 0 ≤ 2*u-v by grind)
  grind

theorem assemble (d d' t t' b b' a a' c c' : R)
    (hd : d' ≤ d) (ht : t' ≤ t) (hb : b' ≤ b)
    (ha : a' ≤ a) (hc : c' ≤ c)
    (h : 2*d+t+4*b+a+2*c<0) : 2*d'+t'+4*b'+a'+2*c'<0 := by grind

end Compression
