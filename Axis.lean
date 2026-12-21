import Std

/-!
# The endpoint Schur complement on an axis

All identities are over ordered fields after clearing denominators.
The residue data, spectral inertia and matrix calculations are supplied
by the graph proof. The tangent test is proved pointwise in any direction.
-/
namespace Axis
open Lean.Grind Std
variable {R : Type} [CommRing R]

theorem determinant (a b k d : R) (hk : (a+b-1)*k = a*b+d) :
    (b-k)*(a-k)-k^2 = -k-d ∧
    (a+b-1)*(b-k) = b^2-b-d ∧
    (a+b-1)*(k+d) = (b+d)*(a+b-1)-(b^2-b-d) := by
  grind only

/-- Evaluate the numerator of the inverse at the zero of its denominator,
multiplying by (b+d)^2 to avoid division. -/
theorem remainder (b d x y : R) :
    let w := -d*b
    let r := b+d
    (w^2-w*r-d*r^2)*x^2 + 2*(w*b+d*r)*r*x*y + (b^2-b-d)*r^2*y^2 =
    (b^2-b-d)*(r*y-d*x)^2 := by
  dsimp
  grind only

theorem quotient (a c b d x y : R) :
    let f := fun z => (z^2-z-d)*x^2 + 2*(z*b+d)*x*y + (b^2-b-d)*y^2
    f a - f c = (a-c)*((a+c-1)*x^2+2*b*x*y) := by
  dsimp
  grind only

/-- The exact remainder above the tangent of t ↦ -t/(c+t). -/
theorem tangent (t s c : R) :
    -t*(c+s)^2+s*(c+t)*(c+s)+c*(t-s)*(c+t) = c*(t-s)^2 := by
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem certificate (t s f intercept slope a b : R)
    (ht : 0 ≤ t) (hi : 0 ≤ intercept) (hs : 0 ≤ slope)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : f = intercept + slope*t + (a+b)*(t-s)^2) :
    0 ≤ f := by
  have := OrderedRing.mul_nonneg hs ht
  have := OrderedRing.mul_nonneg (show 0 ≤ a+b by grind)
    (show 0 ≤ (t-s)^2 from OrderedRing.sq_nonneg)
  grind
end Axis
