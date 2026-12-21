import Std

/-!
# Bounds on centered variance coefficients
The determinant lemma, matrix stability and limits at real shifts are
used on paper. The scalar proof covers the affine change of variable,
its nonnegative quadratic, the discriminant including zero leading term,
and the two numerical obstructions.
-/
namespace MomentBounds
open Lean.Grind Std
variable {R : Type} [CommRing R]

theorem coefficient_shift (a b n t z : R) (hz : z*(1+t*n)=t) :
    (1+t*n)*(a+z*(b-n*a)) = a+t*b := by
  have : a+t*b-(1+t*n)*(a+z*(b-n*a)) =
    (t-z*(1+t*n))*(b-n*a) := by grind only
  rw [hz] at this
  grind only

theorem determinant_shift (a b c d e f h u z : R) :
    (a-z*d)*(c-z*f)-(b-z*e)^2-(h+z*u) =
      (a*c-b^2-h)+z*(2*b*e-a*f-c*d-u)+z^2*(d*f-e^2) := by
  grind only

theorem dilution (h s t g x : R) :
    x^3*h+x^4*s-2*x^5*t-2*x^6*g =
    x^3*(h+x*s-2*x^2*t-2*x^3*g) := by grind only

theorem derivative_example :
    (111200: Int)+60156-11932*16 = -4889*4 := by decide

theorem determinant_example :
    (114952 : Int)^2*2338-114952*807811856+2*30982670957728 =
    -2688704 := by decide

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem discriminant (a b c : K) (ha : 0 ≤ a)
    (hp : ∀ z : K, 0 ≤ c+z*b+z^2*a) : b^2 ≤ 4*c*a := by
  by_cases h : a = 0
  · subst a
    by_cases h0 : b = 0
    · rw [h0]; grind
    · let z := (-c-1)/b
      have eq : z*b = -c-1 := Field.div_mul_cancel h0
      have := hp z
      grind
  · let z := -b/(2*a)
    have he : z*(2*a) = -b := Field.div_mul_cancel (by grind)
    have e : 4*a*(c+z*b+z^2*a)=4*c*a-b^2+(z*(2*a)+b)^2 := by grind only
    rw [he] at e
    have := OrderedRing.mul_nonneg (show 0 ≤ 4*a by grind) (hp z)
    grind

theorem component_sign (k h s t g : K)
    (hb : k+h+s ≤ 2*t+2*g) (hr : 2*t+2*g ≤ h+s) : k ≤ 0 := by grind

end MomentBounds
