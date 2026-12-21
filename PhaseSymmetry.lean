import Std

/-!
# Scalar identities for the three-contact symmetrizer

These are the cofactor expansion with the common off-diagonal entry
removed and the strict positivity of the scaling factors. The matrix
congruence and continuity argument are in the paper.
-/
namespace PhaseSymmetry
open Lean.Grind Std
variable {R : Type} [CommRing R]

def factor (x y z a b u v h : R) : R :=
  (a+z*u)*(b+y*v) - (y-x)*(z-x)*h

/-- In the notation of the paper x,y,z are the three ratios minus one,
a and b are entries of the diagonal of W-M, u and v the corresponding
entries of W, and h is the squared modulus on the complementary edge. -/
theorem cofactor (x y z a b u v h : R) :
    (a+x*u)*(b+x*v)-(x-z)*u*(b+x*v)
      - (x-y)^2*h+(x-y)*(x-z)*h = factor y x z a b u v h := by
  unfold factor
  grind only

theorem diagonal_endpoint (a b c w : R) :
    factor 0 0 0 b c 0 0 0 * (w*b*c) * a^2 = (a*b*c)^2*w := by
  unfold factor
  grind only

/-- A row of W times the adjugate of the precision with the
complementary edge deleted. The primed symbols stand for conjugates. -/
theorem row_identity (a b c p q p' q' u v w : R) :
    let det := a*b*c - p*p'*c - q*q'*b
    let h := u*b*c - v*p'*c - w*q'*b
    let k := -u*p*c + v*(a*c-q*q') + w*p*q'
    let l := -u*q*b + v*q*p' + w*(a*b-p*p')
    h*a+k*p'+l*q' = u*det ∧ h*p+k*b = v*det ∧ h*q+l*c = w*det := by
  grind only

theorem expansion (x y z a b u v h : R) :
    factor x y z a b u v h =
    (a*b-x^2*h)+y*z*(u*v-h)+a*y*v+b*z*u+x*(y+z)*h := by
  unfold factor
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem factor_pos (x y z a b u v h : R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (hh : 0 ≤ h)
    (hw : h < u*v) (ho : x^2*h < a*b) : 0 < factor x y z a b u v h := by
  unfold factor
  have h₂ := OrderedRing.mul_nonneg hy (show 0 ≤ a*v by
    have := OrderedRing.mul_pos ha hv
    grind)
  have h₃ := OrderedRing.mul_nonneg hz (show 0 ≤ b*u by
    have := OrderedRing.mul_pos hb hu
    grind)
  have h₄ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hy hz)
    (show 0 ≤ u*v-h by grind)
  have h₅ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hx hy) hh
  have h₆ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hx hz) hh
  grind


end PhaseSymmetry
