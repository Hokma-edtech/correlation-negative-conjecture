import Std
/-!
# Two attachments at the endpoints of a test edge

The graph argument produces a positive semidefinite form A by real
stability and complementary minors. This file checks its binary values,
the radial calculation, and the persistence of a strict negative sign.
-/
namespace SharedTriangle
open Lean.Grind Std
variable {K : Type} [CommRing K]

theorem binary_value (e x v b u : K) :
    (e+v)*x+v-(x*e+x*v-u^2+b)=v+u^2-b := by grind only

theorem single_edge (e x u v b : K) :
    (1+x)*(e+v)+(b-v-u^2)-(1+x)*(e+v) = -(v+u^2-b) := by grind only

theorem centered (x y z d : K) :
    4*(1+x+y+z+x*y+x*z+y*z+d) =
    (2*x+1)*(2*y+1)+(2*z+1)*(2*x+2*y+2)+4*d+1 := by grind only

def form (i j c x y : K) : K := x^2*i+2*c*x*y+y^2*j

theorem polarization (i j c Y Z : K) :
    (Y+Z)*(Y*j+Z*i)-Y*Z*form i j c 1 1 = form i j c Z (-Y) := by
  unfold form
  grind only

/-- The slope in s is −k for the residual N−bD. The constant
in that residual, when Y=Z=0, is h. -/
theorem numerator (b h i j k Y Z g C r : K) :
    let D := r^2*Y*Z+g*r*(Y+Z)+C
    let d := r*(Y+Z)
    let N := b*D+h-r*(Y*j+Z*i)
    let n := b*d-k
    n*D-N*d =
      r^2*((Y+Z)*(Y*j+Z*i)-Y*Z*k)+r*(-(Y+Z)*(g*k+h))-C*k := by
  dsimp only
  grind only

theorem difference (Q L C k r : K) :
    r*(Q+L-C*k)-(r^2*Q+r*L-C*k) = (1-r)*(r*Q+C*k) := by grind only

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem descent (i j c Y Z C L r : K)
    (hp : ∀ x y : K, 0 ≤ form i j c x y)
    (hc : 0 ≤ C) (hr : 0 < r) (hr' : r ≤ 1)
    (hneg : (Y+Z)*(Y*j+Z*i)-Y*Z*form i j c 1 1+L-C*form i j c 1 1 < 0) :
    r^2*((Y+Z)*(Y*j+Z*i)-Y*Z*form i j c 1 1)+r*L-C*form i j c 1 1 < 0 := by
  rw [polarization] at hneg ⊢
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ r by grind) (hp Z (-Y))
  have h2 := OrderedRing.mul_nonneg hc (hp 1 1)
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ 1-r by grind)
    (show 0 ≤ r*form i j c Z (-Y)+C*form i j c 1 1 by grind)
  have h4 := OrderedRing.mul_pos hr
    (show 0 < -(form i j c Z (-Y)+L-C*form i j c 1 1) by grind)
  have h5 := difference (form i j c Z (-Y)) L C (form i j c 1 1) r
  grind

end SharedTriangle
