import Lorentz

/-!
Reverse Cauchy--Schwarz for a timelike vector via a sum of squares.
-/
namespace Lorentz
open Lean.Grind Std
variable {R : Type} [CommRing R]
set_option maxHeartbeats 3000000

def norm2 (x y z : R) := x^2+y^2+z^2
def dot (x y z a b c : R) := x*a+y*b+z*c

theorem squares (x y z a b c : R) :
    (x+y+z)^2 * ((B x y z a b c)^2 - 4*Q x y z*Q a b c) =
    2*Q x y z*norm2 ((x+y+z)*a-(a+b+c)*x)
      ((x+y+z)*b-(a+b+c)*y) ((x+y+z)*c-(a+b+c)*z)
      + ((x+y+z)*dot x y z a b c-(a+b+c)*norm2 x y z)^2 := by
  unfold Q B norm2 dot
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R]

theorem sq (x : R) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have := OrderedRing.mul_nonneg h h
    grind
  · have h' : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg h' h'
    grind

theorem reverse_cauchy (x y z a b c : R)
    (hx : 0 < x+y+z) (hq : 0 ≤ Q x y z) :
    4*Q x y z*Q a b c ≤ (B x y z a b c)^2 := by
  have h1 := sq ((x+y+z)*a-(a+b+c)*x)
  have h2 := sq ((x+y+z)*b-(a+b+c)*y)
  have h3 := sq ((x+y+z)*c-(a+b+c)*z)
  have h4 := sq ((x+y+z)*dot x y z a b c-(a+b+c)*norm2 x y z)
  have h5 := OrderedRing.mul_nonneg hq (show 0 ≤ norm2 ((x+y+z)*a-(a+b+c)*x)
      ((x+y+z)*b-(a+b+c)*y) ((x+y+z)*c-(a+b+c)*z) by
        unfold norm2
        grind)
  have h6 := squares x y z a b c
  by_cases hh : 4*Q x y z*Q a b c ≤ (B x y z a b c)^2
  · exact hh
  have := OrderedRing.mul_pos (OrderedRing.mul_pos hx hx)
      (show 0 < 4*Q x y z*Q a b c-(B x y z a b c)^2 by grind)
  grind

theorem applied (x y z i j k r s t a b u v : R)
    (hx : 0 < x+y+z) (hq : 0 ≤ Q x y z)
    (h1 : B x y z i j k = a) (h2 : B x y z r s t = b)
    (ha : 0 < a) (hb : 0 < b) (hu : Q i j k = u^2) (hv : Q r s t = v^2) :
    Q x y z*(B i j k r s t + 2*u*v) ≤ a*b := by
  have h := reverse_cauchy x y z (b*i+a*r) (b*j+a*s) (b*k+a*t) hx hq
  have hl : B x y z (b*i+a*r) (b*j+a*s) (b*k+a*t) = 2*a*b := by
    calc
      _ = b*B x y z i j k + a*B x y z r s t := by unfold B; grind only
      _ = _ := by rw [h1, h2]; grind only
  rw [hl, expansion, hu, hv] at h
  apply product a b u v (Q x y z) (B i j k r s t) ha hb hq
  grind

end Lorentz
