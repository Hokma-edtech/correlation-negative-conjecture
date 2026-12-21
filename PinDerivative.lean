import Std

/-! Polynomial identities for eliminating one terminal of a centered cubic.
The first identity clears the factor g in the two by two determinant.
The last identities concern the finite differences in the pin activity. -/
namespace ForestPinDerivative
open Lean.Grind Std
variable {R : Type} [CommRing R]

def det2 (x y z : R) := x*z-y^2

def cubic (g p q x y z a c d l m n k : R) :=
  g*det2 x y z-p^2*z-q^2*x+2*p*q*y-g*a+2*(c*p+d*q)-l*x-2*m*y-n*z+k

def corr (p q l m n : R) := det2 l m n+l*p^2+2*m*p*q+n*q^2

theorem center (g p q x y z a c d l m n k : R) :
    g*cubic g p q x y z a c d l m n k =
      det2 (g*x-p^2-n) (g*y-p*q+m) (g*z-q^2-l) -
        (a*g^2-(k+2*(c*p+d*q))*g+corr p q l m n) := by
  unfold cubic corr det2
  grind only

theorem pin_difference (a c b g h : R) :
    g^2*(a*h^2-c*h+b)-h^2*(a*g^2-c*g+b) =
      (h-g)*(c*g*h-b*(h+g)) := by
  grind only

theorem gap (b c g h : R) :
    c*g*h-b*(h+g) = (c-2*b)*g*h + b*((g-1)*h+(h-1)*g) := by
  grind only

theorem invariant (A B C E v t : R) :
    B*(C+t*E)-(A+t*B)*E-v^2 = B*C-A*E-v^2 := by
  grind only

end ForestPinDerivative
