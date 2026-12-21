import TwoStar

/-!
Denominator clearing for the two-parameter example.
The coefficient checks on the terminal tables are separate.
-/
namespace TwoStar
open Lean.Grind Std
variable {R : Type} [CommRing R]
set_option maxHeartbeats 2000000

theorem center (x y z a b c d u t : R)
    (h : B x y z a b c + u - d = 2 * Q a b c * t) :
    d - B (x-t*a) (y-t*b) (z-t*c) a b c - u = 0 := by
  rw [affine]
  grind

theorem clearL (n q x a t u r : R) (hr : q*r = u^2) :
    2*q*(n*x) - (2*n*q*t)*a - 2*n*u^2 = 2*n*q*(x-t*a-r) := by
  rw [← hr]
  grind only

theorem clearE (n x y z a b c d u t T : R)
    (h : B x y z a b c + u - d = 2 * Q a b c * t) :
    4*Q a b c*(n*(n*T)-Q (n*x) (n*y) (n*z)) +
      (2*n*Q a b c*t-n*u)^2-(n*u)^2 =
    4*n^2*Q a b c*(T-t*d-Q (x-t*a) (y-t*b) (z-t*c)) := by
  have hd : d = B x y z a b c + u - 2*Q a b c*t := by grind
  rw [hd]
  unfold B Q
  grind only

theorem clearF (n q x y z C : R) :
    2*n*(2*n*q*x)*(2*n*q*y)*(2*n*q*z) -
      (4*n^2*q*C)*(q*(4*n^2*q*C)+Q (2*n*q*x) (2*n*q*y) (2*n*q*z)) =
    16*n^4*q^3*(x*y*z-C*(C+Q x y z)) := by
  unfold Q
  grind only

end TwoStar
