import Std

/-!
# Compression along three common vertices

The article supplies the admissible two-dimensional region and the
graph realization of its boundary. These lemmas verify the affine
replacement and the comparisons on lines, including the infinite ray.
-/
namespace InterfaceMove
open Lean.Grind Std
variable {R : Type} [CommRing R]

def table (a b c e f x y z d : R) : R :=
  a+b*x+c*y+e*z+f*(x*y+x*z+y*z+d)

theorem affine (a b c e f x y z d r s t : R) :
    table a b c e f (x+t*r) y z (d+t*s) =
    table a b c e f x y z d+t*((b+f*(y+z))*r+f*s) := by
  unfold table
  grind only

theorem level (n a nx nd ax ad t : R) :
    let r := nd*a-ad*n
    let s := ax*n-nx*a
    (n+t*(nx*r+nd*s))*a = (a+t*(ax*r+ad*s))*n := by
  dsimp
  grind only

theorem difference (u b p q s t : R) :
    (u+t*p)*(b+s*q)-(u+s*p)*(b+t*q) = (t-s)*(p*b-q*u) := by
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem endpoint (u b p q s t : R) (hs : s ≤ 0) (ht : 0 ≤ t) :
    u*(b+s*q) ≤ (u+s*p)*b ∨ u*(b+t*q) ≤ (u+t*p)*b := by
  by_cases hp : 0 ≤ p*b-q*u
  · have := OrderedRing.mul_nonneg ht hp
    right
    grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ -s by grind)
      (show 0 ≤ q*u-p*b by grind)
    left
    grind

theorem compare (n a u b N A U B : R)
    (hA : 0 < A) (hn : 0 ≤ n)
    (he : N*a = n*A) (hu : u*B ≤ U*b) :
    n*u*(A*B) ≤ N*U*(a*b) := by
  have h := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hn
    (show 0 ≤ A by grind)) (show 0 ≤ U*b-u*B by grind)
  have h1 : N*U*(a*b) = n*A*U*b := by
    rw [show N*U*(a*b) = N*a*U*b by grind only,he]
  grind

theorem better_limit (n a u b p q r s : R)
    (hn : 0 < n) (hq : 0 < q) (he : p*a=q*n) (hu : s*u < r*b) :
    n*u*(q*s) < p*r*(a*b) := by
  have h := OrderedRing.mul_pos (OrderedRing.mul_pos hn hq)
    (show 0 < r*b-s*u by grind)
  rw [show p*r*(a*b) = p*a*r*b by grind only,he]
  grind

end InterfaceMove
