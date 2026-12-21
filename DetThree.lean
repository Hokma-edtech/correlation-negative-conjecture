import Std

/-!
# Three-neighbour determinant criterion

These scalar identities take place after the polar decomposition and
the two eigenvalue rearrangements in the manuscript. Each real coordinate
of the three complex numbers uses the same weighted square completion.
-/

namespace DetThree
open Lean.Grind Std

variable {R : Type} [CommRing R]

/-- The real part of (exp(-i d)-exp(i d)) (x+i y) is 2 sin(d) y.
Here c and s are the cosine and sine of d, and rho is the modulus. -/
theorem turn (rho c s x y : R) :
    2*rho*((c*x+s*y)-(c*x-s*y)) = 4*rho*s*y := by
  grind only

/-- The angle differences in the rearrangement recombine into a square.
Apply the identity to the real and imaginary coordinates. -/
theorem recombine (x y z : R) :
    x^2+y^2+z^2+2*(x*y+y*z+z*x) = (x+y+z)^2 := by
  grind only

/-- Write the three real coordinates as x = a u, y = b v and z = c w.
The negative eigenvalue has modulus c = 1+a+b+t. -/
theorem completion (a b c t u v w : R) (hc : c=1+a+b+t) :
    (a*u+b*v+c*w)^2+a*u^2+b*v^2-c*w^2 =
      (a*u+b*v+c*w-w)^2+a*(u+w)^2+b*(v+w)^2+t*w^2 := by
  rw [hc]
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Nonnegative scalar lower bound for each coordinate. -/
theorem sign (a b c t u v w : R) (hc : c=1+a+b+t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    0 ≤ (a*u+b*v+c*w)^2+a*u^2+b*v^2-c*w^2 := by
  rw [completion a b c t u v w hc]
  have h0 : 0 ≤ (a*u+b*v+c*w-w)^2 := OrderedRing.sq_nonneg
  have h1 := OrderedRing.mul_nonneg ha
    (show 0 ≤ (u+w)^2 from OrderedRing.sq_nonneg)
  have h2 := OrderedRing.mul_nonneg hb
    (show 0 ≤ (v+w)^2 from OrderedRing.sq_nonneg)
  have h3 := OrderedRing.mul_nonneg ht
    (show 0 ≤ w^2 from OrderedRing.sq_nonneg)
  grind

end DetThree
