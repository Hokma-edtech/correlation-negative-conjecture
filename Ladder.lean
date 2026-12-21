import Std

/-!
# Scalar identities for the two-layer tree

All equalities are over a commutative ring, with denominators cleared.
In the parallel reduction, a,b,c are the original, detour and new
parameters. A,B,C are their respective coupling magnitudes.
The matrix projection argument and graph induction are in the paper.
-/

namespace ForestLadder

open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- Eliminating the internal vertex of a two-edge path.
The identities clear the pivot, the new off-diagonal entry and
the diagonal correction at the first vertex, in this order. -/
theorem series (a b A B : R) (ha : A*(1-a^2) = a) (hb : B*(1-b^2) = b) :
    (1-a^2)*(1-b^2) + a^2*(1-b^2) + b^2*(1-a^2) = 1-(a*b)^2 ∧
    A*B*(1-a^2)*(1-b^2) = a*b ∧
    a^2*(1-a^2*b^2)-a^2*(1-b^2) = (a*b)^2*(1-a^2) := by
  grind only

/-- Norm of the merged vector, projections of the old vectors
onto its line, and preserved covariance with any other column. -/
theorem parallel (a b c A B C u : R)
    (ha : A = a*(1+a*A)) (hb : B = b*(1+b*B))
    (hc : C = c*(1+c*C)) (hw : c*C = a*A+b*B) :
    C^2 = A^2+B^2+2*A*B*a*b ∧
    c*(A+B*a*b) = a*C ∧ c*(B+A*a*b) = b*C ∧
    A*(a*u)+B*(b*u) = C*(c*u) := by
  have h1 : A^2 = (a*A)*(1+a*A) := by
    have := congrArg (fun t => t*A) ha
    grind only
  have h2 : B^2 = (b*B)*(1+b*B) := by
    have := congrArg (fun t => t*B) hb
    grind only
  have h3 : C^2 = (c*C)*(1+c*C) := by
    have := congrArg (fun t => t*C) hc
    grind only
  grind only

/-- The two coefficients from removing an endpoint column.
Here r is the product of the first rung and the lower rail parameter. -/
theorem endpoint (a r : R) :
    a*(1-r^2)+r*(1-a^2)*(a*r) = a*(1-(a*r)^2) ∧
    a*(1-r^2)*(a*r)+r*(1-a^2) = r*(1-(a*r)^2) := by
  grind only

/-- All four prefixes after tracing against the retained algebra.
The factors t and z are the parameters of the original rung
and the detour. X is the parameter of the remaining path. -/
theorem prefixes (p q z a r t X : R) (ha : p+q*z = a) (hr : p*z+q = r) :
    p*X+q*(z*X) = a*X ∧
    p*(t*X)+q*(z*t*X) = a*t*X ∧
    p*(z*X)+q*X = r*X ∧
    p*(z*t*X)+q*(t*X) = r*t*X := by
  grind only

end ForestLadder
