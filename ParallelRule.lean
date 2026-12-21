import Std

/-!
# Precision on differences of parallel labels
The split identities and conversion to the forest Rayleigh difference
are written with denominators cleared.
-/
namespace ForestParallel
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- The sum and difference coordinates diagonalize a split label. -/
theorem split_variance (a b z t : R) (h : a+b=1) :
    a*z^2+b*t^2=(a*z+b*t)^2+a*b*(z-t)^2 := by
  have := congrArg (fun q => q*(a*z^2+b*t^2)) h
  grind only

theorem split_dual (a b z d x y : R) :
    (z+b*d)*x+(z-a*d)*y=z*(x+y)+d*(b*x-a*y) := by
  grind only

theorem split_diagonal (a b x y : R) (h : a+b=1) :
    b*x^2+a*y^2-a*b*(x+y)^2=(b*x-a*y)^2 := by
  have := congrArg (fun q => q*(b*x^2+a*y^2)) h
  grind only

/-- With k and l the reciprocal inclusion probabilities, d is the
increment of the precision form on the difference of parallel labels. -/
theorem parallel_identity (w A B U N a b k l d : R)
    (hk : w*A*k=N+w*A) (hl : w*U*l=B+w*U)
    (hd : 2*a*b*d=l-k) :
    2*w*A*U*a*b*d=A*B-N*U := by
  have := congrArg (fun q => q*U) hk
  have := congrArg (fun q => q*A) hl
  have := congrArg (fun q => q*(w*A*U)) hd
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem parallel_iff (w A B U N a b k l d : R)
    (hk : w*A*k=N+w*A) (hl : w*U*l=B+w*U)
    (hd : 2*a*b*d=l-k) (hp : 0 < 2*w*A*U*a*b) :
    0 ≤ d ↔ 0 ≤ A*B-N*U := by
  rw [← parallel_identity w A B U N a b k l d hk hl hd]
  constructor
  · exact OrderedRing.mul_nonneg (show 0 ≤ 2*w*A*U*a*b by grind)
  · intro he
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_lt_mul_of_pos_left (show d < 0 by grind) hp
    grind

end ForestParallel
