import Std

namespace IncidentPin

open Lean.Grind Std

variable {R : Type} [CommRing R]

/-- For three terminals the discrepancy of the incident two-by-two
minor is the three-terminal mass slack times the total mass. -/
theorem identity (x y h d T Z : R)
    (ht : T = x*y+h*(x+y)+d) (hz : Z = 1+x+y+h+T) :
    (1+y+h)*(1+x+h)-Z = h+h^2-d ∧
    (x+T)*(y+T)*(h+h^2-d)-(h*Z-(h+h^2-d))^2 = (x*y*h-d*T)*Z := by
  rw [hz,ht]
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The incident minor is nonnegative when the three-terminal
inequality holds. The sign statement uses the cleared quantities. -/
theorem nonneg (x y h d T Z b : R)
    (ht : T = x*y+h*(x+y)+d) (hz : Z = 1+x+y+h+T)
    (hZ : 0 ≤ Z) (hd : d*T ≤ x*y*h) :
    0 ≤ 4*b^2*((x+T)*(y+T)*(h+h^2-d)-(h*Z-(h+h^2-d))^2) := by
  rw [(identity x y h d T Z ht hz).2]
  exact OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (by grind) OrderedRing.sq_nonneg)
    (OrderedRing.mul_nonneg (by grind) hZ)

end IncidentPin
