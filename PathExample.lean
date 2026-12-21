import Std

namespace TerminalEnergy

open Lean.Grind Std

variable {R : Type} [CommRing R]

/-- Sum the contributions of the four subsets in order {}, {01}, {12},
and {01,12}. Each row has the total mass or a connection numerator,
where the component factor of the joined pair is omitted. -/
theorem path_masses (s A B C : R) :
    A^3 + s*A*B + A*B + s*C = A*(A^2+B)+s*(A*B+C) ∧
    0+s*A+0+s = s*(A+1) ∧
    0+0+0+s = s ∧
    0+0+A+s = A+s := by grind only

/-- A path of two edges already has a negative cubic coefficient for
the interior form after clearing the common denominator. Here l, l', and
l'' denote the three off-diagonal derivative numerators. -/
theorem path_identity (t s A B C rho dr l l' l'' : R)
    (ha : A = 1+t) (hb : B = 1+2*t) (hc : C = 1+3*t)
    (hd : dr = A*B+C) (hr : rho = A*(A^2+B)+s*dr)
    (h1 : l = (A+1)*rho-s*(A+1)*dr)
    (h2 : l' = rho-s*dr)
    (h3 : l'' = rho-(A+s)*dr) :
    l = A*(A^2+B)*(A+1) ∧
    l' = A*(A^2+B) ∧
    l'' = -(t*(1+t)*(2+t)) ∧
    l+l'' = 4+12*t+13*t^2+6*t^3+t^4 ∧
    l+16*l'+25*l'' = 36+60*t+21*t^2-2*t^3+t^4 ∧
    36+60*t+21*t^2-2*t^3+t^4 = 36+60*t+20*t^2+t^2*(t-1)^2 := by
  rw [h1,h2,h3,hr,hd,ha,hb,hc]
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- For positive common marks the off-diagonal derivative is negative.
The cubic matrix coefficient takes both signs on the displayed vectors.
The value of the full polynomial on the first vector stays positive. -/
theorem path_signs (t : R) (ht : 0 < t) :
    -(t*(1+t)*(2+t)) < 0 ∧ (-2 : R) < 0 ∧ (0 : R) < 6 ∧
    0 < 36+60*t+21*t^2-2*t^3+t^4 := by
  have h1 := OrderedRing.mul_pos
    (OrderedRing.mul_pos ht (show 0 < 1+t by grind)) (show 0 < 2+t by grind)
  have h2 : 0 ≤ t^2 := OrderedRing.sq_nonneg
  have h3 := OrderedRing.mul_nonneg h2 (show 0 ≤ (t-1)^2 from OrderedRing.sq_nonneg)
  have eq : 36+60*t+21*t^2-2*t^3+t^4 = 36+60*t+20*t^2+t^2*(t-1)^2 := by grind only
  rw [eq]
  grind

end TerminalEnergy
