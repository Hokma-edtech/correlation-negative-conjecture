import Std

/-!
# A triangle inequality for the pole polynomial

Here s and a are the square roots of the endpoint forms at one
fixed test vector. The evaluation parameter t is the pole mark,
g is the constant term of the denominator and d is k C[z].
-/

namespace PoleTriangle

open Lean.Grind Std
variable {R : Type} [CommRing R]

theorem identity (g t a b s d : R) (hs : s^2=g^2*a^2-g*b+d) :
    g*((g+t)^2*a^2-(g+t)*b+d) =
      g*(s-t*a)^2+t*((s+g*a)^2-d) := by
  have := congrArg (fun h : R => (g+t)*h) hs
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem cancel (p q : R) (hp : 0 < p) (h : 0 ≤ p*q) : 0 ≤ q := by
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos hp (show 0 < -q by grind)
  grind

theorem suffices_for_all (g t a b s d : R)
    (hg : 0 < g) (ht : 0 ≤ t) (hs : s^2=g^2*a^2-g*b+d)
    (h : d ≤ (s+g*a)^2) :
    0 ≤ (g+t)^2*a^2-(g+t)*b+d := by
  apply cancel g _ hg
  rw [identity g t a b s d hs]
  have := OrderedRing.mul_nonneg (show 0 ≤ g by grind)
    (show 0 ≤ (s-t*a)^2 from OrderedRing.sq_nonneg)
  have := OrderedRing.mul_nonneg ht (show 0 ≤ (s+g*a)^2-d by grind)
  grind

/-- For nonzero endpoint values, the test at t a = s forces the bound. -/
theorem at_minimum (g t a b s d : R)
    (hg : 0 ≤ g) (ht : 0 < t) (hs : s^2=g^2*a^2-g*b+d)
    (he : t*a=s) (h : 0 ≤ (g+t)^2*a^2-(g+t)*b+d) :
    d ≤ (s+g*a)^2 := by
  have hp := OrderedRing.mul_nonneg hg h
  rw [identity g t a b s d hs, he] at hp
  have := cancel t ((s+g*a)^2-d) ht (by grind)
  grind

end PoleTriangle
