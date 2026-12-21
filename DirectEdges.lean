import Std

/-!
# Removing a third direct edge

At a constrained minimum the first derivative in the corner edge is
nonpositive and the quadratic coefficient on every fixed-sum line is
nonnegative. These inequalities are incompatible. All expressions
below are scaled to avoid division. The graph input is the contraction
formula and the three-terminal bounds from the paper.
-/

namespace DirectEdges
open Lean.Grind Std
variable {R : Type} [CommRing R]

theorem corner (u A B a b c r : R) :
    u*(a*B+A*b)-A*B-r*u^2*c =
    u^2*(a*b-r*c)-(u*a-A)*(u*b-B) := by grind only

theorem margin (x y z w b F : R) :
    (1+x+y+z+w)*(1+b+y+w) -
      ((1+x+z)*(1+y+w)+b*(1+x+y+z+w)+F) =
    (y+w)*(1+y+w)-F := by grind only

theorem contraction (L M w d : R) :
    (1+L+w)*(1+M+w)-(1+L+M+w+L*M+w*(L+M)+d) =
    w^2+w-d := by grind only

/-- Along (−s−t,s,t,0) these are the second coefficients
of AB−un and of n respectively. -/
theorem line (x y z w a b F G s t : R) :
    let u := 1+x+y+z+w
    let A := (1+x+z)*(1+y+w)+b*u+F
    let B := (1+x+y)*(1+z+w)+a*u+G
    let n₂ := (1+a+z+w)*(-s-t)*s+(1+b+y+w)*(-s-t)*t+(1+a+b+x+w)*s*t
    let U := (y+w)*(1+y+w)-F
    let V := (z+w)*(1+z+w)-G
    let Y := 1+2*(y+w)
    let Z := 1+2*(z+w)
    4*((x+z-y-w)*s*((x+y-z-w)*t)-B*s^2-A*t^2-u*n₂) =
      4*V*s^2+4*U*t^2+2*(2*Y*Z-4*w*u)*s*t := by
  dsimp only
  grind only

theorem mass_line (x y z w a b : R) :
    let Y := 1+2*(y+w)
    let Z := 1+2*(z+w)
    2*((1+a+z+w)*(Z-Y)*Y+(1+b+y+w)*(Z-Y)*(-Z)
       +(1+a+b+x+w)*Y*(-Z)) =
    -((1+2*a)*Y^2+(1+2*b)*Z^2+2*(x+w)*Y*Z) := by
  dsimp only
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Consequence of the one-sided derivative inequality, in doubled coordinates. -/
theorem product_bound (U V Y Z u w C : R)
    (hV : 0 ≤ V) (hY : 0 < Y) (hZ : 0 < Z)
    (hu : 4*U ≤ Y^2) (hv : 4*V ≤ Z^2)
    (hc : w^2 ≤ C) (hfirst : u^2*C ≤ U*V) :
    4*w*u ≤ Y*Z := by
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ u^2 from OrderedRing.sq_nonneg)
    (show 0 ≤ C-w^2 by grind)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ Y^2-4*U by grind) hV
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ Z^2-4*V by grind)
    (show 0 ≤ Y^2 from OrderedRing.sq_nonneg)
  have h4 := OrderedRing.mul_pos hY hZ
  apply Classical.byContradiction
  intro hn
  have h5 := OrderedRing.mul_pos (show 0 < 4*w*u-Y*Z by grind)
    (show 0 < 4*w*u+Y*Z by grind)
  grind

/-- This rules out a local minimum with all three edges present.
The term e is 4(1−r)u times the second coefficient of n. -/
theorem no_three (U V Y Z u w C e : R)
    (hV : 0 ≤ V) (hY : 0 < Y) (hZ : 0 < Z)
    (hu : 4*U+1 ≤ Y^2) (hv : 4*V+1 ≤ Z^2)
    (hc : w^2 ≤ C) (hfirst : u^2*C ≤ U*V) (he : e ≤ 0) :
    4*V*Y^2+4*U*Z^2+2*(2*Y*Z-4*w*u)*Y*(-Z)+e < 0 := by
  have h := product_bound U V Y Z u w C hV hY hZ (by grind) (by grind) hc hfirst
  have h1 := OrderedRing.mul_pos hY hY
  have h2 := OrderedRing.mul_pos hZ hZ
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ Y^2-4*U-1 by grind)
    (show 0 ≤ Z^2 from OrderedRing.sq_nonneg)
  have h4 := OrderedRing.mul_nonneg (show 0 ≤ Z^2-4*V-1 by grind)
    (show 0 ≤ Y^2 from OrderedRing.sq_nonneg)
  have h5 := OrderedRing.mul_nonneg (show 0 ≤ Y*Z-4*w*u by grind)
    (show 0 ≤ Y*Z by have := OrderedRing.mul_pos hY hZ; grind)
  have h6 : 0 < Y^2 := by rw [Semiring.pow_two]; exact h1
  grind

end DirectEdges
