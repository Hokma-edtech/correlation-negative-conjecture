import Std

/-!
# The scalar determinant obstruction on a K₄ subdivision

The three spoke parameters are a,b,c, the other three contribute
x,y,z (the positive excesses of their inverse squares over 1).
The alternating-product calculation with skew matrices is on paper.
-/

namespace CliffordVolume

open Lean.Grind Std
variable {R : Type} [CommRing R]

def base (a b c : R) := 1-a^2*b^2-b^2*c^2-c^2*a^2+2*a^2*b^2*c^2

def volume (a b c x y z : R) :=
  let f := 1-a^2*b^2+x
  let g := 1-b^2*c^2+y
  let h := 1-c^2*a^2+z
  let i := -(a*c*(1-b^2))
  let j := -(b*a*(1-c^2))
  let k := -(c*b*(1-a^2))
  f*g*h + 2*i*j*k - f*j^2 - g*k^2 - h*i^2

theorem outer_cycle (a b c : R) :
    (a*b)*(b*c)*(c*a)+(a*b)^2*(1-c^2)+(b*c)^2*(1-a^2)+(c*a)^2*(1-b^2)
      +base a b c = 1 := by
  unfold base
  grind only

theorem volume_identity (a b c x y z : R) :
    volume a b c x y z - (base a b c)^2 =
      (x+y+z)*base a b c + x*y*(1-c^2*a^2) + y*z*(1-a^2*b^2) +
        z*x*(1-b^2*c^2) + x*y*z := by
  unfold volume base
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem pair (a b : R) (ha : a^2 < 1) (hb : b^2 < 1) : 0 < 1-a^2*b^2 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ a^2 from OrderedRing.sq_nonneg)
    (show 0 ≤ 1-b^2 by grind)
  grind

theorem strict (a b c x y z : R) (ha : a^2 < 1) (hb : b^2 < 1) (hc : c^2 < 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (base a b c)^2 < volume a b c x y z := by
  have hab := OrderedRing.mul_pos (show 0 < 1-a^2 by grind) (show 0 < 1-b^2 by grind)
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ a^2 from OrderedRing.sq_nonneg)
    (show 0 ≤ 1-b^2 by grind)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ b^2 from OrderedRing.sq_nonneg)
    (show 0 ≤ 1-a^2 by grind)
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ a^2+b^2-2*a^2*b^2 by grind)
    (show 0 ≤ 1-c^2 by grind)
  have ht : 0 < base a b c := by unfold base; grind
  have ht' := OrderedRing.mul_pos (show 0 < x+y+z by grind) ht
  have h4 := OrderedRing.mul_pos (OrderedRing.mul_pos hx hy) (pair c a hc ha)
  have h5 := OrderedRing.mul_pos (OrderedRing.mul_pos hy hz) (pair a b ha hb)
  have h6 := OrderedRing.mul_pos (OrderedRing.mul_pos hz hx) (pair b c hb hc)
  have h7 := OrderedRing.mul_pos (OrderedRing.mul_pos hx hy) hz
  have hv := volume_identity a b c x y z
  grind

end CliffordVolume
