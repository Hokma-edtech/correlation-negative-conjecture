import Std

/-!
The conditional interval and the choice of an interior pair for opposite
voltages. Here J denotes the ratio J/b in the manuscript. The inputs
A, B and I are the two conditional moments and the summed contact share.
-/
namespace OppositeLink
open Lean.Grind Std
set_option maxHeartbeats 1600000
variable {R : Type} [CommRing R] [LE R] [LT R]
  [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem cancel {x y : R} (hx : 0 < x) (h : 0 ≤ x*y) : 0 ≤ y := by
  apply Classical.byContradiction
  intro hy
  have := OrderedRing.mul_pos hx (show 0 < -y by grind)
  grind

theorem choice (s a y z : R) (hs : 0 < s) (ha : 0 < a)
    (hc : y+z ≤ 4) : s*y ≤ s+a ∨ a*z ≤ a+s := by
  by_cases hy : s*y ≤ s+a
  · exact Or.inl hy
  right
  have := OrderedRing.mul_pos ha (show 0 < s*y-(s+a) by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ a*s by
    have := OrderedRing.mul_pos ha hs
    grind) (show 0 ≤ 4-(y+z) by grind)
  have : 0 ≤ (s-a)^2 := OrderedRing.sq_nonneg
  have h : 0 ≤ a+s-a*z := by
    apply cancel hs
    grind
  grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem share (s a r X Y Z : R) :
    (1+s)*Y-(1-a)*((1+r)*X+(1+s)*Y-a*Z) =
    a*((1+r)*X+(1+s)*Y+(1-a)*Z)-(1+r)*X := by grind only

theorem sum_bound (s a r w k u v X J b : R)
    (hr : 0 ≤ r) (hx : 0 ≤ X)
    (hk : a*u+(s+a)*w ≤ (1-a)*k)
    (he : (1+s)*J-(1-a)*b =
      (s+a)*w-(1-a)*(1+k)+a*(u-v)-(1+r)*X) :
    (1+s)*J ≤ (1-a)*b-(1-a)-a*v := by
  have := OrderedRing.mul_nonneg hr hx
  grind

theorem upper (s a r A B J v : R) (hs : 0 ≤ s) (ha : 0 < a)
    (hr : s ≤ r) (hv : (r+a)*v ≤ 4*r)
    (hj : 0 ≤ J) (hu : J ≤ 1) (hA : J ≤ A) (hB : (1-v)*J ≤ B) :
    1+s-s*A-a*B ≤ 1+r := by
  have h : 0 ≤ r-a*(v-1) := by
    apply cancel (show 0 < r+a by grind)
    have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ 4*r-(r+a)*v by grind)
    have : 0 ≤ (r-a)^2 := OrderedRing.sq_nonneg
    grind
  have := OrderedRing.mul_nonneg h hj
  have := OrderedRing.mul_nonneg hs (show 0 ≤ A-J by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ B-(1-v)*J by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ r-s by grind) (show 0 ≤ 1-J by grind)
  grind

theorem lower (s a A B J I : R) (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hj : (1+s)*J ≤ 1-a) (hA : A ≤ I+J) (hB : B ≤ J)
    (hI : (1+s)*I ≤ 3 ∨ s*I ≤ s+a) :
    0 ≤ 1+s-s*A-a*B := by
  have h0 : 0 < (1:R) := OrderedRing.zero_lt_one
  have h1 : 0 < 1+s := by grind
  apply cancel h1
  have := OrderedRing.mul_nonneg (show 0 ≤ s+a by grind) (show 0 ≤ 1-a-(1+s)*J by grind)
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0 ≤ 1+s by grind) hs)
    (show 0 ≤ I+J-A by grind)
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0 ≤ 1+s by grind) ha)
    (show 0 ≤ J-B by grind)
  rcases hI with h | h
  · have := OrderedRing.mul_nonneg hs (show 0 ≤ 3-(1+s)*I by grind)
    have : 0 ≤ (2*(s-1)+a)^2 := OrderedRing.sq_nonneg
    have : 0 ≤ a^2 := OrderedRing.sq_nonneg
    grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ 1+s by grind) (show 0 ≤ s+a-s*I by grind)
    have : 0 ≤ (1-a)^2 := OrderedRing.sq_nonneg
    grind

end OppositeLink
