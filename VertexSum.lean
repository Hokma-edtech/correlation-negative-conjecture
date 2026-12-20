import Std

/-!
# Scalar inequalities for the vertex-sum argument

The block formulas and the identification of the derivative matrices are
proved in the paper. Here the two costs are combined exactly, in homogeneous
form. All variables are rational and no division by a zero mark is used.
-/
namespace VertexSum

private theorem sq (x : Rat) : 0 ≤ x^2 := by
  rw [show x^2 = x*x from by grind]
  rcases (show 0 ≤ x ∨ x ≤ 0 from Rat.le_total) with h | h
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hm := Rat.mul_nonneg hn hn
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hm

/-- The inequality in the second block holds at all common values z.
The constant term after completion of the square pays for the jump. -/
theorem jump (t W D E c : Rat) (ht : 0 < t) (hc : t*c = 1-t)
    (h : ∀ z : Rat, 0 ≤ (1-t)*z^2 + 2*(W-t*D)*z + E)
    (hsmall : t < 1) :
    (D-W)^2 ≤ c*(E-W^2+t*D^2) := by
  have hp : 0 < 1-t := by grind
  let z := (t*D-W)/(1-t)
  have hz : z*(1-t) = t*D-W := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have hq := Rat.mul_nonneg (Rat.le_of_lt hp) (h z)
  have hid : (1-t)*((1-t)*z^2+2*(W-t*D)*z+E) =
      ((1-t)*z+(W-t*D))^2 + (1-t)*E-(W-t*D)^2 := by grind
  have hn : (1-t)*z+(W-t*D) = 0 := by grind
  have he : t*(c*(E-W^2+t*D^2)-(D-W)^2) = (1-t)*E-(W-t*D)^2 := by grind
  rw [hid, hn] at hq
  apply Rat.le_of_mul_le_mul_left _ ht
  grind

/-- The two separate mark costs dominate the single effective mark cost. -/
theorem combine (r c x z A B : Rat) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (ha : r*A = x^2) (hb : z^2 ≤ c*B) (hp : 0 < r*c) :
    (x+z)^2 ≤ (r+c)*(A+B) := by
  have ht := Rat.mul_nonneg (Rat.mul_nonneg hr (Rat.add_nonneg hr hc))
    (show 0 ≤ c*B-z^2 by grind)
  have h := Rat.add_nonneg (sq (c*x-r*z)) ht
  have hid : (r*c)*((r+c)*(A+B)-(x+z)^2) =
      (c*x-r*z)^2 + (r*(r+c))*(c*B-z^2) := by grind
  apply Rat.le_of_mul_le_mul_left _ hp
  grind

end VertexSum
