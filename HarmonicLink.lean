import Std

/-! Conditional bounds for the terminal share h.
J denotes the ratio of the sum J in the paper to the weight b. -/
namespace HarmonicLink
open Lean.Grind Std
set_option maxHeartbeats 1500000

variable {R : Type} [CommRing R] [LE R] [LT R]
  [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem cancel {x y : R} (hx : 0 < x) (h : 0 ≤ x*y) : 0 ≤ y := by
  apply Classical.byContradiction
  intro hy
  have := OrderedRing.mul_pos hx (show 0 < -y by grind)
  grind

theorem upper (s t r A B J : R) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsr : s ≤ r) (htr : t ≤ r)
    (hj : 0 ≤ J) (ha : J ≤ A) (hb : B ≤ J) (hu : J ≤ 1) :
    1+s-s*A+t*B ≤ 1+r := by
  have := OrderedRing.mul_nonneg hs (show 0 ≤ A-J by grind)
  have := OrderedRing.mul_nonneg ht (show 0 ≤ J-B by grind)
  by_cases h : s ≤ t
  · have := OrderedRing.mul_nonneg (show 0 ≤ t-s by grind) (show 0 ≤ 1-J by grind)
    grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ s-t by grind) hj
    grind

theorem lower_four (s t v J : R) (hs : 0 ≤ s) (hst : s ≤ t)
    (hv : 0 ≤ v) (h4 : (1+t)*v ≤ 4)
    (hj : 0 ≤ J) (hu : J ≤ 1) :
    0 ≤ (1+s)^2-4*s+s*(1+t)*v-(1+s)*(s-t+t*v)*J := by
  have h0 : 0 < (1:R) := OrderedRing.zero_lt_one
  have h1 : 0 ≤ 1+s := by grind
  have h2 : 0 < 1+t := by grind
  by_cases hc : 0 ≤ s-t+t*v
  · have hb : 0 ≤ (1+s)^2-4*s+s*(1+t)*v-(1+s)*(s-t+t*v) := by
      apply cancel h2
      have := OrderedRing.mul_nonneg (show 0 ≤ t-s by grind) (show 0 ≤ 4-(1+t)*v by grind)
      have := OrderedRing.mul_nonneg h1 (show 0 ≤ (1-t)^2 from OrderedRing.sq_nonneg)
      grind
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h1 hc)
      (show 0 ≤ 1-J by grind)
    grind
  · have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h1 (show 0 ≤ -(s-t+t*v) by grind)) hj
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hs (show 0 ≤ 1+t by grind)) hv
    have : 0 ≤ (s-1)^2 := OrderedRing.sq_nonneg
    grind

theorem lower_three (s t v J : R) (ht : 0 ≤ t) (hst : t ≤ s)
    (hv : 0 ≤ v) (hj : (1+s)*J ≤ 1+t) :
    0 ≤ (1+s)^2-3*s+s*(1+t)*v-(1+s)*(s-t+t*v)*J := by
  have h0 : 0 < (1:R) := OrderedRing.zero_lt_one
  have h1 := OrderedRing.mul_nonneg ht hv
  have := OrderedRing.mul_nonneg (show 0 ≤ s-t+t*v by grind)
    (show 0 ≤ 1+t-(1+s)*J by grind)
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
    (show 0 ≤ s-t by grind) (show 0 ≤ 1+t by grind)) hv
  have : 0 ≤ (2*(s-1)-t)^2 := OrderedRing.sq_nonneg
  have : 0 ≤ t^2 := OrderedRing.sq_nonneg
  grind

theorem conditional (s t r A B J I v n : R)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsr : s ≤ r) (htr : t ≤ r)
    (hv : 0 ≤ v) (hcap : (1+s)*I+(1+t)*v ≤ n) (hn : (1+t)*v ≤ n)
    (hj : 0 ≤ J) (hu : J ≤ 1)
    (ha : J ≤ A) (ha' : A ≤ I+J)
    (hb : B ≤ J) (hb' : (1-v)*J ≤ B)
    (hsize : (s ≤ t ∧ n ≤ 4) ∨ (t ≤ s ∧ n ≤ 3 ∧ (1+s)*J ≤ 1+t)) :
    0 ≤ 1+s-s*A+t*B ∧ 1+s-s*A+t*B ≤ 1+r := by
  refine ⟨?_,upper s t r A B J hs ht hsr htr hj ha hb hu⟩
  have h0 : 0 < (1:R) := OrderedRing.zero_lt_one
  have h1 : 0 < 1+s := by grind
  apply cancel h1
  have := OrderedRing.mul_nonneg hs (show 0 ≤ n-((1+s)*I+(1+t)*v) by grind)
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0 ≤ 1+s by grind) hs)
    (show 0 ≤ I+J-A by grind)
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0 ≤ 1+s by grind) ht)
    (show 0 ≤ B-(1-v)*J by grind)
  rcases hsize with ⟨hst,hn4⟩ | ⟨hst,hn3,hh⟩
  · have := lower_four s t v J hs hst hv (by grind) hj hu
    have := OrderedRing.mul_nonneg hs (show 0 ≤ 4-n by grind)
    grind
  · have := lower_three s t v J ht hst hv hh
    have := OrderedRing.mul_nonneg hs (show 0 ≤ 3-n by grind)
    grind

end HarmonicLink
