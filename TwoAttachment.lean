import Std

namespace TwoAttachment

open Lean.Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
    [OrderedRing R]

/-- Choose the first effective weight on the boundary of the
three-terminal inequality. -/
theorem choose_weight (x y h d : R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 ≤ h) (hd : 0 < d)
    (hs : d^2+d*(x*y+x*h+y*h) ≤ x*y*h) :
    ∃ u : R, 0 < u ∧ u ≤ x ∧ d^2+d*(u*y+u*h+y*h) = u*y*h := by
  let D := y*h-d*(y+h)
  let N := d*(y*h+d)
  have hyh := OrderedRing.mul_nonneg hy hh
  have hN : 0 < N := OrderedRing.mul_pos hd (by grind)
  have hbound : N ≤ x*D := by unfold N D; grind
  have hD : 0 < D := by
    by_cases bad : D ≤ 0
    · have := OrderedRing.mul_nonneg hx (show 0 ≤ -D by grind)
      grind
    · grind
  let u := N/D
  have he : u*D = N := Field.div_mul_cancel (by grind)
  refine ⟨u, ?_, ?_, ?_⟩
  · by_cases bad : u ≤ 0
    · have := OrderedRing.mul_nonneg (show 0 ≤ -u by grind) (show 0 ≤ D by grind)
      grind
    · grind
  · by_cases bad : x < u
    · have := OrderedRing.mul_lt_mul_of_pos_right bad hD
      grind
    · grind
  · unfold D N at he
    grind only

/-- The chosen arms realize the single pairs and the defect.
The last identity adds the remaining direct edge weight. -/
theorem realization (x u y h d A B C S : R) (hd : 0 < d)
    (ht : d^2+d*(u*y+u*h+y*h) = u*y*h)
    (ha : d*A = u*y) (hb : d*B = u*h) (hc : d*C = y*h)
    (hs : S = 1+A+B+C) :
    d^2*S = u*y*h ∧ A*B = u*S ∧ A*C = y*S ∧ B*C = h*S ∧
    A*B*C = d*S^2 ∧
    u*y+u*h+y*h+d+(x-u)*(y+h) = x*y+x*h+y*h+d := by
  have cancel : ∀ a b c : R, 0 < c → c*a = c*b → a = b := by
    intro a b c hp he
    by_cases lt : a < b
    · have := OrderedRing.mul_lt_mul_of_pos_left lt hp
      grind
    by_cases gt : b < a
    · have := OrderedRing.mul_lt_mul_of_pos_left gt hp
      grind
    grind
  have hd2 : 0 < d^2 := by have := OrderedRing.mul_pos hd hd; grind
  have hS : d^2*S = u*y*h := by grind only
  have hAB : A*B = u*S := by
    have : d^2*(A*B) = d^2*(u*S) := by grind only
    exact cancel _ _ _ hd2 this
  have hAC : A*C = y*S := by
    have : d^2*(A*C) = d^2*(y*S) := by grind only
    exact cancel _ _ _ hd2 this
  have hBC : B*C = h*S := by
    have : d^2*(B*C) = d^2*(h*S) := by grind only
    exact cancel _ _ _ hd2 this
  have hABC : A*B*C = d*S^2 := by
    have : d*(A*B*C) = d*(d*S^2) := by grind only
    exact cancel _ _ _ hd this
  exact ⟨hS,hAB,hAC,hBC,hABC,by grind only⟩

end TwoAttachment
