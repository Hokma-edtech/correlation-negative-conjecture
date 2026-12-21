import TerminalEnergy

/-!
# Two poles compressed to one terminal on a piece

The quadratic term and all exterior contributions cancel in the difference.
The inputs d are negatives of diagonal connection derivatives. The graph
argument establishing the required signs is separate.
-/

namespace RatioCompression

open Lean.Grind Std TerminalEnergy

variable {R I : Type} [Field R]

theorem energy_identity (U : List I) (m d : I → R) (base t : R) :
    base + sum U (fun u => d u * (t * m u)) =
    base + sum U (fun u => d u * (t^2 * m u)) +
      t*(1-t)*sum U (fun u => m u*d u) := by
  rw [← sum_mul]
  have h : ∀ u, d u * (t * m u) =
      d u * (t^2 * m u) + t*(1-t)*(m u*d u) := by
    intro u
    grind only
  simp only [h, sum_add]
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem energy_sign (U : List I) (m d : I → R) (base t : R)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hm : ∀ u ∈ U, 0 ≤ m u)
    (hd : 0 < t → t < 1 → ∀ u ∈ U, 0 < m u → 0 ≤ d u)
    (hc : 0 ≤ base + sum U (fun u => d u * (t^2 * m u))) :
    0 ≤ base + sum U (fun u => d u * (t * m u)) := by
  rw [energy_identity]
  by_cases h : 0 < t ∧ t < 1
  · have hp : 0 ≤ sum U (fun u => m u * d u) := by
      apply sum_nonneg
      intro u hu
      have hmu := hm u hu
      by_cases hp : 0 < m u
      · exact OrderedRing.mul_nonneg hmu (hd h.1 h.2 u hu hp)
      · have he : m u = 0 := by grind
        rw [he]
        grind
    have hprod := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ht (show 0 ≤ 1-t by grind)) hp
    grind
  · have hzero : t = 0 ∨ t = 1 := by grind
    rcases hzero with hzero | hzero <;> rw [hzero] <;> grind

end RatioCompression
