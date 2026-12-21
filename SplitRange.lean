import Std

/-!
# Normalizing the attachment fractions in a vertex split

We use the radial and reflection identities, writing x=M u and
z−u=(1−c)(z−x*), where m=c M. The quantities l and h are the
linear form evaluated at u and z−u. This step uses no division.
-/
namespace SplitRange
open Lean.Grind Std
variable {R : Type} [CommRing R]

theorem interval_identity (M c l h f g k : R)
    (hf : f = M^2 * g + M*(1-M)*l)
    (hg : g = (1-c)^2 * k + c*h) :
    f = (M-M*c)^2*k + (1-M)*(M*l) + (M*c)*(M*h) := by
  rw [hf,hg]
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem interval_lower (M c l h f g k : R)
    (hf : f = M^2 * g + M*(1-M)*l)
    (hg : g = (1-c)^2 * k + c*h)
    (hM : 0 ≤ M) (hM' : M ≤ 1) (hc : 0 ≤ c)
    (hl : 0 ≤ l) (hh : 0 ≤ h) :
    (M-M*c)^2*k ≤ f := by
  rw [interval_identity M c l h f g k hf hg]
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-M by grind) (OrderedRing.mul_nonneg hM hl)
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hM hc) (OrderedRing.mul_nonneg hM hh)
  grind

theorem normalized_failure (M c l h f g k : R)
    (hf : f = M^2 * g + M*(1-M)*l)
    (hg : g = (1-c)^2 * k + c*h)
    (hM : 0 ≤ M) (hM' : M ≤ 1) (hc : 0 ≤ c)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (bad : f < 0) :
    k < 0 := by
  have bound := interval_lower M c l h f g k hf hg hM hM' hc hl hh
  apply Classical.byContradiction
  intro notbad
  have := OrderedRing.mul_nonneg (show 0 ≤ (M-M*c)^2 from OrderedRing.sq_nonneg)
    (show 0 ≤ k by grind)
  grind
end SplitRange
