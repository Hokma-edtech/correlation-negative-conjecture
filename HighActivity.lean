import Std

/-!
# From a leading Rayleigh coefficient to negative covariance

Coefficients are in ascending order in t, the reciprocal of the common
activity scale. The transmission argument in the paper supplies the
leading sign. This file allows a tail of arbitrary length and arbitrary
signs and gives a threshold in terms of its negative entries.
-/
namespace HighActivity
open Lean.Grind Std

variable {K : Type} [Field K]

def eval (t : K) : List K → K
  | [] => 0
  | a :: cs => a + t * eval t cs

theorem leading_zeros (t : K) (k : Nat) (cs : List K) :
    eval t (List.replicate k 0 ++ cs) = t^k * eval t cs := by
  induction k with
  | zero => rw [List.replicate_zero, List.nil_append, Semiring.pow_zero]; grind
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, eval, ih, Semiring.pow_succ]
    grind only

/-- Identity after multiplying the covariance by the partition function squared.
The two differentiated weights are x and y, with F, A, B and C standing
for the partition function, the two first derivatives and the mixed one. -/
theorem covariance_identity (x y F A B C : K) (hF : F ≠ 0) :
    ((x*y*C)/F - (x*A/F)*(y*B/F))*F^2 = -(x*y)*(A*B-F*C) := by
  have h1 : (x*y*C)/F*F = x*y*C := Field.div_mul_cancel hF
  have h2 : x*A/F*F = x*A := Field.div_mul_cancel hF
  have h3 : y*B/F*F = y*B := Field.div_mul_cancel hF
  have eq : ((x*y*C)/F - (x*A/F)*(y*B/F))*F^2 =
      ((x*y*C)/F*F)*F - (x*A/F*F)*(y*B/F*F) := by grind only
  rw [eq,h1,h2,h3]
  grind only

variable [LE K] [LT K] [IsLinearOrder K] [OrderedRing K]

theorem positive_power (t : K) (ht : 0 < t) (k : Nat) : 0 < t^k := by
  induction k with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | succ k ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_pos ih ht

variable [LawfulOrderLT K]

theorem strict_covariance (x y F A B C : K)
    (hx : 0 < x) (hy : 0 < y) (hF : 0 < F) (h : 0 < A*B-F*C) :
    (x*y*C)/F < (x*A/F)*(y*B/F) := by
  have eq := covariance_identity x y F A B C (by grind)
  have hp := OrderedRing.mul_pos (OrderedRing.mul_pos hx hy) h
  by_cases goal : (x*y*C)/F < (x*A/F)*(y*B/F)
  · exact goal
  · have := OrderedRing.mul_nonneg
      (show 0 ≤ (x*y*C)/F - (x*A/F)*(y*B/F) by grind)
      (show 0 ≤ F^2 from OrderedRing.sq_nonneg)
    grind

variable [DecidableLE K]

/-- Sum of the magnitudes of the negative coefficients. -/
def loss : List K → K
  | [] => 0
  | a :: cs => (if a ≤ 0 then -a else 0) + loss cs

theorem loss_nonneg (cs : List K) : 0 ≤ loss cs := by
  induction cs with
  | nil => rw [loss]; grind
  | cons a cs ih => rw [loss]; split <;> grind

theorem tail_bound (t : K) (ht : 0 ≤ t) (h1 : t ≤ 1) (cs : List K) :
    -loss cs ≤ eval t cs := by
  induction cs with
  | nil => rw [eval,loss]; grind
  | cons a cs ih =>
    have h2 := OrderedRing.mul_nonneg ht (show 0 ≤ eval t cs + loss cs by grind)
    have h3 := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (loss_nonneg cs)
    rw [eval,loss]
    split <;> grind

theorem radius (a : K) (ha : 0 < a) (cs : List K) :
    0 < a / (a + loss cs) ∧ a / (a + loss cs) ≤ 1 := by
  have h0 := loss_nonneg cs
  have hd : 0 < a+loss cs := by grind
  let r := a/(a+loss cs)
  have e : r*(a+loss cs)=a := Field.div_mul_cancel (by grind)
  change 0 < r ∧ r ≤ 1
  constructor
  · by_cases h : 0 < r
    · exact h
    · have := OrderedRing.mul_nonneg (show 0 ≤ -r by grind) (show 0 ≤ a+loss cs by grind)
      grind
  · by_cases h : r ≤ 1
    · exact h
    · have := OrderedRing.mul_pos (show 0 < r-1 by grind) hd
      grind

theorem positive_near_zero (k : Nat) (a : K) (cs : List K)
    (ha : 0 < a) (t : K) (ht : 0 < t) (hr : t < a/(a+loss cs)) :
    0 < eval t (List.replicate k 0 ++ a :: cs) := by
  have h1 := (radius a ha cs).2
  have hc := loss_nonneg cs
  have hd : 0 < a+loss cs := by grind
  have eq : a/(a+loss cs)*(a+loss cs)=a := Field.div_mul_cancel (by grind)
  have h2 := OrderedRing.mul_lt_mul_of_pos_right hr hd
  have h3 := tail_bound t (by grind) (by grind) cs
  have h4 := OrderedRing.mul_nonneg (show 0 ≤ t by grind)
    (show 0 ≤ eval t cs + loss cs by grind)
  have h5 := OrderedRing.mul_pos ht ha
  rw [leading_zeros, eval]
  exact OrderedRing.mul_pos (positive_power t ht k) (by grind)

theorem reciprocal (a : K) (ha : 0 < a) (cs : List K) (r : K)
    (hr : 1 + loss cs / a < r) : 0 < 1/r ∧ 1/r < a/(a+loss cs) := by
  have hc := loss_nonneg cs
  have hd : 0 < a+loss cs := by grind
  have hm : loss cs/a*a = loss cs := Field.div_mul_cancel (by grind)
  have hp := OrderedRing.mul_lt_mul_of_pos_right hr ha
  have hq : 0 < r := by
    by_cases h : 0 < r
    · exact h
    · have := OrderedRing.mul_nonneg (show 0 ≤ -r by grind) (show 0 ≤ a by grind)
      grind
  have eq : 1/r*r = 1 := Field.div_mul_cancel (by grind)
  have ht : 0 < 1/r := by
    by_cases h : 0 < 1/r
    · exact h
    · have := OrderedRing.mul_nonneg (show 0 ≤ -(1/r) by grind) (show 0 ≤ r by grind)
      grind
  have h2 : a+loss cs < r*a := by grind
  have h3 := OrderedRing.mul_lt_mul_of_pos_left h2 ht
  have h4 : 1/r*(r*a) = a := by
    rw [←Semiring.mul_assoc, eq]
    grind
  have h5 : a/(a+loss cs)*(a+loss cs) = a := Field.div_mul_cancel (by grind)
  refine ⟨ht, ?_⟩
  by_cases h : 1/r < a/(a+loss cs)
  · exact h
  · have := OrderedRing.mul_nonneg (show 0 ≤ 1/r-a/(a+loss cs) by grind)
      (show 0 ≤ a+loss cs by grind)
    grind

/-- The graph input is the coefficient list for F_e F_f − F F_ef,
where F is the forest polynomial with weight t^(components − 1)
and the derivatives are in the base activities x and y.
The resulting probabilities are those at common activity scale r. -/
theorem high_activity (k : Nat) (a : K) (cs : List K) (x y r F A B C : K)
    (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (hF : 0 < F)
    (hr : 1 + loss cs/a < r)
    (hpoly : A*B-F*C = eval (1/r) (List.replicate k 0 ++ a :: cs)) :
    (x*y*C)/F < (x*A/F)*(y*B/F) := by
  obtain ⟨ht,hl⟩ := reciprocal a ha cs r hr
  apply strict_covariance x y F A B C hx hy hF
  rw [hpoly]
  exact positive_near_zero k a cs ha _ ht hl

/-- Specialization to the four masses classified by the presence of the
marked edges. The factors x and y are omitted from the masses U, V and W.
They enter the probabilities but cancel out of the Rayleigh difference. -/
theorem four_masses (k : Nat) (a : K) (cs : List K) (x y r Z U V W : K)
    (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (hZ : 0 < Z) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hr : 1 + loss cs/a < r)
    (hpoly : U*V-Z*W = eval (1/r) (List.replicate k 0 ++ a :: cs)) :
    let F := Z + x*U + y*V + x*y*W
    (x*y*W)/F < (x*(U+y*W)/F)*(y*(V+x*W)/F) := by
  intro F
  have hF : 0 < F := by
    have hu := OrderedRing.mul_nonneg (show 0 ≤ x by grind) hU
    have hv := OrderedRing.mul_nonneg (show 0 ≤ y by grind) hV
    have hw := OrderedRing.mul_nonneg (show 0 ≤ x*y by
      have := OrderedRing.mul_pos hx hy
      grind) hW
    unfold F
    grind
  apply high_activity k a cs x y r F (U+y*W) (V+x*W) W ha hx hy hF hr
  rw [← hpoly]
  unfold F
  grind only

end HighActivity
