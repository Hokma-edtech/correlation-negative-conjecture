import Std

/-!
# Removing one of two incident direct cross edges

Algebra of the three-terminal energy argument over a linearly ordered
commutative ring. The inputs from the graph are the contraction formulas
and the attachment case of the energy inequality. The letter b below
absorbs the shift by one half. C is the excess F plus one quarter.
-/

namespace IncidentDirect
open Lean.Grind Std
variable {K : Type} [CommRing K]

/-- Quotient derivative after a contraction with mass d(1+p). -/
theorem contraction (d p dp : K) :
    d*((1+p)+d*dp)-d*(1+p) = d^2*dp := by grind only

def Q (x y V R S : K) : K := (R+S)*(x*R+y*S)-V*R*S

/-- The three derivatives of single-pair masses give the energy at
potentials (0,S,-R). -/
theorem energy (d X Y Z R S : K) :
    Q (d^2*(Y+Z)) (d^2*(X+Z)) (d^2*(X+Y)) R S =
      d^2*(X*S^2+Y*R^2+Z*(R+S)^2) := by
  unfold Q
  grind only

/-- The mixed terms in W = d A - n cancel. -/
theorem affine (d A n ax ay nx ny r s : K) :
    d*(A+ax*r+ay*s+r*s)-(n+nx*r+ny*s+d*r*s) =
      (d*A-n)+(d*ax-nx)*r+(d*ay-ny)*s := by grind only

theorem delta (d A n u V : K) :
    A*(d*u-V)-n*u = u*(d*A-n)-V*A := by grind only

def form (R S b C W V : K) : K := (R+S)*W-V*(R*S+b*(R+S)+C)

/-- Exact difference between the initial and rescaled Rayleigh forms. -/
theorem shrink (x y R S b C W V t : K) :
    t*form R S b C W V -
      form (t*R) (t*S) b C (W-(1-t)*(x*R+y*S)) V =
        (1-t)*(t*Q x y V R S+V*C) := by
  unfold form Q
  grind only

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A nonnegative attachment energy implies a nonnegative Q. -/
theorem energy_sign (d X Y Z R S : K)
    (he : 0 ≤ X*S^2+Y*R^2+Z*(R+S)^2) :
    0 ≤ Q (d^2*(Y+Z)) (d^2*(X+Z)) (d^2*(X+Y)) R S := by
  rw [energy]
  exact OrderedRing.mul_nonneg OrderedRing.sq_nonneg he

/-- Clearing the positive u, this says that Delta/u cannot increase. -/
theorem decrease (x y R S b C W V t : K)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hq : 0 ≤ Q x y V R S) :
    form (t*R) (t*S) b C (W-(1-t)*(x*R+y*S)) V ≤
      t*form R S b C W V := by
  have h1 := OrderedRing.mul_nonneg ht hq
  have h2 := OrderedRing.mul_nonneg hV hC
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind)
    (show 0 ≤ t*Q x y V R S+V*C by grind)
  have h4 := shrink x y R S b C W V t
  grind

/-- Strict decrease of AB/u under a proper rescaling. -/
theorem denominator (A B A' V t : K)
    (ht : 0 < t) (ht' : t < 1) (hV : 0 ≤ V)
    (ha : 0 < A') (hA : A' < A) (hB : 0 < B) :
    A'*(t*B-(1-t)*V) < t*(A*B) := by
  have h1 := OrderedRing.mul_pos (show 0 < A-A' by grind)
    (OrderedRing.mul_pos ht hB)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ A' by grind)
    (OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) hV)
  grind

/-- Here P = AB and H = nu, and primes denote their rescaled values.
The limiting ratio does not decrease at or above one, and increases
strictly above one. -/
theorem ratio (P H P' H' t : K) (hp : 0 < P) (hs : P' < t*P)
    (hd : P'-H' ≤ t*(P-H)) (h : P ≤ H) :
    H*P' ≤ H'*P ∧ (P < H → H*P' < H'*P) := by
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ P by grind)
    (show 0 ≤ t*(P-H)-(P'-H') by grind)
  constructor
  · have h2 := OrderedRing.mul_nonneg (show 0 ≤ H-P by grind)
      (show 0 ≤ t*P-P' by grind)
    grind
  · intro hh
    have h2 := OrderedRing.mul_pos (show 0 < H-P by grind)
      (show 0 < t*P-P' by grind)
    grind

end IncidentDirect
