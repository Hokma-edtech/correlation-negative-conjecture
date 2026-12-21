import Std

/-!
# Incompatibility of the three pairs of routes

The cycle equations give the signed interchange factor z = -Q²,
where Q is the product of the three normalized mean phases.
The reordering and cancellation work in an arbitrary associative
ring. The construction of the normalized phases is in the paper.
-/

namespace ForestThreeSun
open Lean.Grind
variable {R : Type} [Ring R]

/-- The three pair interchanges and reversal force z to be the identity.
The variable D is the right inverse of the product ABC. -/
theorem reorder (A B C z D : R)
    (h₁ : C*B = z*(B*C)) (h₂ : C*A = z*(A*C)) (h₃ : B*A = z*(A*B))
    (hrev : C*B*A = A*B*C) (hs : z*B*z = B) (hu : A*B*C*D = 1) :
    z = 1 := by
  have h : z*(A*B*C) = A*B*C := by
    calc
      z*(A*B*C) = z*(A*B)*C := (Semiring.mul_assoc ..).symm
      _ = B*A*C := by rw [h₃]
      _ = z*B*z*(A*C) := by rw [hs, Semiring.mul_assoc]
      _ = z*B*(C*A) := by rw [Semiring.mul_assoc (z*B), h₂]
      _ = z*(B*C)*A := by simp only [Semiring.mul_assoc]
      _ = C*B*A := by rw [h₁]
      _ = A*B*C := hrev
  have hh := congrArg (fun t => t*D) h
  change z*(A*B*C)*D = A*B*C*D at hh
  rw [Semiring.mul_assoc z, hu, Semiring.mul_one] at hh
  exact hh

/-- If z = -Q² is the identity, then Q has zero symmetric part.
P is the transpose of the orthogonal matrix Q. -/
theorem zero_symmetric_part (Q P : R) (hi : Q*P = 1) (hz : -(Q*Q) = 1) :
    Q+P = 0 := by
  have h := congrArg (fun t => t*P) hz
  change -(Q*Q)*P = 1*P at h
  rw [Ring.neg_mul, Semiring.mul_assoc, hi, Semiring.mul_one, Semiring.one_mul] at h
  rw [← h]
  grind

private theorem flip (Q P A : R) (hi : Q*P = 1) (h : A*Q = P*A) :
    A*P = Q*A := by
  calc
    A*P = (Q*P)*A*P := by rw [hi, Semiring.one_mul]
    _ = Q*(P*A)*P := by rw [Semiring.mul_assoc Q P]
    _ = Q*(A*Q)*P := by rw [h]
    _ = Q*A := by simp only [Semiring.mul_assoc, hi, Semiring.mul_one]

private theorem commute (Q P A B : R) (hi : Q*P = 1)
    (ha : A*Q = P*A) (hb : B*Q = P*B) : A*B*Q = Q*(A*B) := by
  rw [Semiring.mul_assoc A, hb, ← Semiring.mul_assoc A, flip Q P A hi ha,
      Semiring.mul_assoc]

private theorem exchange (Q P A B : R) (hi : Q*P = 1)
    (ha : A*Q = P*A) (hb : B*Q = P*B) (hab : A*B*Q = -(P*(B*A))) :
    B*A = -(Q*Q)*(A*B) := by
  rw [Ring.neg_mul, Semiring.mul_assoc, ← commute Q P A B hi ha hb,
      hab, Ring.mul_neg, ← Semiring.mul_assoc, hi, Semiring.one_mul,
      AddCommGroup.neg_neg]

/-- The seven vanishing symmetric parts, after expanding the
transpose of products of skew matrices, force Q+P=0. -/
theorem obstruction (Q P A B C D : R) (hi : Q*P = 1) (hu : A*B*C*D = 1)
    (ha : A*Q = P*A) (hb : B*Q = P*B) (hc : C*Q = P*C)
    (hab : A*B*Q = -(P*(B*A))) (hac : A*C*Q = -(P*(C*A)))
    (hbc : B*C*Q = -(P*(C*B))) (habc : A*B*C*Q = P*(C*B*A)) :
    Q+P = 0 := by
  have hrev : C*B*A = A*B*C := by
    calc
      C*B*A = Q*(P*(C*B*A)) := by
        rw [← Semiring.mul_assoc, hi, Semiring.one_mul]
      _ = Q*(A*B*C*Q) := by rw [habc]
      _ = Q*(A*(Q*(B*C))) := by
        rw [Semiring.mul_assoc A B C, Semiring.mul_assoc A,
            commute Q P B C hi hb hc]
      _ = A*B*C := by
        rw [← Semiring.mul_assoc A, ha, Semiring.mul_assoc P,
            ← Semiring.mul_assoc Q, hi, Semiring.one_mul, Semiring.mul_assoc]
  have hs : -(Q*Q)*B* -(Q*Q) = B := by
    rw [Ring.neg_mul, Ring.mul_neg, Ring.neg_mul, AddCommGroup.neg_neg,
        Semiring.mul_assoc (Q*Q), ← Semiring.mul_assoc B, hb, Semiring.mul_assoc P,
        hb, Semiring.mul_assoc Q, ← Semiring.mul_assoc Q P, hi, Semiring.one_mul,
        ← Semiring.mul_assoc Q P, hi, Semiring.one_mul]
  exact zero_symmetric_part Q P hi (reorder A B C (-(Q*Q)) D
    (exchange Q P B C hi hb hc hbc) (exchange Q P A C hi ha hc hac)
    (exchange Q P A B hi ha hb hab) hrev hs hu)

end ForestThreeSun
