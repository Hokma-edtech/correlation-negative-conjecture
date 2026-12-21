import Std

/-!
# Rail variation across a cut

The geometric construction, path expansion and differentiation of the
forest polynomial are in the paper. The noncommutative lemmas check the
cancellation of the odd part and the compression square. The scalar lemmas
check the derivative and Hessian bookkeeping and the resulting match.
-/

namespace ForestRail
open Lean.Grind Std

section Matrix
variable {R : Type} [Ring R]

/-- B=b+P, with transpose b-P. The pure generator P moves
past D by the grade involution. -/
theorem cancel_odd (D Dh b P : R) (hc : D*b = b*D) (hp : D*P = P*Dh) :
    (b+P)*Dh + D*(b-P) = b*(Dh+D) := by
  rw [Semiring.right_distrib, Ring.sub_eq_add_neg, Semiring.left_distrib D, Ring.mul_neg, Semiring.left_distrib b, hc, hp]
  grind

/-- J is the new skew generator. S and T are the two transposed
off-diagonal blocks. A and B denote scalar diagonal blocks.
The compressed matrix has block rows [JT, JB] and [-JA, -JS]. -/
theorem compression (J S T A B : R)
    (hJ : J*J = -1) (hT : J*T*J = -S) (hS : J*S*J = -T)
    (hst : S*T = T*S) (hAJ : A*J = J*A) (hBJ : B*J = J*B)
    (hAT : A*T = T*A) (hBS : B*S = S*B) (hAB : A*B = B*A) :
    J*T*(J*T)+J*B*(-(J*A)) = A*B-S*T ∧
    J*T*(J*B)+J*B*(-(J*S)) = 0 ∧
    -(J*A)*(J*T)+ -(J*S)*(-(J*A)) = 0 ∧
    -(J*A)*(J*B)+ -(J*S)*(-(J*S)) = A*B-S*T := by
  have ha : J*A*J = -A := by
    rw [Semiring.mul_assoc, hAJ, ← Semiring.mul_assoc, hJ,
        Ring.neg_mul, Semiring.one_mul]
  have hb : J*B*J = -B := by
    rw [Semiring.mul_assoc, hBJ, ← Semiring.mul_assoc, hJ,
        Ring.neg_mul, Semiring.one_mul]
  simp only [Ring.mul_neg, Ring.neg_mul, AddCommGroup.neg_neg, ← Semiring.mul_assoc,
             ha, hb, hT, hS, hAT, hBS, hAB, hst]
  grind

end Matrix

section Scalar
variable {R : Type} [CommRing R]

/-- Coefficient of a newly inserted edge after a matrix perturbation.
Here u, v are diagonal entries, w is the mixed entry and
c is the normalized two-mark derivative. -/
theorem insertion (u v w c du dv dw dc h : R)
    (hc : dc = h+du*v+u*dv) :
    (u+du)+(v+dv)-2*(w+dw)-(c+dc)-(u+v-2*w-c) =
    (1-v)*du+(1-u)*dv-h-2*dw := by
  grind only

/-- The three pairings at a cut. The first two open-path products
requiring both paths to traverse the cut are equal. -/
theorem cut_hessian (A B hcross hside Mij Muv Miu Mvj budget : R)
    (h₁ : 2*(hcross+Mij*Muv) = 2*A-B-A)
    (h₂ : hside+Miu*Mvj = B-A) (h₃ : hside = -budget) :
    -2*hcross = Miu*Mvj - budget + 2*Mij*Muv := by
  grind only

/-- Removing the cut's odd terms leaves two products of scalar traces.
All denominators are cleared by writing t for the reciprocal cut entry. -/
theorem trace_sum (a b t B C D E r h u v mixed : R)
    (heven : r+h = 2*D*C) :
    u - v - mixed + mixed + a*b*t^2*B*(r+h)*E =
    u - v + 2*(t*D*E)*(a*b*t*B*C) := by
  grind only

end Scalar
end ForestRail
