import Std

/-! Coefficient propagation in the boundary expansion.
The analytic inputs come from block inversion and harmonic extension.
Here t is the reciprocal of the common fugacity. -/
namespace Transmission
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- Cancel terms through order k+1 after the exterior is attached.
U denotes the derivative in the old probe directions, B the new
boundary derivative. The leading part of A is scalar by the Ward identity. -/
theorem step (t P d U B A J W c r s a : R) (k : Nat)
    (h : d = c*P + t^k*U + t^(k+1)*A)
    (hu : U = r*P + t*(s*P+B) + t^2*W)
    (ha : A = a*P + t*J) :
    d = (c+t^k*r+t^(k+1)*(s+a))*P + t^(k+1)*B + t^(k+2)*(J+W) := by
  rw [Semiring.pow_succ t (k+1), Semiring.pow_succ t k]
  rw [Semiring.pow_succ t k] at h
  grind only

/-- The scalar term cancels when differentiating in the second edge.
The trace derivative has numerator a*P^2 modulo t. -/
theorem detect (t P Pf d df U Uf A Af a E c : R) (k : Nat)
    (h : d = c*P+t^k*U+t^(k+1)*A)
    (hf : df = c*Pf+t^k*Uf+t^(k+1)*Af)
    (hu : U*Pf-Uf*P = a*P^2+t*E) :
    d*Pf-df*P = t^k*(a*P^2+t*(E+A*Pf-Af*P)) := by
  rw [Semiring.pow_succ t k] at h hf
  rw [show a*P^2+t*(E+A*Pf-Af*P) = (a*P^2+t*E)+t*(A*Pf-Af*P) by grind only, ← hu]
  grind only

/-- One marked edge and the other still outside. The list records
the number of vertices or edges newly accounted for on each passage. -/
theorem count (costs : List Nat) (lower : Nat)
    (h : ∀ x ∈ costs, lower ≤ x) : lower*costs.length ≤ costs.sum := by
  induction costs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx := ih (fun x hx => h x (by simp [hx]))
    rw [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

theorem bounds (nodes edges : List Nat) (n m k : Nat)
    (hn : nodes.length = k) (hm : edges.length = k)
    (hv : ∀ x ∈ nodes, 2 ≤ x) (he : ∀ x ∈ edges, 4 ≤ x)
    (h1 : nodes.sum + 2 ≤ n) (h2 : edges.sum + 2 ≤ m) :
    2*k + 2 ≤ n ∧ 4*k + 2 ≤ m := by
  have h3 := count nodes 2 hv
  have h4 := count edges 4 he
  omega
end Transmission
