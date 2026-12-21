import Std

/-!
# Gram and projection identities for the response at zero marks

The graph constructions and passage to minors are in the paper.
The first lemma uses a normalized trace on a noncommutative ring.
Here P',D',S',T' stand for transposes of P,D,S,T. The hypotheses
for S,T express the two scaled-isometry identities under the trace.
The subsequent lemmas use scalar variables with denominators cleared.
-/

namespace ForestZeroPhase
open Lean.Grind Std

section Trace
variable {A R : Type} [Ring A] [CommRing R]

theorem gram (τ : A → R)
    (add : ∀ X Y, τ (X+Y) = τ X + τ Y)
    (cyc : ∀ X Y, τ (X*Y) = τ (Y*X))
    (neg : ∀ X, τ (-X) = -τ X)
    (P D S T P' D' S' T' : A) (s t : R)
    (hs : ∀ X, τ (S'*S*X) = s*τ X)
    (ht : ∀ X, τ (T'*T*X) = t*τ X)
    (ha : P'*D = -(D'*P)) (hb : T'*S = -(S'*T)) :
    τ ((P*T'+D*S')*(T*P'+S*D')) =
      τ (P'*P)*t+τ (D'*D)*s-2*τ ((D'*P)*(S'*T)) := by
  have h₁ : τ (P*T'*(T*P')) = t*τ (P'*P) := by
    rw [Semiring.mul_assoc, cyc P, ← Semiring.mul_assoc T',
        Semiring.mul_assoc (T'*T), ht]
  have h₂ : τ (D*S'*(S*D')) = s*τ (D'*D) := by
    rw [Semiring.mul_assoc, cyc D, ← Semiring.mul_assoc S',
        Semiring.mul_assoc (S'*S), hs]
  have h₃ : τ (P*T'*(S*D')) = -τ ((D'*P)*(S'*T)) := by
    rw [← Semiring.mul_assoc, cyc _ D',
        ← Semiring.mul_assoc D', ← Semiring.mul_assoc D', Semiring.mul_assoc (D'*P),
        hb, Ring.mul_neg, neg]
  have h₄ : τ (D*S'*(T*P')) = -τ ((D'*P)*(S'*T)) := by
    rw [Semiring.mul_assoc, cyc D, ← Semiring.mul_assoc S',
        Semiring.mul_assoc (S'*T), cyc (S'*T), ha, Ring.neg_mul, neg]
  rw [Semiring.right_distrib, Semiring.left_distrib, Semiring.left_distrib,
      add, add, add, h₁, h₂, h₃, h₄]
  grind only

end Trace

variable {R : Type} [CommRing R]

/-- The attachment defect is the component in the fresh direction. -/
theorem attachment (q η r s z ab hu : R)
    (hη : η^2+q = 1)
    (hc : q*(ab-r) = η^2*r+s-2*η*z)
    (hh : hu = η^2*ab-η*z) :
    q*hu = η*(η*(r+s)-(1+η^2)*z) := by
  grind only

/-- Scaling the projected Gram entry by the connection probability,
avoiding any division by η or q. -/
theorem projection (q η h k p t u v s d g z : R)
    (h₁ : q*h = η*s) (h₂ : q*k = η*d)
    (hz : z = p*t+u*v-2*g) :
    η^2*((q*p)*(q*t)+(q*u)*(q*v)-q^2*z)-2*q^4*h*k =
      2*q^2*η^2*(g-s*d) := by
  rw [hz]
  have hk : (q*h)*(q*k) = (η*s)*(η*d) := by rw [h₁, h₂]
  grind only

/-- The determinant is unchanged by the endpoint transformation
after its two factors of sqrt(q) are cleared. -/
theorem determinant (q η L M X Y : R) (he : η^2+q = 1) :
    (η*L-M)*(X-η*Y)-(L-η*M)*(η*X-Y) = q*(L*Y-M*X) := by
  grind only

/-- Covariance of the two real coordinates of a complex product. -/
theorem wedge (a b c d e f g h : R) :
    (a*g-b*h-c*e+d*f)^2 + (a*h+b*g-c*f-d*e)^2 =
      (a^2+b^2)*(g^2+h^2)+(c^2+d^2)*(e^2+f^2)
       -2*((a*c+b*d)*(e*g+f*h)+(a*d-b*c)*(e*h-f*g)) := by
  grind only

end ForestZeroPhase
