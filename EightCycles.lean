import Std

/-!
# A sum of squares for the cycle inequality on eight vertices

The cleared identity holds over a commutative ring. The sign needs
only the order, while the last statement divides by the positive d-w.
The quantities X, Y, U, V and F may have either sign.
-/
namespace EightCycles
open Lean.Grind Std
set_option maxHeartbeats 2200000

section Ring
variable {R : Type} [CommRing R]

theorem difference (r s X Y : R) :
    (s*X-r*Y)^2-(s*X+r*Y)^2 = -4*(r*s)*X*Y := by grind only

theorem denominator (w m n : R) :
    (1+w+m)*(1+w+n)-w*(w+1)-w = 1+(1+w)*(m+n)+m*n := by grind only

theorem squares (w d g r s X Y U V F L D P T : R)
    (hg : g=d+w+w^2) (hrs : r*s=g)
    (hl : L=s*X+r*Y) (hD : D=s*X-r*Y)
    (hp : P=L+w*U+2*V) (hT : T=d*F+P-V) :
    (d+w)*g*((d-w)*(2*T^2+w*(U^2-4*X*Y+4*V*F))+w*P^2) =
      2*(d^2-w^2)*g*(w*F)^2 + 2*g*(d*T+w*V-w^2*F)^2 +
      w*(d^2-w^2)*D^2 + w*(d-w)*(g*U+w*L)^2 := by
  have e : D^2=L^2-4*g*X*Y := by
    have := difference r s X Y
    grind only
  rw [e]
  subst g; subst T; subst P
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem cancel {a b : R} (ha : 0 < a) (hab : 0 ≤ a*b) : 0 ≤ b := by
  by_cases h : 0 ≤ b
  · exact h
  · have := OrderedRing.mul_pos ha (show 0 < -b by grind)
    grind

private theorem sq (x : R) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have := OrderedRing.mul_nonneg h h
    grind
  · have hn : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg hn hn
    grind

theorem parameters (w m n r s d g : R)
    (hw : 0 ≤ w) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hr : r=1+w+m) (hs : s=1+w+n) (hd : d=r*s-w*(w+1))
    (hg : g=r*s) : w < d ∧ g=d+w+w^2 ∧ r*s=g := by
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ 1+w by grind) (show 0 ≤ m+n by grind)
  have h₂ := OrderedRing.mul_nonneg hm hn
  have := denominator w m n
  grind

theorem cleared_nonnegative (w d g r s X Y U V F L D P T : R)
    (hw : 0 ≤ w) (hd : w < d) (hg : g=d+w+w^2) (hrs : r*s=g)
    (hl : L=s*X+r*Y) (hD : D=s*X-r*Y)
    (hp : P=L+w*U+2*V) (hT : T=d*F+P-V) :
    0 ≤ (d-w)*(2*T^2+w*(U^2-4*X*Y+4*V*F))+w*P^2 := by
  have hdw : 0 < d+w := by grind
  have hg' : 0 < g := by have := sq w; grind
  have hg₀ : 0 ≤ g := by grind
  have hm : 0 ≤ d-w := by grind
  have hq : 0 ≤ d^2-w^2 := by
    have := OrderedRing.mul_nonneg hm (show 0 ≤ d+w by grind)
    grind
  apply cancel (OrderedRing.mul_pos hdw hg')
  rw [squares w d g r s X Y U V F L D P T hg hrs hl hD hp hT]
  have h₁ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hq hg₀) (sq (w*F))
  have h₂ := OrderedRing.mul_nonneg hg₀ (sq (d*T+w*V-w^2*F))
  have h₃ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hw hq) (sq D)
  have h₄ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hw hm) (sq (g*U+w*L))
  grind
end Ring

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

theorem nonnegative (w d g r s X Y U V F L D P T : R)
    (hw : 0 ≤ w) (hd : w < d) (hg : g=d+w+w^2) (hrs : r*s=g)
    (hl : L=s*X+r*Y) (hD : D=s*X-r*Y)
    (hp : P=L+w*U+2*V) (hT : T=d*F+P-V) :
    0 ≤ 2*T^2+w*(U^2-4*X*Y+4*V*F)+w/(d-w)*P^2 := by
  have h := cleared_nonnegative w d g r s X Y U V F L D P T hw hd hg hrs hl hD hp hT
  have he : (d-w)*(w/(d-w))=w := by
    rw [Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel (show d-w ≠ 0 by grind)
    grind only
  apply cancel (show 0 < d-w by grind)
  rw [Semiring.left_distrib, ← Semiring.mul_assoc (d-w) (w/(d-w)), he]
  exact h

end EightCycles
