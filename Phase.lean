import Std

/-!
# Two scalar identities for the phase argument

The first is a polynomial identity over any commutative ring.
The second bounds the square of a signed trace when the positive and
negative parts each have at most two nonzero eigenvalues.
-/
namespace ForestPhase
open Lean.Grind Std

variable {R : Type} [CommRing R]

theorem path_minor (a b c d : R) :
    (c*d*(1-a^2*b^2))*(d*a*(1-b^2*c^2)) -
    (d*(1-a^2*b^2*c^2))*(d*a*c*(1-b^2)) =
    (b*c*d*(1-a^2))*(a*b*d*(1-c^2)) := by
  grind only

theorem trace_gap (l₁ l₂ m₁ m₂ : R) :
    2*(l₁^2+l₂^2+m₁^2+m₂^2) - (l₁+l₂-m₁-m₂)^2 =
    (l₁-l₂)^2 + (m₁-m₂)^2 + 2*(l₁+l₂)*(m₁+m₂) := by
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem trace_bound (l₁ l₂ m₁ m₂ : R)
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) :
    (l₁+l₂-m₁-m₂)^2 ≤ 2*(l₁^2+l₂^2+m₁^2+m₂^2) := by
  have hp : 0 ≤ (l₁-l₂)^2 := OrderedRing.sq_nonneg
  have hn : 0 ≤ (m₁-m₂)^2 := OrderedRing.sq_nonneg
  have hc := OrderedRing.mul_nonneg (show 0 ≤ 2*(l₁+l₂) by grind)
    (show 0 ≤ m₁+m₂ by grind)
  have he := trace_gap l₁ l₂ m₁ m₂
  grind


/- A real two-dimensional representation forces a singular Gram matrix. -/
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem three_vectors (a b c d e f : R) :
    let A := a^2+b^2
    let B := c^2+d^2
    let C := e^2+f^2
    let u := a*c+b*d
    let v := a*e+b*f
    let w := c*e+d*f
    A*B*C + 2*u*v*w - A*w^2 - B*v^2 - C*u^2 = 0 := by
  dsimp
  grind only

/-- Three internally disjoint paths cannot meet the simple-cycle
phase requirements simultaneously. The variables x,y,z are the three
path products and (a,b), (c,d), (e,f) are the unit phase vectors. -/
theorem theta_obstruction (x y z a b c d e f : R)
    (hx : x^2 < 1) (hy : y^2 < 1) (hz : z^2 < 1)
    (ha : a^2+b^2 = 1) (hb : c^2+d^2 = 1) (hc : e^2+f^2 = 1)
    (hu : a*c+b*d = x*y) (hv : a*e+b*f = x*z) (hw : c*e+d*f = y*z) :
    False := by
  have det := three_vectors a b c d e f
  dsimp only at det
  rw [ha,hb,hc,hu,hv,hw] at det
  have xp : 0 < 1-x^2 := by grind
  have yp : 0 < 1-y^2 := by grind
  have zp : 0 < 1-z^2 := by grind
  have h₁ := OrderedRing.mul_pos (OrderedRing.mul_pos xp yp) zp
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ x^2 from OrderedRing.sq_nonneg)
    (OrderedRing.mul_nonneg (show 0 ≤ 1-y^2 by grind) (show 0 ≤ 1-z^2 by grind))
  have h₃ := OrderedRing.mul_nonneg (show 0 ≤ y^2 from OrderedRing.sq_nonneg)
    (OrderedRing.mul_nonneg (show 0 ≤ 1-x^2 by grind) (show 0 ≤ 1-z^2 by grind))
  have h₄ := OrderedRing.mul_nonneg (show 0 ≤ z^2 from OrderedRing.sq_nonneg)
    (OrderedRing.mul_nonneg (show 0 ≤ 1-x^2 by grind) (show 0 ≤ 1-y^2 by grind))
  grind

end ForestPhase
