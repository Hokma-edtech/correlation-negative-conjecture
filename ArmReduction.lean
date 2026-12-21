import BalancedArm

/-!
# A one-star realization of a balanced direction

The first part deduces the activity bound from the endpoint certificate.
The remaining identities clear the denominators of the star parameters.
-/
namespace ArmReduction
open Lean.Grind Std BalancedArm
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1800000

theorem reduction_identity (n x y z a b c P : R)
    (ha : y*a=x*b) (hp : n*b*P=b*z-c*y) :
    (z*(b+c)+(y+z)*(-c))*L x y b c-n*y*(-c)^2 =
    n*y*(P*Q a b c-c^2) := by
  have h : b*L x y b c=y*Q a b c := by
    unfold L Q
    grind only
  grind only

def parabola (A B C t : R) := A+B*t-C*t^2

theorem interpolation (A B C M t : R) :
    M*parabola A B C t =
    (M-t)*A+t*parabola A B C M+C*M*t*(M-t) := by
  unfold parabola
  grind only

theorem connected_mass (y z h g P : R) (hh : h=1+y+z)
    (hp : y*z+g*h=P*h) :
    y*z*h+g*(y+z)*h=P*(y+z)*h+y*z := by grind only

variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R]

private theorem cancel {a b : R} (ha : 0 < a) (hab : 0 ≤ a*b) : 0 ≤ b := by
  by_cases h : 0 ≤ b
  · exact h
  · have := OrderedRing.mul_pos ha (show 0 < -b by grind)
    grind

private theorem cancel_eq {a b c : R} (ha : 0 < a) (he : a*b=a*c) : b=c := by
  have h₁ := cancel ha (show 0 ≤ a*(b-c) by grind)
  have h₂ := cancel ha (show 0 ≤ a*(c-b) by grind)
  grind

private theorem sq (s : R) : 0 ≤ s^2 := by
  by_cases h : 0 ≤ s
  · have := OrderedRing.mul_nonneg h h
    grind
  · have h' : 0 ≤ -s := by grind
    have := OrderedRing.mul_nonneg h' h'
    grind

/-- The two adjacent powers of s cover a deficit at the middle power. -/
theorem neighbours (m s : R) (hm : 0 ≤ m) : 0 ≤ m-m*s+m*s^2 := by
  have := sq (2*s-1)
  have : (0:R) ≤ 1 := OrderedRing.zero_le_one
  have := OrderedRing.mul_nonneg hm (show 0 ≤ 1-s+s^2 by grind)
  grind

theorem concavity (A B C M t : R) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ht : 0 < t) (hm : t ≤ M) (hend : 0 ≤ parabola A B C M) :
    0 ≤ parabola A B C t := by
  have ht' : 0 ≤ t := by grind
  have hm' : 0 ≤ M := by grind
  have hmt : 0 ≤ M-t := by grind
  have h₁ := OrderedRing.mul_nonneg hmt hA
  have h₂ := OrderedRing.mul_nonneg ht' hend
  have h₃ := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hC hm') ht') hmt
  apply cancel (show 0 < M by grind)
  rw [interpolation]
  grind

/-- The finite coefficient check supplies hbar, hl and hend. -/
theorem activity_bound (n x y z a b c P M lower : R)
    (ha : y*a=x*b) (hp : n*b*P=b*z-c*y)
    (hn : 0 < n) (hy : 0 < y) (hz : 0 ≤ z) (hbc : 0 ≤ b+c)
    (hc : 0 < -c) (hm : -c ≤ M)
    (hbar : 0 ≤ lower) (hl : lower ≤ L x y b c)
    (hend : n*y*M^2 ≤ (z*(b+c)+(y+z)*M)*lower) :
    c^2 ≤ P*Q a b c := by
  have hny := OrderedRing.mul_pos hn hy
  have hL : 0 ≤ L x y b c := by grind
  have h₁ := OrderedRing.mul_nonneg hz hbc
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ y+z by grind) (show 0 ≤ M by grind)
  have h₃ := OrderedRing.mul_nonneg (show 0 ≤ z*(b+c)+(y+z)*M by grind)
    (show 0 ≤ L x y b c-lower by grind)
  have hf := concavity (z*(b+c)*L x y b c) ((y+z)*L x y b c) (n*y) M (-c)
    (OrderedRing.mul_nonneg h₁ hL) (by grind) hc hm (by unfold parabola; grind)
  unfold parabola at hf
  have := reduction_identity n x y z a b c P ha hp
  have := cancel hny (show 0 ≤ n*y*(P*Q a b c-c^2) by grind)
  grind

/-- Here q is the positive value Q(a,b,-u), y and z are arm
activities and h is the star's discrete mass. -/
theorem star (a b u q y z h : R)
    (he : q=a*b-u*(a+b)) (hq : 0 < q)
    (hy : q*y=b*u) (hz : q*z=a*u) (hh : h=1+y+z) :
    q*h=a*b ∧ q*y*z=h*u^2 ∧
    a*b*z=a*u*h ∧ a*b*y=b*u*h ∧ -(a*b*y*z)=(-u)*u*h^2 := by
  have h₀ : q*h=a*b := by grind only
  have h₁ : q*y*z=h*u^2 := by
    apply cancel_eq hq
    grind only
  refine ⟨h₀,h₁,?_,?_,?_⟩ <;> grind only

/-- The direct activity g and the factor multiplying the star direction
are nonnegative. The final equality gives the scaled connected derivative. -/
theorem realization (a b u q y z h P g scale : R)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (he : q=a*b-u*(a+b)) (hq : 0 < q)
    (hy : q*y=b*u) (hz : q*z=a*u) (hh : h=1+y+z)
    (hp : u^2 ≤ P*q) (hg : y*z+g*h=P*h) (hs : u*scale=a*b) :
    0 ≤ y ∧ 0 ≤ z ∧ 0 < h ∧ 0 ≤ g ∧ 0 ≤ scale ∧
    scale*z=a*h ∧ scale*y=b*h ∧ scale*(-(y*z))=(-u)*h^2 ∧
    scale*(y*z+g*(y+z))=h*(P*(a+b)+u) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := star a b u q y z h he hq hy hz hh
  have y0 := cancel hq (show 0 ≤ q*y by have := OrderedRing.mul_pos hb hu; grind)
  have z0 := cancel hq (show 0 ≤ q*z by have := OrderedRing.mul_pos ha hu; grind)
  have h0 : 0 < h := by grind
  have g0 := cancel (OrderedRing.mul_pos hq h0) (show 0 ≤ q*h*g by
    have := OrderedRing.mul_nonneg (show 0 ≤ h by grind) (show 0 ≤ P*q-u^2 by grind)
    grind)
  have s0 := cancel hu (show 0 ≤ u*scale by have := OrderedRing.mul_pos ha hb; grind)
  have e₁ := cancel_eq hu (show u*(scale*z)=u*(a*h) by grind only)
  have e₂ := cancel_eq hu (show u*(scale*y)=u*(b*h) by grind only)
  have e₃ := cancel_eq hu (show u*(scale*(-(y*z)))=u*((-u)*h^2) by grind only)
  refine ⟨y0,z0,h0,g0,s0,e₁,e₂,e₃,?_⟩
  have hc := connected_mass y z h g P hh hg
  apply cancel_eq h0
  grind only

theorem residual (D H s J B : R) (hd : 0 ≤ D) (hs : H*s ≤ D)
    (hj : 0 ≤ J) (hb : 0 ≤ B) (hp : B ≤ H*J) :
    s*B ≤ D*J := by
  by_cases h : 0 ≤ s
  · have h₁ := OrderedRing.mul_nonneg h (show 0 ≤ H*J-B by grind)
    have h₂ := OrderedRing.mul_nonneg hj (show 0 ≤ D-H*s by grind)
    grind
  · have h₁ := OrderedRing.mul_nonneg (show 0 ≤ -s by grind) hb
    have h₂ := OrderedRing.mul_nonneg hd hj
    grind

end ArmReduction
