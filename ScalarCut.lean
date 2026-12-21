import Std

/-!
A rank-one cut with at most three contacts on one side.
The Schur complement, Laplace transform and passage to integration
are on paper. Here x is proportional to the reciprocal clique activity.
-/
namespace ScalarCut
open Lean.Grind Std
variable {R : Type} [CommRing R]

def P (u v x : R) := 1-3*u+3*v+(u-6*v)*x+v*x^2
def D (a b x : R) := 3*(a-b)+(6*b-a)*x-b*x^2
def poly (e f g x : R) := e+f*x-g*x^2

/-- Scaling the first three derivatives of the Gaussian kernel by
X, X² and X³ gives factors 1-x, x²-3x and -x³+6x²-3x. -/
theorem density (u v x : R) :
    1-(1-x)+u*(x^2-3*x)-v*(-x^3+6*x^2-3*x) = x*P u v x := by
  unfold P
  grind only

theorem variation (u v a b x t : R) :
    P (u-t*a) (v-t*b) x = P u v x + t*D a b x := by
  unfold P D
  grind only

theorem cancellation (u v a b x : R) :
    v*D a b x + b*P u v x = b-3*(u*b-v*a)+(u*b-v*a)*x := by
  unfold P D
  grind only

theorem center (u v a b m x : R) :
    D a b x-m*P u v x =
      poly (3*(a-b)-m*(1-3*u+3*v)) (6*b-a-m*(u-6*v)) (b+m*v) x := by
  unfold D P poly
  grind only

theorem difference (e f g x y : R) :
    y*poly e f g x - x*poly e f g y = (y-x)*(e+g*x*y) := by
  unfold poly
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem density_sign (u v x : R) (hu : 3*u ≤ 1) (hv : 0 ≤ v)
    (h : 9*v ≤ u) (hx : 0 < x) : 0 < P u v x := by
  have h0 : 0 ≤ 1-3*u+3*v := by grind
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ u-6*v by grind)
    (show 0 ≤ x by grind)
  have h2 := OrderedRing.mul_nonneg hv (show 0 ≤ x^2 from OrderedRing.sq_nonneg)
  unfold P
  by_cases hm : u-6*v = 0
  · have : v=0 := by grind
    grind
  · have := OrderedRing.mul_pos (show 0 < u-6*v by grind) hx
    grind

theorem bound (u v a b x : R)
    (hc : 0 ≤ u*b-v*a) (hb : 3*(u*b-v*a) ≤ b) (hx : 0 ≤ x) :
    0 ≤ v*D a b x + b*P u v x := by
  rw [cancellation]
  have := OrderedRing.mul_nonneg hc hx
  grind

/-- A zero of the polynomial gives the pointwise sign after subtracting
the value at that zero of a function nondecreasing in x. -/
theorem crossing (e f g x y s t : R)
    (he : 0 ≤ e) (hg : 0 ≤ g) (hx : 0 < x) (hy : 0 < y)
    (hr : poly e f g y = 0) (h : 0 ≤ (x-y)*(s-t)) :
    (s-t)*poly e f g x ≤ 0 := by
  have hxy := OrderedRing.mul_nonneg (show 0 ≤ g by grind)
    (show 0 ≤ x*y by have := OrderedRing.mul_pos hx hy; grind)
  have hq := OrderedRing.mul_nonneg h (show 0 ≤ e+g*x*y by grind)
  have hid : y*((s-t)*poly e f g x) = -((x-y)*(s-t)*(e+g*x*y)) := by
    have h1 := difference e f g x y
    rw [hr] at h1
    have h2 := congrArg (fun z => (s-t)*z) h1
    grind only
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos hy (show 0 < (s-t)*poly e f g x by grind)
  grind

/-- After integration, total is the positive tilted P-mass, der is
the corresponding D-mass, and m their ratio. -/
theorem leading (v b m total der : R) (ht : 0 < total) (hm : der=m*total)
    (h : 0 ≤ v*der+b*total) : 0 ≤ b+m*v := by
  rw [hm] at h
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos ht (show 0 < -(b+m*v) by grind)
  grind

/-- The same lemma applies to the original derivative at m=0 and
to the derivative centered by the tilted mean m≤0. -/
theorem centered_sign (u v a b m x y s t : R)
    (hu : 3*u ≤ 1) (hv : 0 ≤ v) (ha : b ≤ a)
    (hm : m ≤ 0) (hb : 0 ≤ b+m*v)
    (hx : 0 < x) (hy : 0 < y) (hr : D a b y - m*P u v y = 0)
    (h : 0 ≤ (x-y)*(s-t)) :
    (s-t)*(D a b x - m*P u v x) ≤ 0 := by
  rw [center] at hr ⊢
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ -m by grind)
     (show 0 ≤ 1-3*u+3*v by grind)
  exact crossing _ _ _ _ _ _ _ (by grind) hb hx hy hr h

end ScalarCut
