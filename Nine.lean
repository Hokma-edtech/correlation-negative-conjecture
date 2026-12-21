import Std

/-!
Polynomial comparisons for two three-terminal tables. The normalized
directions are parametrized by triples of sum zero and sup norm one.
-/
namespace Nine
open Lean.Grind Std
variable {R : Type} [CommRing R]

def Q (a b c : R) := a*b+a*c+b*c
def pol (a b c x y z : R) := a*(y+z)+b*(x+z)+c*(x+y)
def base (x y z : R) := 1+x+y+z+Q x y z

theorem shifted (x y z a b c r d t : R) :
    r-t*d-Q (x-t*a) (y-t*b) (z-t*c) =
    r-Q x y z-t*(d-pol x y z a b c)-t^2*Q a b c := by
  unfold Q pol
  grind only

theorem pivot (y z a b c r d u : R) :
    a*(d-pol 0 y z a b c-u) =
       a*d+(-a*y)*(a+c)+(-a*z)*(a+b)-a*u ∧
    -(a^2)*(r-Q 0 y z) = a*(-a*r)+(-a*y)*(-a*z) := by
  unfold pol Q
  constructor <;> grind only

def area (p q : R) := p+q-p*q

theorem determinants (p q : R) :
    pol (-(1-p)*p) p (1-p) (-(1-q)*q) q (1-q) = (p-q)^2 ∧
    pol (-(1-p)*p) p (1-p) q (-(1-q)*q) (1-q) = (area p q)^2 := by
  unfold pol area
  constructor <;> grind only

def gain (p x y z : R) := 1+x+y*(1-p)^2+z*p^2

set_option maxHeartbeats 2000000
theorem same (p q x y z : R) :
    gain p x y z * gain q x y z - base x y z * (p-q)^2 =
    (1-(p-q)^2) + x*(2-(p-q)^2) + y*(2*(1-p)*(1-q)) + z*(2*p*q)
      + (x+(1-p)*(1-q)*y+p*q*z)^2 := by
  unfold gain base Q
  grind only

def cost (p q : R) := p^2*(1-q)^2 + 2*area p q*(1-area p q)

theorem different (p q x y z : R) :
    gain p x y z * gain q y x z - base x y z * (area p q)^2 =
    2*area p q*(1-area p q)+x*cost p q+y*cost q p+z*(p*q)^2
      + (-(1-q)*x-(1-p)*y+p*q*z-(1-area p q))^2 := by
  unfold gain base Q cost area
  grind only

theorem join (f g l k s t d e : R) :
    (f+d)*(g+e)-(l+s+t)*k =
    f*g-l*k+(d*g-s*k)+(e*f-t*k)+d*e := by grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
private theorem add_nn {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ u+v := by grind

private theorem pow_nn {u : R} {n : Nat} (hu : 0 ≤ u) : 0 ≤ u^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_nonneg ih hu

local macro "nn" : tactic =>
  `(tactic| (repeat' first
               | assumption
               | apply add_nn
               | apply OrderedRing.mul_nonneg
               | apply pow_nn
               | exact OrderedRing.ofNat_nonneg _))

private theorem sq (x : R) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · nn
  · have : 0 ≤ -x := by grind
    have : 0 ≤ (-x)^2 := by nn
    grind

theorem charge (x y r t : R) (he : r*(x+y) = x*y) (h : 0 < x+y) :
    r ≤ x*(1-t)^2+y*t^2 := by
  have := sq (x-(x+y)*t)
  have hi : (x+y)*(x*(1-t)^2+y*t^2-r) = (x-(x+y)*t)^2 := by grind only
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos h (show 0 < -(x*(1-t)^2+y*t^2-r) by grind)
  grind

theorem area_bounds (p q : R) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : p ≤ 1) (hq' : q ≤ 1) :
    0 ≤ area p q ∧ area p q ≤ 1 := by
  have h1 : 0 ≤ 1-p := by grind
  have h2 : 0 ≤ 1-q := by grind
  have : 0 ≤ p + (1-p)*q := by nn
  have : 0 ≤ (1-p)*(1-q) := by nn
  unfold area
  grind

theorem cost_bound (p q : R) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : p ≤ 1) (hq' : q ≤ 1) :
    (area p q)^2*((1-p)*(1-q))^2 ≤ cost p q := by
  obtain ⟨h,h'⟩ := area_bounds p q hp hq hp' hq'
  have h0 : 0 ≤ 1-area p q := by grind
  have h1 : 0 ≤ area p q*(1-area p q) := by nn
  have h2 : 0 ≤ 2-area p q*(1-area p q) := by
    have := sq (area p q)
    grind
  have := OrderedRing.mul_nonneg h1 h2
  have := sq (p*(1-q))
  unfold cost area at *
  grind

theorem axis_mix (r a m k : R) (hr : 0 ≤ r) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hm : 0 ≤ m) (hk : k ≤ 1) : m*r*a^2*k ≤ m*r*a := by
  have h1 : 0 ≤ 1-a := by grind
  have h2 : 0 ≤ 1-k := by grind
  have : 0 ≤ m*r*a*(1-a)+m*r*a^2*(1-k) := by nn
  grind

theorem glue (f g l k s t d e u v : R)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hu : s*k ≤ d*g+u) (hv : t*k ≤ e*f+v)
    (hi : u+v ≤ f*g-l*k) :
    0 ≤ (f+d)*(g+e)-(l+s+t)*k := by
  rw [join]
  have := OrderedRing.mul_nonneg hd he
  grind

/-- For a fixed value of the common terminal activities, evaluate the
negative determinant directly in translated coordinates. -/
def det (x y z a b c d e f s t u v : R) : R :=
  (a+b+c+u+pol x y z a b c) * (d+e+f+v+pol x y z d e f) -
    (base x y z+s+t)*pol a b c d e f

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem split (x y z a b c d e f s t u v A D : R) :
    det x y z a b c d e f s t u v =
      det x y z A b c D e f s t u v +
      (a-A)*det x y z 1 0 0 D e f s t 0 v +
      (d-D)*det x y z A b c 1 0 0 s t u 0 +
      (a-A)*(d-D)*det x y z 1 0 0 1 0 0 s t 0 0 := by
  unfold det pol base Q
  grind only

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem translate (x y z a b c d e f s t u v r k : R) :
    det (x-r*a-k*d) (y-r*b-k*e) (z-r*c-k*f) a b c d e f
      (s-r*u-r^2*Q a b c) (t-k*v-k^2*Q d e f)
      (u+2*r*Q a b c) (v+2*k*Q d e f) =
      det x y z a b c d e f s t u v := by
  unfold det pol base Q
  grind only

theorem same_bound (p q x y z : R)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x ≤ gain p x y z * gain q x y z - base x y z * (p-q)^2 := by
  rw [same]
  have h1 : 0 ≤ 1-p := by grind
  have h2 : 0 ≤ 1-q := by grind
  have h3 : 0 ≤ (1-(p-q))*(1+(p-q)) :=
    OrderedRing.mul_nonneg (by grind) (by grind)
  have h4 : 0 ≤ 1-(p-q)^2 := by grind
  have : 0 ≤ x*(1-(p-q)^2)+y*(2*(1-p)*(1-q))+z*(2*p*q) := by nn
  have := sq (x+(1-p)*(1-q)*y+p*q*z)
  grind

theorem different_bound (p q x y z : R)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    :
    x*cost p q+y*cost q p+z*(p*q)^2 ≤
      gain p x y z * gain q y x z - base x y z * (area p q)^2 := by
  rw [different]
  obtain ⟨ha,hb⟩ := area_bounds p q hp hq hp' hq'
  have hc : 0 ≤ 1-area p q := by grind
  have : 0 ≤ 2*area p q*(1-area p q) := by nn
  have := sq (-(1-q)*x-(1-p)*y+p*q*z-(1-area p q))
  grind

theorem absorb (d s f k h j r : R)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (hh : 0 < h) (hf : j ≤ f)
    (hb : k ≤ h*j) (hs : h*(s-r) ≤ d) :
    s*k ≤ d*f+r*k := by
  have h0 : 0 ≤ h := by grind
  have h1 := OrderedRing.mul_nonneg h0 (show 0 ≤ f-j by grind)
  have h2 := OrderedRing.mul_nonneg hd (show 0 ≤ h*f-k by grind)
  have h3 := OrderedRing.mul_nonneg hk (show 0 ≤ d-h*(s-r) by grind)
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos hh (show 0 < s*k-(d*f+r*k) by grind)
  grind

theorem join_bound (f g l k s t d e h j r q : R)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hh : 0 < h) (hj : 0 < j)
    (hf : h ≤ f) (hg : j ≤ g) (hk : 0 ≤ k) (hb : k ≤ h*j)
    (hs : h*(s-r) ≤ d) (ht : j*(t-q) ≤ e)
    (hi : (r+q)*k ≤ f*g-l*k) :
    0 ≤ (f+d)*(g+e)-(l+s+t)*k := by
  apply glue _ _ _ _ _ _ _ _ (r*k) (q*k) hd he
  · exact absorb d s g k h j r hd hk hh hg hb hs
  · exact absorb e t f k j h q he hk hj hf (by grind) ht
  · grind

theorem four_terms (x y z w a b : R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ x + a*y + b*z + a*b*w := by nn

end Nine
