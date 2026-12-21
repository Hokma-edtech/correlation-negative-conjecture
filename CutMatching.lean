import RankOneCut
/-!
# Replacing a rank-one cut by a matching
The two sides supply normalized derivatives u,v. The proof compares
the mixed log derivatives, after clearing positive denominators.
-/
namespace CutMatching
open Lean.Grind Std RankOneCut
variable {R : Type} [CommRing R]

def A (x : R) := 8*x^4 + 25*x^3 + 30*x^2 + 13*x + 2
def B (x : R) := 12*x^4 + 33*x^3 + 18*x^2 + 3*x
def C (x : R) := 27*x^3 + 18*x^2 + 3*x
def Q (x u v : R) := 3*x*(1-u)*(1-v)-2*(1+2*x)*u*v
def J (x : R) := (1+2*x)*(1+4*x+x^2)
def T (x u : R) := (1+x)*u+x

theorem cyclic_sum (a b c p q r : R) :
    (a*p+b*q+c*r)+(a*q+b*r+c*p)+(a*r+b*p+c*q) =
      (a+b+c)*(p+q+r) := by grind only

theorem normalization (x u v : R) :
    6*x^2*T x u*T x v - J x * Q x u v =
    A x * (u*v) + B x * (u+v) - C x := by
  unfold T J Q A B C
  grind only

theorem certA (x : R) :
    C x*(2+x)-A x*(x*(3-2*x)) =
    2*x^2*(8*x^4+13*x^3+6*x^2+4*x+2) := by
  unfold A C
  grind only

theorem certB (x : R) :
    C x*(x*(3+2*x))-B x*(x*(3-2*x)) =
    6*x^3*(4*x^3+14*x^2+9*x+2) := by
  unfold B C
  grind only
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


theorem cyclic_choice (a b c p q r : R) :
    3*(a*p+b*q+c*r) ≤ (a+b+c)*(p+q+r) ∨
    3*(a*q+b*r+c*p) ≤ (a+b+c)*(p+q+r) ∨
    3*(a*r+b*p+c*q) ≤ (a+b+c)*(p+q+r) := by
  have := cyclic_sum a b c p q r
  grind

set_option maxHeartbeats 1500000 in
theorem cut_lower (x a c d f u v : R)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u ≤ a) (hd : v ≤ d)
    (hc : 0 ≤ c) (hf : 0 ≤ f) (hc' : 3*c ≤ 1) (hf' : 3*f ≤ 1) :
    (2+x)*(u*v)+x*(3+2*x)*(u+v)-x*(3-2*x) ≤ gain x a 1 c d 1 f := by
  have ha' : 0 ≤ a := by grind
  have hd' : 0 ≤ d := by grind
  have h1 : 0 ≤ a-u := by grind
  have h2 : 0 ≤ d-v := by grind
  have h3 : 0 ≤ 1-3*c := by grind
  have h4 : 0 ≤ 1-3*f := by grind
  have hp : 0 ≤
      9*((2+x)*((a-u)*d+u*(d-v))+x*(3+2*x)*((a-u)+(d-v))+x^3*(a*f+c*d))+
      x*((36*x^2)*(1-3*c)*(1-3*f)+
        (27*x^2+6*x^3)*((1-3*c)*(3*f)+(3*c)*(1-3*f))+
        (24*x^2+8*x^3+x^4)*(3*c)*(3*f)) := by nn
  unfold gain
  grind

theorem compare (a b c d e f u v : R)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 < c) (hf : 0 < f)
    (h1 : a*f ≤ c*d) (h2 : b*f ≤ c*e)
    (h3 : d*u + e*v < f) : a*u+b*v < c := by
  have h4 := OrderedRing.mul_nonneg (show 0 ≤ c*d-a*f by grind) hu
  have h5 := OrderedRing.mul_nonneg (show 0 ≤ c*e-b*f by grind) hv
  have h6 := OrderedRing.mul_pos hc (show 0 < f-d*u-e*v by grind)
  by_cases h : a*u+b*v < c
  · exact h
  · have := OrderedRing.mul_nonneg (show 0 ≤ a*u+b*v-c by grind) (show 0 ≤ f by grind)
    grind

set_option maxHeartbeats 1500000 in
theorem negative_certificate (x u v : R)
    (hx : 0 < x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : (2+x)*(u*v)+x*(3+2*x)*(u+v) < x*(3-2*x)) :
    6*x^2*T x u*T x v < J x * Q x u v := by
  have hx0 : 0 ≤ x := by grind
  have h1 : 0 ≤ u*v := by nn
  have h2 : 0 ≤ u+v := by nn
  have h3 : 0 ≤ (2+x)*(u*v)+x*(3+2*x)*(u+v) := by nn
  have h4 : 0 < C x := by
    unfold C
    have h4a : 0 ≤ 27*x^3+18*x^2 := by nn
    grind
  have h5 : 0 ≤ 2*x^2*(8*x^4+13*x^3+6*x^2+4*x+2) := by nn
  have h6 : 0 ≤ 6*x^3*(4*x^3+14*x^2+9*x+2) := by nn
  rw [← certA] at h5
  rw [← certB] at h6
  have h7 := compare (A x) (B x) (C x) (2+x) (x*(3+2*x)) (x*(3-2*x))
    (u*v) (u+v) h1 h2 h4 (by grind) (by grind) (by grind) h
  have := normalization x u v
  grind

theorem match_negative (x u v j r s z : R)
    (hx : 0 < x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : (2+x)*(u*v)+x*(3+2*x)*(u+v) < x*(3-2*x))
    (hj : J x ≤ j) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr' : r ≤ T x u) (hs' : s ≤ T x v)
    (hz : Q x u v ≤ 6*z) : x^2*r*s < j*z := by
  have hx0 : 0 ≤ x := by grind
  have hJ : 0 ≤ J x := by unfold J; nn
  have hj0 : 0 ≤ j := by grind
  have h1 := negative_certificate x u v hx hu hv h
  have h2 : 0 ≤ T x u := by grind
  have h3 : 0 ≤ T x v := by grind
  have h4 : 0 ≤ 6*x^2*T x u*T x v := by nn
  have hq : 0 ≤ Q x u v := by
    by_cases hp : 0 ≤ Q x u v
    · exact hp
    · have := OrderedRing.mul_nonneg hJ (show 0 ≤ -Q x u v by grind)
      grind
  have := OrderedRing.mul_nonneg (show 0 ≤ j-J x by grind) hq
  have := OrderedRing.mul_nonneg hj0 (show 0 ≤ 6*z-Q x u v by grind)
  have ht : 0 ≤ T x u-r := by grind
  have hw : 0 ≤ T x v-s := by grind
  have : 0 ≤ x^2*((T x u-r)*s+T x u*(T x v-s)) := by nn
  grind

theorem cut_to_matching (x a c d f u v j r s z : R)
    (hx : 0 < x) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u ≤ a) (hd : v ≤ d)
    (hc : 0 ≤ c) (hf : 0 ≤ f) (hc' : 3*c ≤ 1) (hf' : 3*f ≤ 1)
    (h : gain x a 1 c d 1 f < 0)
    (hj : J x ≤ j) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr' : r ≤ T x u) (hs' : s ≤ T x v)
    (hz : Q x u v ≤ 6*z) : x^2*r*s < j*z := by
  have := cut_lower x a c d f u v (by grind) hu hv ha hd hc hf hc' hf'
  exact match_negative x u v j r s z hx hu hv (by grind) hj hr hs hr' hs' hz
end CutMatching
