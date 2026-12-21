import CutMatching
/-! A matching with one pair of contacts identified. -/
namespace ContractMatching
open Lean.Grind Std RankOneCut
variable {R : Type} [CommRing R]

def A (x : R) := 2*(7*x^3-4*x^2+22*x+8)
def B (x : R) := 18*x*(2+2*x-x^2)
def C (x : R) := 36*x*(1-x^2)
def Q (x u v : R) := 9*x*(1-u)*(1-v)-2*(2+x)*u*v
def J (x : R) := 4-2*x^2
def T (x u : R) := 2*u+x
def W (x : R) := x*(9-6*x-8*x^2)

theorem normalization (x u v : R) :
    18*x*T x u*T x v - J x * Q x u v =
    A x * (u*v) + B x * (u+v) - C x := by
  unfold T J Q A B C
  grind only

theorem certA (x : R) :
    C x*(3*(2+x))-A x*W x =
    2*x*(56*x^5+10*x^4+35*x^3+60*x^2+(8*x-6)^2) := by
  unfold W A C
  grind only

theorem certB (x : R) :
    C x*(3*x*(3+2*x))-B x*W x =
    18*x^3*(2*x+3)*(2+x+4*x*(1-x)) := by
  unfold W B C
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


set_option maxHeartbeats 1500000 in
theorem cut_lower (x a c d f u v : R)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u ≤ a) (hd : v ≤ d)
    (hc : 0 ≤ c) (hf : 0 ≤ f) (hc' : 3*c ≤ 1) (hf' : 3*f ≤ 1) :
    3*(2+x)*(u*v)+3*x*(3+2*x)*(u+v)-W x ≤ 3*gain x a 1 c d 1 f := by
  have ha' : 0 ≤ a := by grind
  have hd' : 0 ≤ d := by grind
  have h1 : 0 ≤ a-u := by grind
  have h2 : 0 ≤ d-v := by grind
  have h3 : 0 ≤ 1-3*c := by grind
  have h4 : 0 ≤ 1-3*f := by grind
  have hp : 0 ≤
      9*((2+x)*((a-u)*d+u*(d-v))+x*(3+2*x)*((a-u)+(d-v))+x^3*(a*f+c*d))+
      x*((12*x^2)*(1-3*c)*(1-3*f)+
        (3*x^2+6*x^3)*((1-3*c)*(3*f)+(3*c)*(1-3*f))+
        (8*x^3+x^4)*(3*c)*(3*f)) := by nn
  unfold gain W
  grind

set_option maxHeartbeats 1500000 in
theorem negative_certificate (x u v : R)
    (hx : 0 < x) (hx1 : x < 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 3*(2+x)*(u*v)+3*x*(3+2*x)*(u+v) < W x) :
    18*x*T x u*T x v < J x * Q x u v := by
  have hx0 : 0 ≤ x := by grind
  have h1 : 0 ≤ u*v := by nn
  have h2 : 0 ≤ u+v := by nn
  have h3 : 0 ≤ 3*(2+x)*(u*v)+3*x*(3+2*x)*(u+v) := by nn
  have h4 : 0 < C x := by
    unfold C
    have h4a := OrderedRing.mul_pos hx (show 0 < 1-x^2 from by
      have := OrderedRing.mul_pos (show 0 < 1-x by grind) (show 0 < 1+x by grind)
      grind)
    grind
  have hsq : 0 ≤ (8*x-6)^2 := by
    by_cases h : 0 ≤ 8*x-6
    · nn
    · have : 0 ≤ 6-8*x := by grind
      have : 0 ≤ (6-8*x)^2 := by nn
      grind
  have hx2 : 0 ≤ 1-x := by grind
  have h5 : 0 ≤ 2*x*(56*x^5+10*x^4+35*x^3+60*x^2+(8*x-6)^2) := by nn
  have h6 : 0 ≤ 18*x^3*(2*x+3)*(2+x+4*x*(1-x)) := by nn
  rw [← certA] at h5
  rw [← certB] at h6
  have h7 := CutMatching.compare (A x) (B x) (C x) (3*(2+x)) (3*x*(3+2*x)) (W x)
    (u*v) (u+v) h1 h2 h4 (by grind) (by grind) (by grind) h
  have := normalization x u v
  grind

theorem match_negative (x u v j r s z : R)
    (hx : 0 < x) (hx1 : x < 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 3*(2+x)*(u*v)+3*x*(3+2*x)*(u+v) < W x)
    (hj : J x ≤ j) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr' : r ≤ T x u) (hs' : s ≤ T x v)
    (hz : Q x u v ≤ 18*z) : x*r*s < j*z := by
  have hx0 : 0 ≤ x := by grind
  have hJ : 0 ≤ J x := by
    have := OrderedRing.mul_pos (show 0 < 1-x by grind) (show 0 < 1+x by grind)
    unfold J
    grind
  have hj0 : 0 ≤ j := by grind
  have h1 := negative_certificate x u v hx hx1 hu hv h
  have h2 : 0 ≤ T x u := by grind
  have h3 : 0 ≤ T x v := by grind
  have h4 : 0 ≤ 18*x*T x u*T x v := by nn
  have hq : 0 ≤ Q x u v := by
    by_cases hp : 0 ≤ Q x u v
    · exact hp
    · have := OrderedRing.mul_nonneg hJ (show 0 ≤ -Q x u v by grind)
      grind
  have := OrderedRing.mul_nonneg (show 0 ≤ j-J x by grind) hq
  have := OrderedRing.mul_nonneg hj0 (show 0 ≤ 18*z-Q x u v by grind)
  have ht : 0 ≤ T x u-r := by grind
  have hw : 0 ≤ T x v-s := by grind
  have : 0 ≤ x*((T x u-r)*s+T x u*(T x v-s)) := by nn
  grind

theorem cut_to_matching (x a c d f u v j r s z : R)
    (hx : 0 < x) (hx1 : x < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : u ≤ a) (hd : v ≤ d)
    (hc : 0 ≤ c) (hf : 0 ≤ f) (hc' : 3*c ≤ 1) (hf' : 3*f ≤ 1)
    (h : gain x a 1 c d 1 f < 0)
    (hj : J x ≤ j) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hr' : r ≤ T x u) (hs' : s ≤ T x v)
    (hz : Q x u v ≤ 18*z) : x*r*s < j*z := by
  have := cut_lower x a c d f u v (by grind) hu hv ha hd hc hf hc' hf'
  exact match_negative x u v j r s z hx hx1 hu hv (by grind) hj hr hs hr' hs' hz
end ContractMatching
