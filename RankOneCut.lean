import Std

/-!
# A rank-one cut between two arbitrary networks

The two signatures are (1,u,v), (1,y,z), with derivatives (0,-a,-b),
(0,-d,-e). The wedge coordinates are c = ub-va, f = ye-zd.
The total crossing activity is x.
-/
namespace RankOneCut
open Lean.Grind Std

variable {R : Type} [CommRing R]

def form (x p u v q y z : R) : R :=
  p*((1+x)*q+x^2*y+x^3*z) +
  u*(x^2*q+x^2*(x-2)*y+x^3*(x-3)*z) +
  v*(x^3*q+x^3*(x-3)*y+x^3*(x^2-5*x+3)*z)

def gain (x a b c d e f : R) : R :=
  (x+2)*a*d + x*(2*x+3)*(a*e+b*d) + x^3*(a*f+c*d) +
  x*(4*x^2+2*x-3)*b*e + x^3*(2*x-3)*(b*f+c*e) + x^3*(x^2-4*x+6)*c*f

set_option maxHeartbeats 2000000 in
theorem mixed (x u v y z a b d e : R) :
    form x 0 (-a) (-b) 1 y z * form x 1 u v 0 (-d) (-e) -
    form x 1 u v 1 y z * form x 0 (-a) (-b) 0 (-d) (-e) =
    x^2*gain x a b (u*b-v*a) d e (y*e-z*d) := by
  unfold form gain
  grind only

def L (x : R) : R := 9*(4*x^2+2*x-3)
def M (x : R) : R := 3*(x+3)*(2*x^2+3*x-3)
def H (x : R) : R := (x+3)*(x^3+5*x^2+9*x-9)

theorem interpolate (x a b c d e f w : R) :
    9*gain x a b c d e f =
    (9*x*(2*x+3)*(a*e+b*d)+x*w*b*e) +
    (9*((x+2)*a*d + x^3*(a*f+c*d)) +
      x*((L x-w)*(b-3*c)*(e-3*f) +
         (M x-w)*((b-3*c)*(3*f)+(3*c)*(e-3*f)) +
         (H x-w)*(3*c)*(3*f))) := by
  unfold gain L M H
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

theorem wedge_bounds (u v a b : R) (hu : 3*u ≤ 1) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : v*a ≤ u*b) :
    0 ≤ u*b-v*a ∧ 3*(u*b-v*a) ≤ b := by
  have : 0 ≤ (1-3*u)*b := OrderedRing.mul_nonneg (by grind) hb
  have : 0 ≤ v*a := by nn
  grind

private theorem positive_gain (x a b c d e f w : R)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hb : 3*c ≤ b) (he : 3*f ≤ e)
    (hl : w ≤ L x) (hm : w ≤ M x) (hh : w ≤ H x)
    (hw : 0 ≤ 9*x*(2*x+3)*(a*e+b*d)+x*w*b*e) :
    0 ≤ gain x a b c d e f := by
  have hb' : 0 ≤ b-3*c := by grind
  have he' : 0 ≤ e-3*f := by grind
  have hl' : 0 ≤ L x-w := by grind
  have hm' : 0 ≤ M x-w := by grind
  have hh' : 0 ≤ H x-w := by grind
  have : 0 ≤ 9*gain x a b c d e f := by
    rw [interpolate x a b c d e f w]
    apply add_nn hw
    nn
  grind

theorem threshold (x a b c d e f : R)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hb : 3*c ≤ b) (he : 3*f ≤ e)
    (ht : 9 ≤ x^3+5*x^2+9*x) :
    0 ≤ gain x a b c d e f := by
  have hb' : 0 ≤ b := by grind
  have he' : 0 ≤ e := by grind
  have hh : 0 ≤ H x := by
    unfold H
    apply OrderedRing.mul_nonneg
    · nn
    · grind
  have h2 : 0 ≤ x^2 := by nn
  have hs : 0 ≤ M x ∧ 0 ≤ L x := by
    by_cases h : x ≤ 1
    · have h1 : 0 ≤ 1-x := by grind
      have h3 : 0 ≤ 3-2*x := by grind
      have h4 : 0 ≤ x^2*(1-x)*(x+3) := by nn
      have h5 : 0 ≤ 3*x^2*(3-2*x) := by nn
      unfold M L
      unfold H at hh
      grind
    · have h1 : 0 ≤ x-1 := by grind
      have h4 : 0 ≤ (x-1)*(x+1) := by nn
      unfold M L
      constructor
      · apply OrderedRing.mul_nonneg
        · nn
        · grind
      · grind
  apply positive_gain x a b c d e f 0 hx ha hc hd hf hb he hs.2 hs.1 hh
  nn

theorem all_scales (x a b c d e f : R)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hb : 3*c ≤ b) (he : 3*f ≤ e)
    (ht : b*e ≤ a*e+b*d) :
    0 ≤ gain x a b c d e f := by
  have hb' : 0 ≤ b := by grind
  have he' : 0 ≤ e := by grind
  have hl : -27 ≤ L x := by
    have : 0 ≤ x^2 := by nn
    unfold L
    grind
  have hm : -27 ≤ M x := by
    have : 0 ≤ 6*x^3+27*x^2+18*x := by nn
    unfold M
    grind
  have hh : -27 ≤ H x := by
    have : 0 ≤ x^4+8*x^3+24*x^2+18*x := by nn
    unfold H
    grind
  apply positive_gain x a b c d e f (-27) hx ha hc hd hf hb he hl hm hh
  have ht' : 0 ≤ a*e+b*d-b*e := by grind
  have : 0 ≤ 27*x*(a*e+b*d-b*e)+18*x^2*(a*e+b*d) := by nn
  grind

end RankOneCut
