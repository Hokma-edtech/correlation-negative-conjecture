import Std

/-!
# Algebra of attaching an external graph to four ports

The graph inputs are the normalized counting formulas and the signs of
the entries and principal minors of the attachment response. Denominators
in the quotient and product rules are cleared. These proofs do not assume
that the modified table has a graphical realization.
-/

namespace PortTests
open Lean.Grind Std
variable {K : Type} [CommRing K]

def e2 (x y z : K) := x*y+x*z+y*z
def triple (T x y z : K) := T - e2 x y z
def pairing (P x y : K) := x*y-P
def mix (t x y : K) := (1-t)*x+t*y

theorem mix_triple (t T x y z U a b c : K) :
    triple (mix t T U) (mix t x a) (mix t y b) (mix t z c) =
      mix t (triple T x y z) (triple U a b c) +
        t*(1-t)*e2 (a-x) (b-y) (c-z) := by
  unfold mix triple e2
  grind only

theorem mix_pairing (t P x y U a b : K) :
    pairing (mix t P U) (mix t x a) (mix t y b) =
      mix t (pairing P x y) (pairing U a b) + t*(1-t)*(-(a-x)*(b-y)) := by
  unfold mix pairing
  grind only

/-- The changes of the three single-pair masses come from the rows
and the off-diagonal entry of a two-by-two attachment matrix. -/
theorem cone (a b c : K) : e2 (a+b) (c+b) (-b) = a*c-b^2 := by
  unfold e2
  grind only

/-- The two tests when precisely two ports are selected. -/
theorem two_ports (T P x y z u t y' z' u' : K) :
    triple (T+t*(y'+z')) (x+t) y z =
      triple T x y z + t*(y'+z'-(y+z)) ∧
    pairing (P+t*u') (x+t) u = pairing P x u + t*(u-u') := by
  unfold triple pairing e2
  constructor <;> grind only

/-- The labels x,p,q,r,s denote cd,ab,bc,bd,ad. -/
def sigma (T P x p q r : K) := T+P-x*(p+q+r)

def sep (x p q r s d : K) :=
  (1+p+q)*(1+s+x)+r*(1+p+q+s+x)+d

/-- Opposite of the derivative of the ratio after clearing its positive
squared denominator. The slopes of its numerator and denominator are x
and 1+s+r+x. -/
theorem quotient (T P x p q r s d : K) :
    (x+T+P)*(1+s+r+x)-x*sep x p q r s d =
      x*(r*(1+r)-d)+(1+s+r+x)*sigma T P x p q r := by
  unfold sigma sep
  grind only

theorem sigma_change (T P x p q r t p' q' r' : K) :
    sigma (T+t*(q'+r')) (P+t*p') (x+t) p q r =
      sigma T P x p q r + t*((p'+q'+r')-(p+q+r)) := by
  unfold sigma
  grind only

/-- Here D is the discrete mass, E its derivative, primes denote normalized
counts after contraction and a,b,c are the derivatives of x,y,z. -/
theorem triple_rule (D E U x y z x' y' z' a b c : K)
    (ha : D*a = E*(x'-x)) (hb : D*b = E*(y'-y)) (hc : D*c = E*(z'-z)) :
    E*(E*U-E*e2 x y z-D*(a*(y+z)+b*(x+z)+c*(x+y))) =
      E^2*triple U x' y' z'+D^2*e2 a b c := by
  unfold triple e2
  have h : D^2*(a*b+a*c+b*c) = (D*a)*(D*b)+(D*a)*(D*c)+(D*b)*(D*c) := by
    grind only
  rw [h, ha, hb, hc]
  have h1 : D*(a*(y+z)+b*(x+z)+c*(x+y)) =
      D*a*(y+z)+D*b*(x+z)+D*c*(x+y) := by grind only
  rw [h1, ha, hb, hc]
  grind only

theorem pairing_rule (D E U x y x' y' a b : K)
    (ha : D*a = E*(x'-x)) (hb : D*b = E*(y'-y)) :
    E*(E*x*y+D*(a*y+x*b)-E*U) =
      E^2*pairing U x' y'+D^2*(-a*b) := by
  unfold pairing
  rw [show D^2*(-a*b) = -(D*a)*(D*b) by grind only,
      show D*(a*y+x*b) = D*a*y+x*(D*b) by grind only, ha, hb]
  grind only

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem mixture_sign (t F G H : K)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hf : 0 ≤ F) (hg : 0 ≤ G) (hh : 0 ≤ H) :
    0 ≤ mix t F G + t*(1-t)*H := by
  have hu : 0 ≤ 1-t := by grind
  have := OrderedRing.mul_nonneg hu hf
  have := OrderedRing.mul_nonneg ht hg
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ht hu) hh
  unfold mix
  grind

theorem cone_sign (a b c L V : K)
    (h : b^2 ≤ a*c) (hl : 0 ≤ L) (hv : 0 ≤ V) :
    0 ≤ e2 (a+b) (c+b) (-b) ∧ 0 ≤ -L*(-V) := by
  rw [cone]
  have := OrderedRing.mul_nonneg hl hv
  grind

theorem two_ports_sign (T P x y z u t y' z' u' : K)
    (ht : 0 ≤ t) (hc : y+z ≤ y'+z') (hu : u' ≤ u)
    (h1 : 0 ≤ triple T x y z) (h2 : 0 ≤ pairing P x u) :
    0 ≤ triple (T+t*(y'+z')) (x+t) y z ∧ 0 ≤ pairing (P+t*u') (x+t) u := by
  obtain ⟨ha,hb⟩ := two_ports T P x y z u t y' z' u'
  have := OrderedRing.mul_nonneg ht (show 0 ≤ y'+z'-(y+z) by grind)
  have := OrderedRing.mul_nonneg ht (show 0 ≤ u-u' by grind)
  grind

theorem sigma_sign (T P x p q r t p' q' r' : K)
    (ht : 0 ≤ t) (h : 0 ≤ sigma T P x p q r) (hr : p+q+r ≤ p'+q'+r') :
    0 ≤ sigma (T+t*(q'+r')) (P+t*p') (x+t) p q r := by
  rw [sigma_change]
  have := OrderedRing.mul_nonneg ht (show 0 ≤ (p'+q'+r')-(p+q+r) by grind)
  grind

theorem quotient_sign (T P x p q r s d : K)
    (hx : 0 ≤ x) (hR : 0 ≤ 1+s+r+x) (hd : d ≤ r)
    (h : 0 ≤ sigma T P x p q r) :
    0 ≤ (x+T+P)*(1+s+r+x)-x*sep x p q r s d := by
  rw [quotient]
  have hr : 0 ≤ r^2 := OrderedRing.sq_nonneg
  have := OrderedRing.mul_nonneg hx (show 0 ≤ r*(1+r)-d by grind)
  have := OrderedRing.mul_nonneg hR h
  grind

/-- This sign applies to the two product rules with H the corresponding
quadratic in the slopes and F the defect after contraction. -/
theorem drift (D E F H v : K) (he : 0 < E) (hf : 0 ≤ F) (hh : 0 ≤ H)
    (hv : E*v = E^2*F+D^2*H) : 0 ≤ v := by
  have := OrderedRing.mul_nonneg (show 0 ≤ E^2 from OrderedRing.sq_nonneg) hf
  have := OrderedRing.mul_nonneg (show 0 ≤ D^2 from OrderedRing.sq_nonneg) hh
  apply Classical.byContradiction
  intro hbad
  have := OrderedRing.mul_pos he (show 0 < -v by grind)
  grind


section HalfLine
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

/-- A graph supplies the sign of the quotient derivative at every
nonnegative additional pin t. An explicit adverse t would disprove it
if sigma were negative. -/
theorem sigma_of_shifts (T P x p q r s d : R)
    (h : ∀ t : R, 0 ≤ t →
      0 ≤ (x+T+P)*(1+(s+t)+r+x)-x*sep x p q r (s+t) d) :
    0 ≤ sigma T P x p q r := by
  let z := -sigma T P x p q r
  let u := x*(r*(1+r)-d)+(1+s+r+x)*sigma T P x p q r
  have hu : 0 ≤ u := by
    have h0 := h 0 (by grind)
    rw [quotient] at h0
    dsimp only [u]
    grind
  apply Classical.byContradiction
  intro hn
  have hz : 0 < z := by dsimp only [z]; grind
  have hi : z⁻¹*z = 1 := Field.inv_mul_cancel (by grind)
  have hp : 0 ≤ z⁻¹ := by
    apply Classical.byContradiction
    intro hbad
    have := OrderedRing.mul_pos (show 0 < -(z⁻¹) by grind) hz
    grind
  have ha := h ((u+1)*z⁻¹) (OrderedRing.mul_nonneg (by grind) hp)
  rw [quotient] at ha
  have hb : (u+1)*z⁻¹*sigma T P x p q r = -(u+1) := by
    have := congrArg (fun t => (u+1)*t) hi
    have hz' : sigma T P x p q r = -z := by dsimp only [z]; grind
    rw [hz']
    grind only
  dsimp only [u] at ha hb
  grind

end HalfLine
end PortTests
