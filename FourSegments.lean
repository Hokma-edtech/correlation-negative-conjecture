import Mixture

/-! Harmonic splits and binary tests for four-vertex supports. -/
namespace FourSegments
open Lean.Grind Std

variable {R : Type} [CommRing R]

theorem normalized (u v x m a rho s t c d : R)
    (h : x = rho*m + s*c + t*d) (ha : (u-v)*a=x-v*m) :
    (u-v)*a = (rho-v)*m+s*c+t*d := by
  rw [ha,h]
  grind only

/-- Component sums for a prescribed forest after removing the split vertices. -/
structure Part (R : Type) where
  a : R
  b : R

def base : List (Part R) → R
  | [] => 1
  | x :: l => (1+x.a+x.b)*base l

def split (u v : R) : List (Part R) → R
  | [] => 1
  | x :: l => (1+x.a+x.b)*split u v l +
      (u*x.a+v*x.b)*((1-u)*x.a+(1-v)*x.b)*base l

/-- The sum ranges over components. Taking f = Part.a or f = Part.b gives
the directional derivative of the merged partition function. -/
def probe (f : Part R → R) : List (Part R) → R
  | [] => 0
  | x :: l => (1+x.a+x.b)*probe f l + f x * base l

def total (f : Part R → R) : List (Part R) → R
  | [] => 0
  | x :: l => f x + total f l

def k (u v a b : R) :=
  1-(u-v)^2+u*(1-u)*a+v*(1-v)*b

theorem component_identity (l : List (Part R)) (u v : R) :
    split u v l =
      k u v (total Part.a l) (total Part.b l) * base l +
      (u-v)^2 * split 1 0 l -
      u*(1-u) * probe Part.a l - v*(1-v) * probe Part.b l := by
  induction l with
  | nil => simp only [split, total, base, probe, k]; grind only
  | cons x l ih =>
    simp only [split, base, total, probe]
    rw [ih]
    unfold k
    grind only

def diff (A B C D : R) := B*C-A*D

/-- A,B are the unmarked and merged masses, C,D the same masses
with the opposite mark forced. The scalar K is common to both states. -/
theorem decomposition (A B C D A₀ C₀ Ba Da Bb Db u v K : R)
    (hA : A = K*B+(u-v)^2*A₀-u*(1-u)*Ba-v*(1-v)*Bb)
    (hC : C = K*D+(u-v)^2*C₀-u*(1-u)*Da-v*(1-v)*Db) :
    diff A B C D = (u-v)^2*diff A₀ B C₀ D +
      u*(1-u)*diff B Ba D Da + v*(1-v)*diff B Bb D Db := by
  rw [hA,hC]
  unfold diff
  grind only

/-- Wedge polarization on a simplex of splits. -/
theorem interpolate (a b c x y : R) (h : x+y=1) :
    (x^2*a+x*y*(4*b-a-c)+y^2*c) =
        x*(2*x-1)*a + 4*x*y*b + y*(2*y-1)*c := by
  have H : y = 1-x := by grind only
  rw [H]
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem nonnegative (A B C D A₀ C₀ Ba Da Bb Db u v K : R)
    (hA : A = K*B+(u-v)^2*A₀-u*(1-u)*Ba-v*(1-v)*Bb)
    (hC : C = K*D+(u-v)^2*C₀-u*(1-u)*Da-v*(1-v)*Db)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (h0 : 0 ≤ diff A₀ B C₀ D) (ha : 0 ≤ diff B Ba D Da)
    (hb : 0 ≤ diff B Bb D Db) :
    0 ≤ diff A B C D := by
  rw [decomposition _ _ _ _ _ _ _ _ _ _ _ _ _ hA hC]
  have := OrderedRing.mul_nonneg (show 0 ≤ (u-v)^2 from OrderedRing.sq_nonneg) h0
  have := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg hu (show 0 ≤ 1-u by grind)) ha
  have := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg hv (show 0 ≤ 1-v by grind)) hb
  grind

open ForestMixture
structure Triple where
  a : Int
  b : Int
  c : Int

def test (t : Triple) : Bool :=
  decide (0 < t.a ∧ 0 < t.c ∧ t.b*t.b ≤ 4*t.a*t.c)

theorem integer_form (t : Triple) (h : test t = true) (x y : Nat) :
    0 ≤ form t.a (-t.b) t.c x y := by
  simp only [test, decide_eq_true_eq] at h
  apply (form_iff _ _ _).mpr _ x y
  exact ⟨by omega, by omega, Or.inr (by rw [Int.neg_mul_neg]; exact h.2.2)⟩

/-- The two positive monomials x,y flank z. Splitting their coefficients
by their multiplicities takes place before this estimate. -/
theorem absorb (a b c x y z : R) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : b*b ≤ 4*a*c)
    (hm : z*z = x*y) : 0 ≤ a*x - b*z + c*y := by
  have hn := OrderedRing.mul_nonneg (show 0 ≤ 4*a*c-b*b by grind)
    (OrderedRing.mul_nonneg hx hy)
  have ha' := OrderedRing.mul_nonneg ha hx
  have hc' := OrderedRing.mul_nonneg hc hy
  have hq : 0 ≤ (a*x-c*y)^2 := OrderedRing.sq_nonneg
  have id : (a*x+c*y)^2 - (b*z)^2 = (a*x-c*y)^2+(4*a*c-b*b)*(x*y) := by
    grind only
  by_cases he : a*x+c*y < b*z
  · have h := OrderedRing.mul_pos (show 0 < b*z-(a*x+c*y) by grind)
      (show 0 < b*z+(a*x+c*y) by grind)
    grind
  · grind

end FourSegments
