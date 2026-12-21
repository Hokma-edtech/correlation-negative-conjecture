import Std

/-!
# Tight probe directions at a fixed-vertex extremum
The graph supplies the first-edge path partition and the stationary
Gram representation.  These lemmas prove the per-cell path identity,
linear combination, contraction test, finite row sum implication,
separation obstruction and degree-three conclusion.
-/
namespace TightPairs
open Lean.Grind Std
variable {R : Type} [CommRing R]

theorem probe_polynomial (n a b u t : R) (hs : n+u=a+b) :
    (1+t*a)*(1+t*b)-(1+t*n)*(1+t*u) = t^2*(n-a)*(n-b) := by grind only

theorem first_step (kvj kvk kkj all3 sep3 : R)
    (h : sep3 = 1-kvj-kvk-kkj+2*all3) :
    2*(kkj-all3)=1+kkj-kvk-kvj-sep3 := by grind only

theorem contrast (n a b u in_ ia ib iu jn ja jb ju gn ga gb gu rn ra rb ru : R)
    (en : 2*rn=1+jn-in_-n-gn) (ea : 2*ra=1+ja-ia-a-ga)
    (eb : 2*rb=1+jb-ib-b-gb) (eu : 2*ru=1+ju-iu-u-gu)
    (hs : in_ + iu = ia+ib) :
    2*(rn+ru-ra-rb) = (jn+ju-ja-jb)-(n+u-a-b)-(gn+gu-ga-gb) := by grind only

structure Term (R : Type) where
  w : R
  d : R
  g : R

def row (s : List (Term R)) : R := (s.map (fun t => t.w*(t.d-t.g))).sum

def mass (s : List (Term R)) : R := (s.map Term.w).sum

theorem rearrange (s : List (Term R)) (d : R) :
    (s.map (fun t => t.w*(t.d-d-t.g))).sum = row s - mass s * d := by
  induction s with
  | nil => simp [row, mass]; grind only
  | cons t s ih =>
    simp only [row, mass, List.map_cons, List.sum_cons] at *
    grind only

theorem first_row (s : List (Term R)) (d : R)
    (h : 2*d = (s.map (fun t => t.w*(t.d-d-t.g))).sum) :
    (2+mass s)*d = row s := by
  rw [rearrange] at h
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def valid (s : List (Term R)) : Prop :=
  ∀ t ∈ s, 0 < t.w ∧ t.d=0 ∧ 0 ≤ t.g

theorem row_sign (s : List (Term R)) (h : valid s) :
    0 ≤ mass s ∧ row s ≤ 0 ∧ (0 ≤ row s → ∀ t ∈ s, t.g=0) := by
  induction s with
  | nil => simp [mass, row]
  | cons t s ih =>
    obtain ⟨hw,hd,hg⟩ := h t (by simp)
    obtain ⟨hm,hr,hz⟩ := ih (fun u hu => h u (by simp [hu]))
    have he : row (t::s)=row s-t.w*t.g := by
      simp only [row,List.map_cons,List.sum_cons]; grind only
    have hb : mass (t::s) = t.w+mass s := by simp [mass]
    have ht := OrderedRing.mul_nonneg (show 0 ≤ t.w by grind) hg
    rw [he,hb]
    refine ⟨by grind, by grind, ?_⟩
    intro h0 u hu
    simp only [List.mem_cons] at hu
    rcases hu with hu|hu
    · subst u
      by_cases hzero : t.g=0
      · exact hzero
      · have := OrderedRing.mul_pos hw (show 0 < t.g by grind)
        grind
    · exact hz (by grind) u hu

theorem tight_neighbor (s : List (Term R)) (d : R) (h : valid s) (hd : 0 ≤ d)
    (he : (2+mass s)*d=row s) :
    d=0 ∧ ∀ t ∈ s, t.g=0 := by
  obtain ⟨hm,hr,hz⟩ := row_sign s h
  have hp : (0 : R) < 1 := OrderedRing.zero_lt_one
  have h2 : 0 < 2+mass s := by grind
  have heq : d=0 := by
    by_cases hzero : d=0
    · exact hzero
    · have := OrderedRing.mul_pos h2 (show 0 < d by grind)
      grind
  exact ⟨heq, hz (by grind)⟩

private theorem cancel_pos (a b : R) (ha : 0 < a) (h : a*b=0) : b=0 := by
  by_cases h0 : b=0
  · exact h0
  · by_cases hb : 0 < b
    · have := OrderedRing.mul_pos ha hb
      grind
    · have := OrderedRing.mul_pos ha (show 0 < -b by grind)
      grind

theorem separation (p q r x y z : R) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h1 : p*r*x=0) (h2 : q*r*y=0)
    (ht : z ≤ 2*(x+y)) (hs : 0 < p*q*z) : False := by
  have hx := cancel_pos _ _ (OrderedRing.mul_pos hp hr) h1
  have hy := cancel_pos _ _ (OrderedRing.mul_pos hq hr) h2
  have := OrderedRing.mul_nonneg (show 0 ≤ p*q from
    OrderedRing.mul_nonneg (by grind) (by grind)) (show 0 ≤ -z by grind)
  grind

theorem three_rows (a b c : R) (h1 : a+b=0) (h2 : a+c=0) (h3 : b+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by grind

theorem three_sign (x y d g : R) (hx : 0 < x) (hy : 0 < y)
    (hg : 0 < g) (h : x*y*(d-g)=0) : 0 < d := by
  have := cancel_pos _ _ (OrderedRing.mul_pos hx hy) h
  grind

theorem strict_copy (n a b u t : R) (ha : 0 < a) (hu : 0 < u)
    (ht : 0 < t) (h : a*b<n*u) :
    (n+t*a)*u*(a*b) < n*u*(a*(b+t*u)) := by
  have := OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos ht ha) hu)
    (show 0 < n*u-a*b by grind)
  grind

theorem tight_rows (s t c y z : R) (hs : s+s+c=y) (ht : t+t+c=z+y)
    (hz : 0 ≤ z) : s ≤ t := by grind

theorem weighted_bound (a b s t w : R) (hab : a+b=1) (ha : 0 ≤ a)
    (hst : s ≤ t) (hw : 0 ≤ w)
    (hv : b*s+a*t ≤ a*b*w) :
    s ≤ a*b*w ∧ 4*s ≤ w := by
  have h := OrderedRing.mul_nonneg ha (show 0 ≤ t-s by grind)
  have hx : (a+b)*s=s := by rw [hab]; grind
  have h1 : s ≤ a*b*w := by grind
  have h2 : 0 ≤ (a-b)^2 := OrderedRing.sq_nonneg
  have h3 := OrderedRing.mul_nonneg h2 hw
  have h4 : (a+b)^2*w=w := by rw [hab]; grind
  exact ⟨h1,by grind⟩

end TightPairs
