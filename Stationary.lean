import Std

/-!
# Simultaneous scalar bounds at a maximum of the covariance

An entry carries a marginal p, signed covariances A,B and an upper
bound E on (A+B)^2/p. The local hypotheses are the signs in the four
relevant deletion and contraction laws, after stationarity and clearing
denominators. The global hypothesis is the augmented covariance cost.
The probability and log-concavity arguments establishing these hypotheses
are given separately in the paper.
-/
namespace ForestStationary
open Lean.Grind Std

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

structure Entry (R : Type) where
  p : R
  A : R
  B : R
  E : R

structure Valid (s : R) (x : Entry R) : Prop where
  pos : 0 < x.p
  bound : x.p ≤ 1
  left : s^2*x.A ≤ x.B
  right : s^2*x.B ≤ x.A
  on : (s*x.p)^2 ≤ x.A*x.B
  off : (s*(1-x.p))^2 ≤ x.A*x.B
  cost : (x.A+x.B)^2 ≤ x.p*x.E

private theorem cancel (a b t : R) (ht : 0 < t) (h : a*t ≤ b*t) : a ≤ b := by
  apply Classical.byContradiction
  intro h'
  have hlt : b < a := by grind
  have := OrderedRing.mul_lt_mul_of_pos_right hlt ht
  grind

private theorem sqrt_bound (A B z : R) (h : 0 ≤ A+B) (hh : z^2 ≤ A*B) :
    2*z ≤ A+B := by
  have hsq : 0 ≤ (A-B)^2 := OrderedRing.sq_nonneg
  apply Classical.byContradiction
  intro h'
  have hp : 0 < (2*z-A-B)*(2*z+A+B) := OrderedRing.mul_pos (by grind) (by grind)
  grind

theorem entry_bounds (s : R) (hs : 0 ≤ s) (hs' : s^2 < 1)
    (x : Entry R) (hx : Valid s x) :
    2*s*x.p ≤ x.A+x.B ∧ 2*s*(1-x.p) ≤ x.A+x.B ∧ 2*s^2 ≤ x.E := by
  obtain ⟨hp,hp',hA,hB,h₁,h₂,hE⟩ := hx
  have hn := cancel 0 (x.A+x.B) (1-s^2) (by grind) (by grind)
  have h := sqrt_bound _ _ _ hn h₁
  have k := sqrt_bound _ _ _ hn h₂
  have he : 2*s^2 ≤ x.E := by
    apply cancel _ _ x.p hp
    have ht : 0 ≤ (x.A+x.B-2*s*x.p)*(x.A+x.B) :=
      OrderedRing.mul_nonneg (by grind) hn
    have hv : 0 ≤ (x.A+x.B-s)*(2*s*x.p) :=
      OrderedRing.mul_nonneg (by grind) (OrderedRing.mul_nonneg (by grind) (by grind))
    grind
  grind

def count (L : List (Entry R)) : R := (L.map (fun _ => (1 : R))).sum
def H (L : List (Entry R)) := (L.map (fun x => x.A+x.B)).sum
def P (L : List (Entry R)) := (L.map Entry.p).sum
def E (L : List (Entry R)) := (L.map Entry.E).sum

theorem aggregate (s : R) (hs : 0 ≤ s) (hs' : s^2 < 1)
    (L : List (Entry R)) (hL : ∀ x ∈ L, Valid s x) :
    let m : R := count L
    0 ≤ m ∧ P L ≤ m ∧ 2*s*P L ≤ H L ∧ 2*s*(m-P L) ≤ H L ∧ 2*m*s^2 ≤ E L := by
  induction L with
  | nil => simp [H,P,E,count]; grind
  | cons x L ih =>
    have hx := hL x (by simp)
    have hp := hx.bound
    have h := entry_bounds s hs hs' x hx
    have hrest := ih (fun y hy => hL y (by simp [hy]))
    simp only [P,H,E,count,List.map_cons,List.sum_cons] at hrest ⊢
    grind

private theorem extra (m p h d s : R) (hm : 0 ≤ m) (hp : p ≤ m)
    (hs : 0 ≤ s) (hh : 2*s*p ≤ h) (hh' : 2*s*(m-p) ≤ h)
    (hd : (h-1-s^2)^2 ≤ (m+1-p)*d) (hl : 1+s^2 ≤ m*s) :
    2*(m*s-1-s^2)^2 ≤ (m+2)*d := by
  have hsq : 0 ≤ s^2 := OrderedRing.sq_nonneg
  have hdiff : 0 ≤ (m+2)*(h-1-s^2)-2*(m+1-p)*(m*s-1-s^2) := by
    by_cases hq : 0 ≤ m-2*p
    · have h₁ := OrderedRing.mul_nonneg hq (show 0 ≤ 2*s+1+s^2 by grind)
      have h₂ := OrderedRing.mul_nonneg (show 0 ≤ m+2 by grind)
        (show 0 ≤ h-2*s*(m-p) by grind)
      grind
    · have h₁ := OrderedRing.mul_nonneg (show 0 ≤ 2*p-m by grind)
        (show 0 ≤ m*s-1-s^2 by grind)
      have h₂ := OrderedRing.mul_nonneg (show 0 ≤ m+2 by grind)
        (show 0 ≤ h-m*s by grind)
      grind
  apply cancel _ _ (m+1-p) (by grind)
  have h₁ := OrderedRing.mul_nonneg hdiff (show 0 ≤ m*s-1-s^2 by grind)
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ m+2 by grind)
    (show 0 ≤ (m+1-p)*d-(h-1-s^2)^2 by grind)
  have h₃ := OrderedRing.mul_nonneg (show 0 ≤ m+2 by grind)
    (OrderedRing.mul_nonneg (show 0 ≤ h-1-s^2 by grind) (show 0 ≤ h-m*s by grind))
  grind

/-- Denominator-free estimate, separated according to the positive part.
Here s² is the maximum scaled covariance and m is the background size. -/
theorem estimate (s : R) (hs : 0 ≤ s) (hs' : s^2 < 1)
    (L : List (Entry R)) (hL : ∀ x ∈ L, Valid s x) (d : R)
    (hd : (H L-1-s^2)^2 ≤ ((count L)+1-P L)*d)
    (hc : E L + d ≤ 1-s^4) :
    let m : R := count L
    2*m*s^2 ≤ 1-s^4 ∧
    (1+s^2 ≤ m*s → 2*(m*s-1-s^2)^2 ≤ (m+2)*(1-s^4-2*m*s^2)) := by
  obtain ⟨hm,hp,hh,hh',he⟩ := aggregate s hs hs' L hL
  have hsquare : 0 ≤ (H L-1-s^2)^2 := OrderedRing.sq_nonneg
  have hn := cancel 0 d ((count L)+1-P L) (by grind) (by grind)
  refine ⟨by grind, ?_⟩
  intro h
  have h₁ := extra _ _ _ _ _ hm hp hs hh hh' hd h
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ (count L)+2 by grind)
    (show 0 ≤ 1-s^4-2*(count L)*s^2-d by grind)
  grind

end ForestStationary

namespace ForestStationary
open Lean.Grind Std

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The refined estimate beats 81/80 for an extremal graph
with at least 98 background edges. -/
theorem threshold (m s : R) (hm : 98 ≤ m) (hs : 0 ≤ s)
    (ha : 2*m*s^2 ≤ 1-s^4)
    (hb : 1+s^2 ≤ m*s → 2*(m*s-1-s^2)^2 ≤ (m+2)*(1-s^4-2*m*s^2)) :
    323*s^2 < 1 := by
  apply Classical.byContradiction
  intro h
  have ht : 0 ≤ s^2 := OrderedRing.sq_nonneg
  have ht' : 0 ≤ (s^2)^2 := OrderedRing.sq_nonneg
  have h1 : 139 ≤ 2500*s := by
    apply Classical.byContradiction
    intro hsmall
    have := OrderedRing.mul_nonneg (show 0 ≤ 139-2500*s by grind)
      (show 0 ≤ 139+2500*s by grind)
    grind
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ m-98 by grind) ht
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ m by grind) (show 0 ≤ 2500*s-139 by grind)
  have hl : 111*(m+2) ≤ 2500*(m*s-1-s^2) := by grind
  have h4 := hb (by grind)
  have h5 := OrderedRing.mul_nonneg (show 0 ≤ 2500*(m*s-1-s^2)-111*(m+2) by grind)
    (show 0 ≤ 2500*(m*s-1-s^2)+111*(m+2) by grind)
  have h6 := OrderedRing.mul_nonneg (show 0 ≤ m+2 by grind)
    (show 0 ≤ 323*(2*m*s^2+s^4)-196 by grind)
  have h7 := OrderedRing.mul_nonneg (show 0 ≤ m+2 by grind)
    (show 0 ≤ m-98 by grind)
  grind

theorem ratio_numerical :
    (162 : Rat)^2/161^2 < 81/80 := by decide +kernel

end ForestStationary
