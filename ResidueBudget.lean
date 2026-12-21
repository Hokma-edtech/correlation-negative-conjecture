import Std

/-!
# Imaginary diagonal in the residue form

A list stores pairs of positive eigenvalues and imaginary diagonal entries.
We prove a sufficient inequality for its contribution together with one
negative eigenvalue, over any linearly ordered commutative ring.
-/
namespace ResidueBudget
open Lean.Grind Std

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def mass (l : List (R × R)) : R := (l.map Prod.fst).sum
def count (l : List (R × R)) : R := (l.map fun _ => (1 : R)).sum
def linear (l : List (R × R)) : R := (l.map fun p => p.1*p.2).sum
def diagonal (l : List (R × R)) : R :=
  (l.map fun p => p.1*(1+2*p.1)*p.2^2).sum

private theorem cancel (a b : R) (ha : 0 < a) (hab : 0 ≤ a*b) : 0 ≤ b := by
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos ha (show 0 < -b by grind)
  grind

private theorem point (a x z k m : R) (ha : 0 ≤ a) :
    0 ≤ (k+2*m)^2 * (a*(1+2*a)*x^2 - 2*z*a*x) + (k^2*a+2*m^2)*z^2 := by
  apply cancel (1+2*a) _ (by grind)
  have h₁ := OrderedRing.mul_nonneg ha
      (show 0 ≤ ((k+2*m)*((1+2*a)*x-z))^2 from OrderedRing.sq_nonneg)
  have h₂ : 0 ≤ ((k*a-m)*z)^2 := OrderedRing.sq_nonneg
  grind

private theorem sum_point (l : List (R × R)) (z k m : R)
    (h : ∀ p ∈ l, 0 ≤ p.1) :
    0 ≤ (k+2*m)^2 * (diagonal l - 2*z*linear l) +
        (k^2 * mass l + 2*m^2 * count l)*z^2 := by
  induction l with
  | nil => simp [diagonal, linear, mass, count]; grind
  | cons p l ih =>
    have hs := ih (fun q hq => h q (by simp [hq]))
    have hp := point p.1 p.2 z k m (h p (by simp))
    simp only [diagonal, linear, mass, count, List.map_cons, List.sum_cons] at hs ⊢
    grind

private theorem lower (l : List (R × R)) (z k m : R)
    (h : ∀ p ∈ l, 0 ≤ p.1) (hk : k = count l) (hm : m = mass l)
    (hpos : 0 < k+2*m) :
    0 ≤ (k+2*m) * (diagonal l - 2*z*linear l) + k*m*z^2 := by
  apply cancel _ _ hpos
  have hs := sum_point l z k m h
  rw [← hk, ← hm] at hs
  grind

private theorem nonnegative (l : List (R × R)) (h : ∀ p ∈ l, 0 ≤ p.1) :
    0 ≤ count l ∧ 0 ≤ mass l := by
  induction l with
  | nil => simp [mass, count]
  | cons p l ih =>
    have hs := ih (fun q hq => h q (by simp [hq]))
    have hp := h p (by simp)
    simp only [mass, count, List.map_cons, List.sum_cons] at hs ⊢
    grind

private theorem count_pos (l : List (R × R)) (hne : l ≠ []) (h : ∀ p ∈ l, 0 ≤ p.1) :
    1 ≤ count l := by
  cases l with
  | nil => contradiction
  | cons p l =>
    have hs := (nonnegative l (fun q hq => h q (by simp [hq]))).1
    simp only [count, List.map_cons, List.sum_cons] at hs ⊢
    grind

theorem imaginary_nonneg (l : List (R × R)) (t u : R)
    (h : ∀ p ∈ l, 0 ≤ p.1) (hne : l ≠ []) (ht : 0 ≤ t)
    (hb : 2*(count l-1)*mass l*(mass l+t) ≤ count l*t) :
    let g := 1 + mass l + t
    0 ≤ diagonal l + g*(2*g-1)*u^2 - (linear l - g*u)^2 := by
  have hk := count_pos l hne h
  have hm := (nonnegative l h).2
  let k := count l
  let m := mass l
  let g := 1+m+t
  let z := linear l - g*u
  have hg : 0 ≤ g := by unfold g m; grind
  have hp : 0 < k+2*m := by unfold k m; grind
  have hq : 0 < 2*g-1 := by unfold g m; grind
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ 2*g-1 by grind)
      (lower l z k m h rfl rfl hp)
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ k+2*m by grind)
      (OrderedRing.mul_nonneg hg (show 0 ≤ ((2*g-1)*u+z)^2 from OrderedRing.sq_nonneg))
  have h₃ := OrderedRing.mul_nonneg
      (show 0 ≤ k*t-2*(k-1)*m*(m+t) by unfold k m; grind)
      (show 0 ≤ z^2 from OrderedRing.sq_nonneg)
  change 0 ≤ diagonal l + g*(2*g-1)*u^2 - z^2
  apply cancel _ _ (OrderedRing.mul_pos hp hq)
  have hz : (k+2*m)*(2*g-1)*(diagonal l + g*(2*g-1)*u^2 - z^2) =
     (2*g-1)*((k+2*m)*(diagonal l - 2*z*linear l) + k*m*z^2) +
     (k+2*m)*(g*((2*g-1)*u+z)^2) +
     (k*t-2*(k-1)*m*(m+t))*z^2 := by
    unfold z g
    grind only
  rw [hz]
  grind

theorem monotone (k m s t : R) (hk : 1 ≤ k) (hm : 0 ≤ m) (hs : m ≤ s) (ht : 0 ≤ t)
    (hb : 2*(k-1)*s*(s+t) ≤ k*t) : 2*(k-1)*m*(m+t) ≤ k*t := by
  have h := OrderedRing.mul_nonneg (show 0 ≤ k-1 by grind)
    (OrderedRing.mul_nonneg (show 0 ≤ s-m by grind) (show 0 ≤ s+m+t by grind))
  grind

theorem imaginary_of_bound (l : List (R × R)) (s t u : R)
    (h : ∀ p ∈ l, 0 ≤ p.1) (hne : l ≠ []) (ht : 0 ≤ t) (hs : mass l ≤ s)
    (hb : 2*(count l-1)*s*(s+t) ≤ count l*t) :
    let g := 1 + mass l + t
    0 ≤ diagonal l + g*(2*g-1)*u^2 - (linear l - g*u)^2 :=
  imaginary_nonneg l t u h hne ht
    (monotone _ _ _ _ (count_pos l hne h) (nonnegative l h).2 hs ht hb)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem two_positive (a b g : R) :
    (1+2*a)*(1+2*b)*(2*g-1) -
      (a*(1+2*b)*(2*g-1)+b*(1+2*a)*(2*g-1)+g*(1+2*a)*(1+2*b))
      = (g-1-a-b)-4*a*b*g := by
  grind only

end ResidueBudget
