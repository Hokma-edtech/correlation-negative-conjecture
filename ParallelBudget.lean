import Std

/-!
# A determinant certificate for a bundle of paths

We clear the powers of the path conductance h before computing the
two by two resolvent. This file contains the polynomial identity and the
scalar inequalities that turn it into an upper bound on compliance.
-/
namespace ParallelBudget
open Lean.Grind Std

variable {R : Type} [CommRing R]

set_option maxHeartbeats 6000000 in
/-- Both sides are polynomials. H is h²q, k is h times the mixed
coefficient, U,V,W are the scaled entries of the projected Gram matrix.
N,Z below are h⁴ times the numerator and denominator in the paper. -/
theorem budget_identity (x y h d g A B γ : R) (hd : d = (1+x+y)*g-x*y) :
    let H := h^2+h-d
    let k := γ*h+d
    let C := B*(1+y+h)
    let F := A*(x+h)
    let D := C*F-k^2
    let a := B*H
    let b := k*h
    let c := A*h^2
    let U := (h-d)*a*D-(a^2*F-2*a*b*k+b^2*C)
    let V := (h-d)*b*D-(a*b*F-(a*c+b^2)*k+b*c*C)
    let W := (h-d)*c*D-(b^2*F-2*b*c*k+c^2*C)
    let r := A*B*((1+y+h)*(h-d)-H)*((x+h)*(h-d)-h^2)-k^2*d^2
    let N := h^2*(U+W+2*V-(B-2*h)*r)
    let Z := h^2*(A*B*H-k^2)*D-2*h*V-B*W-h^2*r
    let K := A*x+B*y-(A+B+2*γ)*d
    let R₀ := A*(x+x^2-d)+B*(y+y^2-d)-2*γ*(x*y+d)-2*(x*y-(x+y)*d)
    let L := A*B-γ^2
    let l := g-d
    l*(K*Z-L*N) =
      h^4*A*B*((1+x+y)*K*(l*(γ-g)^2+(L-l)*(g^2+l)) + (h*l-d*g)*L*R₀) := by
  rw [hd]
  dsimp only
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The three-terminal bound gives the required slack of an individual path. -/
theorem path_slack (x y d g h : R) (hg : (1+x+y)*g=x*y+d)
    (hm : 0 < x+y) (hh : 0 < h) (hd : 0 < d) (hp : 0 < g)
    (ht : d^2+d*(x*y+(x+y)*h) ≤ x*y*h) :
    0 < g-d ∧ 0 ≤ h*(g-d)-d*g := by
  have eq : (1+x+y)*(h*(g-d)-d*g) = x*y*h-d^2-d*(x*y+(x+y)*h) := by
    have eq₁ := congrArg (fun t => t*(h-d)) hg
    grind only
  have hw : 0 < 1+x+y := by grind
  have hk : 0 ≤ h*(g-d)-d*g := by
    apply Classical.byContradiction
    intro hbad
    have := OrderedRing.mul_pos hw (show 0 < -(h*(g-d)-d*g) by grind)
    grind
  refine ⟨?_,hk⟩
  apply Classical.byContradiction
  intro hbad
  have := OrderedRing.mul_nonneg (show 0 ≤ h by grind) (show 0 ≤ d-g by grind)
  have := OrderedRing.mul_pos hd hp
  grind

/-- Positive determinant of the unconstrained two-vector form, with
h² cleared. L is the aggregate slack and l is the local one. -/
theorem base_det (A B h d γ l L : R) (ht : A*B = γ^2+L)
    (hh : 0 < h) (hd : 0 < h-d) (hL : l < L)
    (hslack : d^2 ≤ l*(h-d)) :
    0 < A*B*(h^2+h-d)-(γ*h+d)^2 := by
  have eq : (h-d)*(A*B*(h^2+h-d)-(γ*h+d)^2) =
    (γ*(h-d)-h*d)^2+((L-l)*(h-d)+(l*(h-d)-d^2))*(h^2+h-d) := by
    rw [ht]
    grind only
  have h₁ := OrderedRing.mul_pos (show 0 < L-l by grind) hd
  have h₂ := OrderedRing.mul_pos hh hh
  have h₃ := OrderedRing.mul_pos
    (show 0 < (L-l)*(h-d)+(l*(h-d)-d^2) by grind)
    (show 0 < h^2+h-d by grind)
  have h₄ : 0 ≤ (γ*(h-d)-h*d)^2 := OrderedRing.sq_nonneg
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_nonneg (show 0 ≤ h-d by grind)
    (show 0 ≤ -(A*B*(h^2+h-d)-(γ*h+d)^2) by grind)
  grind

/-- The signed determinant difference after factoring. -/
theorem comparison (x y g γ A B R₀ L l K h d Z N : R)
    (hM : 0 < x+y) (hA : 0 < A) (hB : 0 < B) (hK : 0 < K) (hR : 0 < R₀)
    (hl : 0 < l) (hL : l < L) (hs : 0 ≤ h*l-d*g)
    (hid : l*(K*Z-L*N) = A*B*((1+x+y)*K*(l*(γ-g)^2+(L-l)*(g^2+l)) +
            (h*l-d*g)*L*R₀)) : L*N < K*Z := by
  have ha := OrderedRing.mul_pos hA hB
  have hb := OrderedRing.mul_pos (show 0 < 1+x+y by grind) hK
  have hc := OrderedRing.mul_nonneg (show 0 ≤ l by grind)
    (show 0 ≤ (γ-g)^2 from OrderedRing.sq_nonneg)
  have hd : 0 ≤ g^2 := OrderedRing.sq_nonneg
  have he := OrderedRing.mul_pos (show 0 < L-l by grind) (show 0 < g^2+l by grind)
  have hf := OrderedRing.mul_pos hb (show 0 < l*(γ-g)^2+(L-l)*(g^2+l) by grind)
  have ht := OrderedRing.mul_nonneg hs
    (OrderedRing.mul_nonneg (show 0 ≤ L by grind) (show 0 ≤ R₀ by grind))
  have hu := OrderedRing.mul_pos ha (show 0 < (1+x+y)*K*(l*(γ-g)^2+(L-l)*(g^2+l)) +
            (h*l-d*g)*L*R₀ by grind)
  apply Classical.byContradiction
  intro hbad
  have := OrderedRing.mul_nonneg (show 0 ≤ l by grind) (show 0 ≤ L*N-K*Z by grind)
  grind

/-- The scalar entries include the two poles. A pole has b = 0.
On each interior leg b = (b_vector - a_vector)ᵀ z, L is the local
form at z, and c is its positive allocation K/ℓ. -/
structure Contribution (R : Type) where
  c : R
  b : R
  L : R

theorem sum_bound (pieces : List (Contribution R)) (M t : R)
    (h : ∀ p ∈ pieces, 0 < p.c ∧ p.b^2 ≤ p.c*p.L)
    (htot : (pieces.map Contribution.c).sum = M+2) :
    0 ≤ (pieces.map Contribution.L).sum + (M+2)*t^2 +
      2*t*(pieces.map Contribution.b).sum := by
  rw [← htot]
  clear htot
  induction pieces with
  | nil => simp only [List.map_nil, List.sum_nil]; grind only
  | cons p ps ih =>
    obtain ⟨hp,hb⟩ := h p (by simp)
    have hl : 0 ≤ p.L+p.c*t^2+2*t*p.b := by
      have hsq : 0 ≤ (p.b+p.c*t)^2 := OrderedRing.sq_nonneg
      apply Classical.byContradiction
      intro hn
      have := OrderedRing.mul_pos hp (show 0 < -(p.L+p.c*t^2+2*t*p.b) by grind)
      grind
    have hi := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons]
    grind

end ParallelBudget
