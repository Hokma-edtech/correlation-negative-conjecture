import Stationary

/-!
# A two-dimensional log-Hessian estimate at zero marked activities

The hypotheses encode the local signs and the stationarity identities of
the maximizing law. The graph interpretation of the conditional moments
and log-concavity of the homogenized polynomial are proved in the paper.
The algebraic estimates are over arbitrary ordered commutative rings.
-/
namespace ForestStationary

open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

private theorem cancel_pos (a b t : R) (ht : 0 < t) (h : a*t ≤ b*t) : a ≤ b := by
  apply Classical.byContradiction
  intro h'
  have hlt : b < a := by grind
  have := OrderedRing.mul_lt_mul_of_pos_right hlt ht
  grind

/-- The moment equations for the equal-zero cell and the two unequal cells.
The last identity computes the off-diagonal Hessian entry. -/
theorem corner_moments (θ p h k x y z : R)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (hk : (1+θ)*k = h)
    (hx : (1+θ)*x = p + h + θ*p)
    (hyz : (1-θ)*(y+z) = 2*p - 2*θ*p) :
    x = p+k ∧ y+z = 2*p ∧ -(2+2*(y+z-2*x)) = 4*k-2 := by
  have ha : x = p+k := by
    have := cancel_pos x (p+k) (1+θ) (by grind) (by grind only)
    have := cancel_pos (p+k) x (1+θ) (by grind) (by grind only)
    grind
  have hb : y+z = 2*p := by
    have := cancel_pos (y+z) (2*p) (1-θ) (by grind) (by grind only)
    have := cancel_pos (2*p) (y+z) (1-θ) (by grind) (by grind only)
    grind
  grind

/-- A two-by-two positive semidefinite form has nonnegative determinant,
including the case of a zero diagonal, without use of division. -/
theorem corner_det (a b d : R)
    (h : ∀ x y : R, 0 ≤ a*x^2+2*b*x*y+d*y^2) :
    0 ≤ a ∧ 0 ≤ d ∧ b^2 ≤ a*d := by
  have ha : 0 ≤ a := by have := h 1 0; grind
  have hd : 0 ≤ d := by have := h 0 1; grind
  refine ⟨ha,hd,?_⟩
  by_cases ha' : 0 < a
  · apply cancel_pos _ _ a ha'
    have := h b (-a)
    grind
  · have hz : a = 0 := by grind
    by_cases hd' : 0 < d
    · apply cancel_pos _ _ d hd'
      have := h (-d) b
      grind
    · have hz' : d = 0 := by grind
      have h' := h b (-1)
      rw [hz,hz'] at h' ⊢
      grind

/-- Here s² = θ, r = 2s/(1+s²), k = H/(1+s²), and v is the
variance of the forest size after deleting both marked edges. -/
theorem corner_estimate (s r k δ v : R) (hs : 0 ≤ s) (hs' : s^2 < 1)
    (L : List (Entry R)) (hL : ∀ x ∈ L, Valid s x)
    (hr : r*(1+s^2) = 2*s) (hk : k*(1+s^2) = H L)
    (hv : 0 ≤ v)
    (h : ∀ x y : R,
      0 ≤ 2*(1-δ)*x^2+2*(4*k-2)*x*y+(count L+2-4*v)*y^2) :
    let m := count L
    δ ≤ 1 ∧ m*r ≤ 2*k ∧ 2*(2*k-1)^2 ≤ (1-δ)*(m+2-4*v) ∧
      (1 ≤ m*r → 2*(m*r-1)^2 ≤ (1-δ)*(m+2)) := by
  obtain ⟨ha,_,hd⟩ := corner_det _ _ _ h
  have hh := aggregate _ hs hs' L hL
  have hsq : 0 ≤ s^2 := OrderedRing.sq_nonneg
  have hlow : count L * r ≤ 2*k := by
    apply cancel_pos _ _ (1+s^2) (by grind)
    rw [Lean.Grind.Semiring.mul_assoc, hr]
    grind
  refine ⟨by grind,hlow,by grind,?_⟩
  intro hm
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ 2*k-count L*r by grind)
    (show 0 ≤ 2*k+count L*r-2 by grind)
  have h2 := OrderedRing.mul_nonneg hv (show 0 ≤ 1-δ by grind)
  grind

theorem corner_threshold (m r δ : R) (hm : 58 ≤ m) (hr : 0 ≤ r)
    (hrδ : r^2*(1+δ) = δ)
    (hb : 1 ≤ m*r → 2*(m*r-1)^2 ≤ (1-δ)*(m+2)) :
    80*δ < 1 := by
  apply Classical.byContradiction
  intro h
  have hr9 : 1 ≤ 9*r := by
    apply Classical.byContradiction
    intro hs
    have h1 : 0 < (1-9*r)*(1+9*r) := OrderedRing.mul_pos (by grind) (by grind)
    have h2 := OrderedRing.mul_pos h1 (show 0 < 1+δ by grind)
    grind
  have hmr := OrderedRing.mul_nonneg (show 0 ≤ m by grind) (show 0 ≤ 9*r-1 by grind)
  have h1 := hb (by grind)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ 9*m*r-m by grind)
    (show 0 ≤ 9*m*r+m-18 by grind)
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ 80*δ-1 by grind) (show 0 ≤ m+2 by grind)
  have h4 : 0 ≤ (m-58)^2 := OrderedRing.sq_nonneg
  grind

/-- Convert the covariance parametrization to the excess ratio. -/
theorem excess_parameter (s r δ : R) (hs : 0 ≤ s)
    (hr : r*(1+s^2) = 2*s) (hδ : δ*(1-s^2)^2 = 4*s^2) :
    0 ≤ r ∧ r^2*(1+δ) = δ := by
  have hsq : 0 ≤ s^2 := OrderedRing.sq_nonneg
  have hp : 0 < 1+s^2 := by grind
  have hpp := OrderedRing.mul_pos hp hp
  have h1 : r^2*(1+δ)*((1+s^2)*(1+s^2)) = δ*((1+s^2)*(1+s^2)) := by
    calc
      _ = (r*(1+s^2))^2*(1+δ) := by grind only
      _ = _ := by rw [hr]; grind only
  have h2 := cancel_pos _ _ _ hpp (show r^2*(1+δ)*_ ≤ δ*_ by rw [h1]; grind)
  have h3 := cancel_pos _ _ _ hpp (show δ*_ ≤ r^2*(1+δ)*_ by rw [h1]; grind)
  exact ⟨cancel_pos 0 r _ hp (by grind), by grind⟩

/-- Combine the local signs, moment and determinant estimates with
the sharp numerical cutoff from the simplified upper bound. -/
theorem corner_bound (s r k δ v : R) (hs : 0 ≤ s) (hs' : s^2 < 1)
    (L : List (Entry R)) (hL : ∀ x ∈ L, Valid s x)
    (hr : r*(1+s^2) = 2*s) (hk : k*(1+s^2) = H L)
    (hδ : δ*(1-s^2)^2 = 4*s^2)
    (hv : 0 ≤ v) (hm : 58 ≤ count L)
    (h : ∀ x y : R,
      0 ≤ 2*(1-δ)*x^2+2*(4*k-2)*x*y+(count L+2-4*v)*y^2) :
    80*δ < 1 := by
  obtain ⟨hrp,hrδ⟩ := excess_parameter _ _ _ hs hr hδ
  exact corner_threshold _ _ _ hm hrp hrδ
    (corner_estimate s r k δ v hs hs' L hL hr hk hv h).2.2.2

/-- Use the star-size inequalities in the 00/10 and 00/01 cells. -/
theorem star_degree (s r k δ p00 p10 p01 : R) (hs : 0 ≤ s) (hs' : s^2 < 1)
    (L : List (Entry R)) (hL : ∀ x ∈ L, Valid s x)
    (hr : r*(1+s^2) = 2*s) (hk : k*(1+s^2) = H L)
    (hδ : δ*(1-s^2)^2 = 4*s^2)
    (hx : (1+s^2)*p00 = P L + H L + s^2*P L)
    (hyz : (1-s^2)*(p10+p01) = 2*P L - 2*s^2*P L)
    (hleft : p00-p10 < 1) (hright : p00-p01 < 1) :
    count L * r < 2 ∧ (1 ≤ 80*δ → count L < 18) := by
  have hsq : 0 ≤ s^2 := OrderedRing.sq_nonneg
  have hh := aggregate _ hs hs' L hL
  have h1 := corner_moments _ _ _ k _ _ _ hsq hs' (by grind) hx hyz
  have hlow : count L * r ≤ 2*k := by
    apply cancel_pos _ _ (1+s^2) (by grind)
    rw [Lean.Grind.Semiring.mul_assoc, hr]
    grind
  refine ⟨by grind,?_⟩
  intro ht
  obtain ⟨hrp,hrδ⟩ := excess_parameter _ _ _ hs hr hδ
  have hr9 : 1 ≤ 9*r := by
    apply Classical.byContradiction
    intro hn
    have h1 : 0 < (1-9*r)*(1+9*r) := OrderedRing.mul_pos (by grind) (by grind)
    have h2 := OrderedRing.mul_pos h1 (show 0 < 1+δ by grind)
    grind
  have hm := OrderedRing.mul_nonneg hh.1 (show 0 ≤ 9*r-1 by grind)
  grind

end ForestStationary
