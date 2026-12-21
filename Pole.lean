import Std

/-!
# A pole in a marked tree

Scalar identities for the rank-two perturbation, spectral threshold
and Schur complement of the constant direction. The matrix formulas
and the construction of the coefficients from a graph are on paper.
-/

namespace Pole

open Lean.Grind Std

variable {R : Type} [CommRing R]

/-- The two rows in the rotating plane give the squared norm minus
twice the determinant. The remaining rows contribute a squared norm. -/
theorem skew_plane (a b c d w : R) :
    a^2+b^2+c^2+d^2+w-2*(a*d-b*c) =
    (a-d)^2+(b+c)^2+w := by grind only

/-- A[r]=k, C[r]=g(g−1), and the zeroth coefficient kills r.
Here g denotes the value with zero pole mark, called g₀ in the paper. -/
theorem constant (g k t b : R) (h : b=k*(2*g-1)) :
    (g+t)^2*k-(g+t)*b+k*g*(g-1) = k*t*(1+t) := by
  rw [h]
  grind only

/-- The cubic is (1+t) times the Schur complement, with no division.
The variable w stands for zᵀCr/g₀. -/
theorem cubic (g k t a b c w u : R) :
    let s := g^2*a-g*b+k*c
    let l := 2*g*a-b
    (1+t)*((g+t)^2*a-(g+t)*b+k*c-2*t*k*w*u+k*t*(1+t)*u^2) =
      s+t*(s+l-k*w^2)+t^2*(a+l)+t^3*a+k*t*((1+t)*u-w)^2 := by
  dsimp only
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem cancel (p q : R) (hp : 0 < p) (h : 0 ≤ p*q) : 0 ≤ q := by
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos hp (show 0 < -q by grind)
  grind

/-- The generalized eigenvalue bounds b ≤ λa and c ≥ μa give
the scalar high-mark criterion for every tested vector. -/
theorem threshold (g k a b c upper lower : R) (hg : 0 ≤ g)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : b ≤ upper*a)
    (hc : lower*a ≤ c) (hd : 0 ≤ g^2-upper*g+k*lower) :
    0 ≤ g^2*a-g*b+k*c := by
  have h1 := OrderedRing.mul_nonneg hg (show 0 ≤ upper*a-b by grind)
  have h2 := OrderedRing.mul_nonneg hk (show 0 ≤ c-lower*a by grind)
  have h3 := OrderedRing.mul_nonneg hd ha
  grind

/-- Coefficientwise positivity is used only after the constant
direction has been eliminated. The conclusion includes that
direction with arbitrary coefficient u. -/
theorem sign_of_cubic (g k t a b c w u : R) (ht : 0 ≤ t) (hk : 0 ≤ k)
    (h₀ : 0 ≤ g^2*a-g*b+k*c)
    (h₁ : 0 ≤ (g^2*a-g*b+k*c)+(2*g*a-b)-k*w^2)
    (h₂ : 0 ≤ a+(2*g*a-b)) (h₃ : 0 ≤ a) :
    0 ≤ (g+t)^2*a-(g+t)*b+k*c-2*t*k*w*u+k*t*(1+t)*u^2 := by
  apply cancel (1+t) _ (by grind)
  rw [cubic]
  have h1 := OrderedRing.mul_nonneg ht h₁
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ t^2 from OrderedRing.sq_nonneg) h₂
  have ht3 : 0 ≤ t^3 := by
    have := OrderedRing.mul_nonneg (show 0 ≤ t^2 from OrderedRing.sq_nonneg) ht
    grind
  have h3 := OrderedRing.mul_nonneg ht3 h₃
  have h4 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hk ht)
    (show 0 ≤ ((1+t)*u-w)^2 from OrderedRing.sq_nonneg)
  grind

end Pole
