import Std

/-! Scalar contraction and arc signs for projected cycle contacts.
The Schur eliminations and the complex matrix interpretation are in the paper. -/
namespace ProjectedContacts
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- A pair of sources can be chosen to give zero voltage at a common root. -/
theorem zero_root (x y : R) : x*y + y*(-x) = 0 := by grind only

/-- The scalar change of an attached component under an update at its contact. -/
theorem branch_update (d b p v : R) (h : (1+b*p)*v = 1) :
    (d - b*p*v*d)*(1+b*p) = d := by
  have : (1+b*p)*v*b*p*d = b*p*d := by rw [h]; grind only
  grind only

/-- Diagonal contribution in the lifted contact calculation.
k and m are diagonal entries of K₀ and M, respectively.
e and v are inverses of d and 1+bp. -/
theorem lift (k d b p e v d' : R)
    (he : d*e=1) (hv : (1+b*p)*v=1) :
    (k*e*(1+b*p)+d*p)*d' =
    (k+d*d*p*v)*(e*(1+b*p)*d') := by
  have : d*d*p*v*e*(1+b*p)*d' = d*p*d' := by
    calc
      _ = d*p*d'*(d*e)*((1+b*p)*v) := by grind only
      _ = _ := by rw [he,hv];grind only
  grind only

/-- Diagonal at a product of phase-aligned entries with opposite orientations. -/
theorem imag_zero (a b r t : R) : r*a*(-t*b) + r*b*(t*a) = 0 := by
  grind only

/-- Subtracting the diagonal part of M preserves reality on the diagonal of MLW. -/
theorem diagonal_reality (a b c d : R) (ha : a=b-c*d)
    (hb : b=0) (hd : d=0) : a=0 := by grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem ratio (s t r : R) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r) (h : r ≤ s*t) :
    0 ≤ s*t-r ∧ s*t-r ≤ s*t*(1-r) := by
  have h1 := OrderedRing.mul_nonneg hs (show 0 ≤ 1-t by grind)
  have h2 := OrderedRing.mul_nonneg ht (show 0 ≤ 1-s by grind)
  have h3 := OrderedRing.mul_nonneg hr (show 0 ≤ 1-s*t by grind)
  grind

theorem minor (x y a b u : R) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hu : 0 ≤ u) (h : y^2*u ≤ a*b) : x^2*u ≤ a*b := by
  have := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ y+x by grind)) hu
  grind

theorem diagonal (x a b : R) (hx : 0 ≤ x) (hu : x ≤ 1) (ha : 0 ≤ a) :
    x^2*(a-b) ≤ a-x^2*b := by
  have := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ 1-x by grind) (show 0 ≤ 1+x by grind)) ha
  grind

end ProjectedContacts
