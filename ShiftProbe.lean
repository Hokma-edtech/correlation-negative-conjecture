import Std

/-!
# A determinant comparison after moving the attachments of a marked triple

An upper-case letter denotes a forest sum and the corresponding lower-case
letter its derivative in the opposite mark. The graph counts giving the
linear relations and the signs for the smaller graphs are inputs.
-/
namespace ShiftProbe
open Lean.Grind Std

variable {R : Type} [CommRing R]

def bracket (M m U u : R) : R := U*m - M*u

theorem chain (M m U u D d : R) :
    U * bracket M m D d =
    D * bracket M m U u + M * bracket U u D d := by
  unfold bracket
  grind only

theorem change (M m U u D d A a T s k : R)
    (hA : A+k*U = T^2*M + s*T*(D-2*U))
    (ha : a+k*u = T^2*m + s*T*(d-2*u)) :
    bracket A a U u =
      T^2 * bracket M m U u - s*T * bracket U u D d := by
  unfold bracket
  grind only

theorem upper_identity (M m U u D d A a T s k y z : R)
    (hT : T = 1+s)
    (hA : A+k*U = T^2*M + s*T*(D-2*U))
    (ha : a+k*u = T^2*m + s*T*(d-2*u)) :
    U*T * (T*(1+y+z)*bracket M m U u - s*bracket M m D d) =
      T^2 * ((1+y+z)*U-M-D) * bracket M m U u +
      T*D * bracket M m U u + M * bracket A a U u := by
  rw [change M m U u D d A a T s k hA ha, hT]
  unfold bracket
  grind only

theorem shifted_identity (M m U u D d A a T s k h B b Q q y : R)
    (hA : A+k*U = T^2*M + s*T*(D-2*U))
    (ha : a+k*u = T^2*m + s*T*(d-2*u))
    (hB : B = A+h*U) (hb : b = a+h*u) :
    B * (bracket M m Q q + 2*s*T*y*bracket M m U u) =
      M * bracket B b Q q +
      Q * ((h-k)*bracket M m U u + s*T*bracket M m D d) +
      2*s*T * (y*B-Q) * bracket M m U u := by
  rw [hB,hb]
  unfold bracket
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem cancel {x v : R} (hx : 0 < x) (h : 0 ≤ x*v) : 0 ≤ v := by
  apply Classical.byContradiction
  intro hbad
  have : 0 < x*(-v) := OrderedRing.mul_pos hx (by grind)
  grind

theorem nonnegative (M m U u D d : R)
    (hM : 0 ≤ M) (hU : 0 < U) (hD : 0 ≤ D)
    (hl : 0 ≤ bracket M m U u) (hj : 0 ≤ bracket U u D d) :
    0 ≤ bracket M m D d := by
  apply cancel hU
  rw [chain M m U u D d]
  have := OrderedRing.mul_nonneg hD hl
  have := OrderedRing.mul_nonneg hM hj
  grind

theorem upper (M m U u D d A a T s k y z : R)
    (hT : T = 1+s) (hs : 0 ≤ s)
    (hA : A+k*U = T^2*M + s*T*(D-2*U))
    (ha : a+k*u = T^2*m + s*T*(d-2*u))
    (hM : 0 ≤ M) (hU : 0 < U) (hD : 0 ≤ D)
    (hMD : M+D ≤ (1+y+z)*U)
    (hl : 0 ≤ bracket M m U u) (hj : 0 ≤ bracket A a U u) :
    s*bracket M m D d ≤ T*(1+y+z)*bracket M m U u := by
  have hT0 : 0 < T := by grind
  have h1 : 0 ≤ (1+y+z)*U-M-D := by grind
  have h2 : 0 ≤ T^2 := OrderedRing.sq_nonneg
  have h3 : 0 ≤ T := by grind
  have h4 : 0 ≤ T*(1+y+z)*bracket M m U u - s*bracket M m D d := by
    apply cancel (OrderedRing.mul_pos hU hT0)
    rw [upper_identity M m U u D d A a T s k y z hT hA ha]
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h2 h1) hl
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h3 hD) hl
    have := OrderedRing.mul_nonneg hM hj
    grind
  grind

/-- The estimate applies to any probe Q satisfying these tests. In the
application Q = P + h D. No separate sign on the unshifted P is needed. -/
theorem shifted (M m U u D d A a T s k h B b Q q y : R)
    (hs : 0 ≤ s) (hT : 0 ≤ T) (hh : k ≤ h)
    (hA : A+k*U = T^2*M + s*T*(D-2*U))
    (ha : a+k*u = T^2*m + s*T*(d-2*u))
    (hB : B = A+h*U) (hb : b = a+h*u)
    (hM : 0 ≤ M) (hB0 : 0 < B) (hQ : 0 ≤ Q) (hQB : Q ≤ y*B)
    (hl : 0 ≤ bracket M m U u) (hg : 0 ≤ bracket M m D d)
    (hp : 0 ≤ bracket B b Q q) :
    -(2*s*T*y*bracket M m U u) ≤ bracket M m Q q := by
  have h1 : 0 ≤ h-k := by grind
  have h2 : 0 ≤ y*B-Q := by grind
  have h3 : 0 ≤ (h-k)*bracket M m U u + s*T*bracket M m D d := by
    have := OrderedRing.mul_nonneg h1 hl
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hs hT) hg
    grind
  have h4 : 0 ≤ 2*s*T := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (OrderedRing.ofNat_nonneg _) hs) hT
  have h5 : 0 ≤ bracket M m Q q + 2*s*T*y*bracket M m U u := by
    apply cancel hB0
    rw [shifted_identity M m U u D d A a T s k h B b Q q y hA ha hB hb]
    have := OrderedRing.mul_nonneg hM hp
    have := OrderedRing.mul_nonneg hQ h3
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h4 h2) hl
    grind
  grind

end ShiftProbe
