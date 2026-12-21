import Std

/-!
# A scalar shift and a star probe for three terminals

The direction is (-u,b,c), normalized by b+c=1. The star probes
are given as scalar inequalities with the denominator cleared.
The proof uses only finite arm activities over a linearly ordered field.
-/
namespace NullStar
open Lean.Grind Std
set_option maxHeartbeats 1800000
variable {R : Type} [Field R]

def par (x z : R) := x*z/(x+z)
def margin (η τ q u : R) := η+2*τ*q-u
def shifted (σ η τ q : R) := σ-τ*η-τ^2*q

/-- The probe polynomial with denominator d, scaled by d squared. -/
def scaled (u b c η d Y Z S : R) :=
  (d+Y+Z)*(d*(η-u)+Y*(c-u)+Z*(b-u))-Y*Z-S

def probe (u b c η y z σ : R) := scaled u b c η 1 y z σ

theorem direct (u b c η x y z σ : R) (h : b+c=1) :
    (b+c-u+η+x*(b+c)+y*(c-u)+z*(b-u))*(1+y+z)
      -(1+x+y+z+x*y+x*z+y*z+σ)*(b+c) = probe u b c η y z σ := by
  unfold probe scaled
  grind only

theorem square (u b c η y z σ : R) (h : b+c=1) :
    4*probe u b c η y z σ =
      (2*(c*y-b*z)+c-b)^2+4*(b*c-u)*(1+y+z)^2+
      4*η*(1+y+z)-4*σ-1 := by
  unfold probe scaled
  grind only

def envelope (u b c η y z σ T a : R) :=
  (b*c-u)*T^2 + (η + 2*(b*c-u)*(1+y+z)-b*c)*T +
  probe u b c η y z σ + 2*(c*y-b*z)*a*T + a^2*T*(1+T)

/-- Star arms L, M(c-a), M(b+a) with arbitrary finite activities. -/
def star (u b c η y z σ L M a : R) :=
  let d := 1+L+M
  scaled u b c η d (d*y+L*M*(b+a)) (d*z+L*M*(c-a))
    (d^2*σ+L*M^2*(b+a)*(c-a))

theorem translated (u b c η y z σ T a : R) (h : b+c=1) :
    probe u b c η (y+T*(b+a)) (z+T*(c-a)) (σ+T*(b+a)*(c-a)) =
      envelope u b c η y z σ T a := by
  unfold envelope probe scaled
  grind only

theorem star_identity (u b c η y z σ L M a T r : R) (h : b+c=1)
    (hm : M=(1+L)*r) (ht : L*r=T*(1+r)) :
    star u b c η y z σ L M a =
      (1+L)^2*(1+r)*((1+r)*envelope u b c η y z σ T a + T*(b+a)*(c-a)) := by
  rw [← translated _ _ _ _ _ _ _ _ _ h]
  have h₁ : 1+L+M=(1+L)*(1+r) := by grind only
  have h₂ : L*M=(1+L+M)*T := by grind only
  have h₃ : L*M^2=(1+L)^2*(1+r)*T*r := by grind only
  unfold star probe scaled
  dsimp only
  rw [h₂, h₃, h₁]
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem cancel {a b : R} (ha : 0 < a) (hab : 0 ≤ a*b) : 0 ≤ b := by
  by_cases h : 0 ≤ b
  · exact h
  · have := OrderedRing.mul_pos ha (show 0 < -b by grind)
    grind

private theorem div_nn {x y : R} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x/y := by
  have hd : x/y*y=x := Field.div_mul_cancel (by grind)
  apply cancel hy
  grind

private theorem par_eq (x z : R) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    (x+z)*par x z=x*z := by
  unfold par
  by_cases h : x+z=0
  · have : x=0 := by grind
    grind
  · have : x*z/(x+z)*(x+z)=x*z := Field.div_mul_cancel h
    grind

private theorem par_nn (x z : R) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    0 ≤ par x z := by
  unfold par
  by_cases h : x+z=0
  · rw [h, Field.div_zero]
    grind
  · exact div_nn (OrderedRing.mul_nonneg hx hz) (by grind)

private theorem par_bound (x z b c : R) (hx : 0 ≤ x) (hz : 0 ≤ z) (h : b+c=1) :
    par x z ≤ c^2*x+b^2*z := by
  by_cases h0 : x+z=0
  · have h₁ : x=0 := by grind
    have h₂ : z=0 := by grind
    unfold par
    rw [h0, Field.div_zero]
    grind
  · have he := par_eq x z hx hz
    have hsq : 0 ≤ (c*x-b*z)^2 := OrderedRing.sq_nonneg
    have hc : (x+z)*(c^2*x+b^2*z-par x z)=(c*x-b*z)^2 := by grind only
    have := cancel (show 0 < x+z by grind) (show 0 ≤ (x+z)*(c^2*x+b^2*z-par x z) by grind)
    grind

private theorem par_shift (x z i j : R)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    par x (z+j) ≤ j+par (x+i) z := by
  have hp := par_nn (x+i) z (by grind) hz
  have hu := par_eq x (z+j) hx (by grind)
  have hv := par_eq (x+i) z (by grind) hz
  by_cases h₁ : x+z+j=0
  · unfold par at *
    rw [show x+(z+j)=0 by grind, Field.div_zero]
    grind
  by_cases h₂ : x+i+z=0
  · have : x=0 := by grind
    have := cancel (show 0 < x+(z+j) by grind)
      (show 0 ≤ (x+(z+j))*(-par x (z+j)) by grind)
    grind
  have e : (x+z+j)*(x+i+z)*(j+par (x+i) z-par x (z+j)) =
      j*x*z + j*(x+i+z)*(z+j) + i*z^2 + i*z*j := by
    grind only
  have t₁ := OrderedRing.mul_nonneg hj (show 0 ≤ x+i+z by grind)
  have t₂ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hj hx) hz
  have t₃ := OrderedRing.mul_nonneg t₁ (show 0 ≤ z+j by grind)
  have t₄ := OrderedRing.mul_nonneg hi (show 0 ≤ z^2 from OrderedRing.sq_nonneg)
  have t₅ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hi hz) hj
  have h := cancel (OrderedRing.mul_pos (show 0 < x+z+j by grind) (show 0 < x+i+z by grind))
    (show 0 ≤ (x+z+j)*(x+i+z)*(j+par (x+i) z-par x (z+j)) by grind)
  grind

theorem discriminant (x y z σ : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : σ*(x*y+x*z+y*z)+σ^2 ≤ x*y*z) :
    σ ≤ par y (par x z) := by
  have h₁ := par_eq x z hx hz
  have h₂ := par_eq y (par x z) hy (par_nn x z hx hz)
  have h₃ := par_nn y (par x z) hy (par_nn x z hx hz)
  have he : (x*y+x*z+y*z)*par y (par x z)=x*y*z := by grind only
  have hq : 0 ≤ x*y+x*z+y*z := by
    have := OrderedRing.mul_nonneg hx hy
    have := OrderedRing.mul_nonneg hx hz
    have := OrderedRing.mul_nonneg hy hz
    grind
  by_cases h0 : x*y+x*z+y*z=0
  · have ht : x*y*z=0 := by grind only
    rw [h0, ht] at h
    by_cases hs : 0 < σ
    · have := OrderedRing.mul_pos hs hs
      grind
    · grind
  · have := OrderedRing.sq_nonneg (a := σ)
    have := cancel (show 0 < x*y+x*z+y*z by grind)
      (show 0 ≤ (x*y+x*z+y*z)*(par y (par x z)-σ) by grind)
    grind

theorem budget (x y z σ b c u τ : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : σ*(x*y+x*z+y*z)+σ^2 ≤ x*y*z) (hbc : b+c=1)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (ht : 0 ≤ τ) (hey : y=τ*b) (hez : τ*c ≤ z) :
    σ ≤ τ*b*c+b^2*par (x+τ*u) (z-τ*c) := by
  have hd := discriminant x y z σ hx hy hz h
  have hb := par_bound y (par x z) b c hy (par_nn x z hx hz) hbc
  have hs := par_shift x (z-τ*c) (τ*u) (τ*c) hx (by grind)
    (OrderedRing.mul_nonneg ht hu) (OrderedRing.mul_nonneg ht hc)
  rw [show z-τ*c+τ*c=z by grind] at hs
  have hw := OrderedRing.mul_nonneg (show 0 ≤ b^2 from OrderedRing.sq_nonneg)
    (show 0 ≤ τ*c+par (x+τ*u) (z-τ*c)-par x z by grind)
  have he : c^2*y+b^2*(τ*c)=τ*b*c := by grind only
  grind

theorem scalar_shift (η τ q u b c σ r : R) (hq : q=b*c-u)
    (hqn : 0 ≤ q) (ht : 0 ≤ τ) (hb : σ ≤ τ*b*c+b^2*r)
    (hs : u ≤ η+τ*q) :
    0 ≤ margin η τ q u ∧ shifted σ η τ q ≤ margin η τ q u + b^2*r := by
  have hp := OrderedRing.mul_nonneg ht hqn
  have hh := OrderedRing.mul_nonneg (show 0 ≤ 1+τ by grind)
    (show 0 ≤ η-u+τ*q by grind)
  have he : margin η τ q u + b^2*r - shifted σ η τ q =
      (1+τ)*(η-u+τ*q)+(τ*b*c+b^2*r-σ) := by
    unfold margin shifted
    grind only
  constructor
  · unfold margin
    grind
  · grind

/-- No limit or Archimedean hypothesis is needed for this extraction. -/
theorem slope (k e : R) (h : ∀ r : R, 0 < r → 0 ≤ k+r*e) : 0 ≤ e := by
  have ho : (0:R) < 1 := OrderedRing.zero_lt_one
  by_cases he : 0 ≤ e
  · exact he
  · have hk := h 1 ho
    have hd : (k+1)/(-e)*(-e)=k+1 := Field.div_mul_cancel (by grind)
    have hh : 0 < (k+1)/(-e) := by
      have hn := div_nn (show 0 ≤ k+1 by grind) (show 0 < -e by grind)
      by_cases h0 : (k+1)/(-e)=0
      · grind
      · grind
    have := h _ hh
    grind

/-- The probe sign is assumed only on actual stars with finite arms. -/
theorem star_envelope (u b c η y z σ T a : R) (h : b+c=1) (ht : 0 ≤ T)
    (hstar : ∀ L M : R, 0 ≤ L → 0 ≤ M → 0 ≤ star u b c η y z σ L M a) :
    0 ≤ envelope u b c η y z σ T a := by
  apply slope (envelope u b c η y z σ T a + T*(b+a)*(c-a))
  intro r hr
  let L := T*(1+r)/r
  have hL : 0 ≤ L := div_nn (OrderedRing.mul_nonneg ht (by grind)) hr
  let M := (1+L)*r
  have hM : 0 ≤ M := OrderedRing.mul_nonneg (by grind) (by grind)
  have hs := hstar L M hL hM
  rw [star_identity _ _ _ _ _ _ _ L M a T r h rfl (Field.div_mul_cancel (by grind))] at hs
  have hlp : 0 < 1+L := by grind
  have hp := OrderedRing.mul_pos (show 0 < (1+L)^2 by
    have := OrderedRing.mul_pos hlp hlp
    grind) (show 0 < 1+r by grind)
  have := cancel hp hs
  grind

private theorem quadratic_bound (q e k s : R) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hsq : s^2=q*k) (h : ∀ T : R, 0 ≤ T → 0 ≤ q*T^2+e*T+k) :
    0 ≤ e+2*s := by
  by_cases hz : q=0
  · have he := slope k e (fun r hr => by
      have := h r (by grind)
      grind)
    grind
  by_cases hp : 0 ≤ e
  · grind
  let t := (-e)/(2*q)
  have ht : 0 ≤ t := div_nn (by grind) (by grind)
  have hd : t*(2*q) = -e := Field.div_mul_cancel (by grind)
  have hn := OrderedRing.mul_nonneg (show 0 ≤ 4*q by grind) (h t ht)
  have he : 4*q*(q*t^2+e*t+k)=(2*s-e)*(2*s+e) := by grind only
  have := cancel (show 0 < 2*s-e by grind) (show 0 ≤ (2*s-e)*(2*s+e) by grind)
  grind

/-- With s the nonnegative square root of q times the direct probe. -/
theorem probe_bound (u b c η y z σ s : R) (h : b+c=1) (hq : 0 ≤ b*c-u)
    (hs : 0 ≤ s) (hsq : s^2=(b*c-u)*probe u b c η y z σ)
    (hstar : ∀ L M : R, 0 ≤ L → 0 ≤ M → 0 ≤ star u b c η y z σ L M 0) :
    b*c ≤ η+2*(b*c-u)*(1+y+z)+2*s := by
  have hqf := quadratic_bound (b*c-u) (η+2*(b*c-u)*(1+y+z)-b*c)
    (probe u b c η y z σ) s hq hs hsq (fun T ht => by
      have he := star_envelope u b c η y z σ T 0 h ht hstar
      unfold envelope at he
      grind)
  grind

/-- When q vanishes the two table inequalities follow directly
from the discriminant and star probes. No division by q occurs. -/
theorem null_shift (x y z σ b c u τ η : R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : σ*(x*y+x*z+y*z)+σ^2 ≤ x*y*z) (hbc : b+c=1)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (ht : 0 ≤ τ) (hey : y=τ*b) (hez : τ*c ≤ z)
    (hq : b*c-u=0)
    (hstar : ∀ L M : R, 0 ≤ L → 0 ≤ M → 0 ≤ star u b c η y z σ L M 0) :
    0 ≤ margin η τ 0 u ∧
    shifted σ η τ 0 ≤ margin η τ 0 u + b^2*par (x+τ*u) (z-τ*c) := by
  have hb := budget x y z σ b c u τ hx hy hz h hbc hc hu ht hey hez
  have he := probe_bound u b c η y z σ 0 hbc (by grind) (by grind) (by rw [hq]; grind) hstar
  rw [hq] at he
  apply scalar_shift η τ 0 u b c σ _ hq.symm (by grind) ht hb
  grind

end NullStar
