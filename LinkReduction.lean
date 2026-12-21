import Std

/-! Algebra of removing a link along a harmonic line. -/
namespace LinkReduction
open Lean.Grind Std
variable {R : Type} [CommRing R]
set_option maxHeartbeats 2000000

def bracket (n nf m mf : R) := m*nf-n*mf

theorem quadratic (n nf m mf d df a af x θ : R) :
    bracket (n+x*d+x^2*θ*a) (nf+x*df+x^2*θ*af) (m+x*a) (mf+x*af) =
    bracket n nf m mf + x*(bracket n nf a af + bracket d df m mf) +
    x^2*(bracket d df a af - θ*bracket m mf a af) := by
  unfold bracket
  grind only

theorem middle (n nf m mf d df a af θ : R) :
    m*a*(bracket n nf a af + bracket d df m mf) =
    a^2*bracket n nf m mf + m^2*(bracket d df a af - θ*bracket m mf a af) +
      (a*n+θ*m^2-m*d)*bracket m mf a af := by
  unfold bracket
  grind only

theorem defect (i j l δ π : R) :
    (1+i+j+l+i*j+i*l+j*l+δ) + π*(1-π)*(1+j+l)^2 -
      (1+j+l)*(1+i+π*l+(1-π)*j) =
    δ+(π*(1+j+l)-j)*(1-(π*(1+j+l)-j)) := by
  grind only

theorem energy (a af i j l di dj dl π : R) :
    bracket (a*(1+i+π*l+(1-π)*j))
      (af*(1+i+π*l+(1-π)*j)+a*(di+π*dl+(1-π)*dj)) a af -
    π*(1-π)*bracket (a*(1+j+l)) (af*(1+j+l)+a*(dj+dl)) a af =
    a^2*(di+(1-π)^2*dj+π^2*dl) := by
  unfold bracket
  grind only

theorem square_gap (r s p q w : R) :
    (r^2*p+q+s^2*w)*(p+q+w)-(r*p-q+s*w)^2 =
    (1+r)^2*p*q+(r-s)^2*p*w+(1+s)^2*q*w := by
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R]

theorem nonnegative (a m c₀ c₁ c₂ g δ h x : R)
    (ha : 0 < a) (hm : 0 < m) (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂)
    (hg : 0 ≤ g) (hd : 0 ≤ δ) (hl : 0 ≤ h) (hu : h ≤ 1) (hx : 0 ≤ x)
    (heq : m*a*c₁ = a^2*c₀ + m^2*c₂ + a^2*(δ+h*(1-h))*g) :
    0 ≤ c₀+x*c₁+x^2*c₂ := by
  have hh := OrderedRing.mul_nonneg hl (show 0 ≤ 1-h by grind)
  have ha2 : 0 ≤ a^2 := OrderedRing.sq_nonneg
  have hm2 : 0 ≤ m^2 := OrderedRing.sq_nonneg
  have hs := OrderedRing.mul_nonneg ha2 (show 0 ≤ δ+h*(1-h) by grind)
  have h₁ : 0 ≤ c₁ := by
    by_cases h : 0 ≤ c₁
    · exact h
    have := OrderedRing.mul_pos (OrderedRing.mul_pos hm ha) (show 0 < -c₁ by grind)
    have := OrderedRing.mul_nonneg hs hg
    have := OrderedRing.mul_nonneg ha2 h₀
    have := OrderedRing.mul_nonneg hm2 h₂
    grind
  have := OrderedRing.mul_nonneg hx h₁
  have := OrderedRing.mul_nonneg (show 0 ≤ x^2 from OrderedRing.sq_nonneg) h₂
  grind

end LinkReduction
