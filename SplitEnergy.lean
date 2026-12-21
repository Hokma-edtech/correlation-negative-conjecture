import Std

/-! Grouping cycle squares according to the number of chosen arms. -/
namespace SplitEnergy
open Lean.Grind Std
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1200000

theorem zero_contact (u v x : R) :
    u*(1-v)*x - v*(1-u)*x = (u-v)*x := by grind only

/-- Polarization of one selected contact. The derivative at zero is
the product of the two total linear forms a,c. -/
theorem one_contact (t a b c d : R) :
    t*(a-b)*(c-d)+(1-t)*(-b)*(-d)-t*(1-t)*a*c =
    (t*(a-b)+(1-t)*(-b))*(t*(c-d)+(1-t)*(-d)) := by grind only

theorem one_mean (t a b : R) :
    t*(a-b)+(1-t)*(-b)=t*a-b := by grind only

theorem two_contacts (t u : R) :
    t*(1-u)+(1-t)*u-t*(1-t)-u*(1-u)=(t-u)^2 := by grind only

theorem two_mean (t u : R) :
    t*(1-u)-(1-t)*u=t-u := by grind only

theorem derivative (x n nf d df : R) :
    n*((1+x)*(nf-x*df))-(1+x)*(n-x*d)*nf =
      x*(1+x)*(d*nf-n*df) := by grind only

theorem variance_step (m x y w t : R) :
    (m+w)*(y+w*t^2)-(x+w*t)^2=(m*y-x^2)+w*(y-2*t*x+t^2*m) := by
  grind only

theorem variance_three (a b c p q r : R) :
    (a+b+c)*(a*p^2+b*q^2+c*r^2)-(a*p+b*q+c*r)^2 =
    a*b*(p-q)^2+a*c*(p-r)^2+b*c*(q-r)^2 := by grind only

variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R]

theorem three_nonneg (a b c p q r : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a*p+b*q+c*r)^2 ≤ (a+b+c)*(a*p^2+b*q^2+c*r^2) := by
  have := variance_three a b c p q r
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hb) (show 0 ≤ (p-q)^2 from OrderedRing.sq_nonneg)
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hc) (show 0 ≤ (p-r)^2 from OrderedRing.sq_nonneg)
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hb hc) (show 0 ≤ (q-r)^2 from OrderedRing.sq_nonneg)
  grind

theorem transfer (energy split diag gain path : R)
    (h : path ≤ split-diag) (hg : 0 ≤ gain)
    (he : energy=split-diag+gain) :
    path ≤ energy := by grind

end SplitEnergy
