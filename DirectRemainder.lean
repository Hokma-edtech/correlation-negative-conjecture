import IncidentDirect

/-!
# The determinant remainder on two cross edges

The incident calculation uses the attachment energy lower bound.
The opposite calculation assumes the contraction formulas of the
four-terminal forest table and proves an exact interpolation identity.
All divisions have been cleared.
-/
namespace DirectRemainder
open Lean.Grind Std IncidentDirect
variable {K : Type} [CommRing K]

theorem determinant (x y z w h : K) :
    x*w-y*z = ((x+z+h)*w-(y+w+h)*z)+h*(z-w) := by grind only

theorem shrink_phi (a b R S g C W V t L k : K) :
    t*(form R S g C W V-(L+k)^2) -
      (form (t*R) (t*S) g C (W-(1-t)*(a*R+b*S)) V-(t*L+k)^2) =
       (1-t)*(t*(Q a b V R S-L^2)+V*C+k^2) := by
  have := IncidentDirect.shrink a b R S g C W V t
  grind only

def value (x w y z a b F G n : K) : K :=
  let u := 1+x+w+y+z
  ((1+x+z)*(1+y+w)+b*u+F)*((1+x+y)*(1+z+w)+a*u+G) - u*n -
    (x*w-y*z)^2

def inc (x w y z a b F G n d e s t : K) : K :=
  value (x+s) (w+t) y z a b F G
    (n+s*((1+b+y+w)*(1+a+z+w)-w*(1+w)+d)
      +t*((1+b+x+z)*(1+a+x+y)-x*(1+x)+e)
      +s*t*(1+a+b+y+z))

theorem axis (x w y z a b F G n d e s : K) :
    inc x w y z a b F G n d e s 0 =
      value x w y z a b F G n +
      s*(inc x w y z a b F G n d e 1 0-value x w y z a b F G n-(w-d)) +
      (w-d)*s^2 := by
  unfold inc value
  grind only

set_option maxHeartbeats 800000 in
theorem interpolation (x w y z a b F G n d e s t : K) :
    (s+t)*inc x w y z a b F G n d e s t =
    s*inc x w y z a b F G n d e (s+t) 0 +
    t*inc x w y z a b F G n d e 0 (s+t) +
    (s+t)*s*t*(1+x+w+F+G+s+t) := by
  unfold inc value
  grind only

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem incident (a b R S g C W V t L k : K)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hq : L^2 ≤ Q a b V R S) :
    form (t*R) (t*S) g C (W-(1-t)*(a*R+b*S)) V-(t*L+k)^2 ≤
      t*(form R S g C W V-(L+k)^2) := by
  have := OrderedRing.mul_nonneg ht (show 0 ≤ Q a b V R S-L^2 by grind)
  have := OrderedRing.mul_nonneg hV hC
  have : 0 ≤ k^2 := OrderedRing.sq_nonneg
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind)
    (show 0 ≤ t*(Q a b V R S-L^2)+V*C+k^2 by grind)
  have := shrink_phi a b R S g C W V t L k
  grind

theorem opposite (x w y z a b F G n d e s t : K)
    (hx : 0 ≤ x) (hw : 0 ≤ w) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h1 : 0 ≤ inc x w y z a b F G n d e (s+t) 0)
    (h2 : 0 ≤ inc x w y z a b F G n d e 0 (s+t)) :
    0 ≤ inc x w y z a b F G n d e s t := by
  by_cases h : 0 < s+t
  · have := OrderedRing.mul_nonneg hs h1
    have := OrderedRing.mul_nonneg ht h2
    have := OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0 ≤ s+t by grind) hs) ht)
      (show 0 ≤ 1+x+w+F+G+s+t by grind)
    have := interpolation x w y z a b F G n d e s t
    apply Classical.byContradiction
    intro hneg
    have := OrderedRing.mul_pos h (show 0 < -inc x w y z a b F G n d e s t by grind)
    grind
  · have hs0 : s = 0 := by grind
    have ht0 : t = 0 := by grind
    subst s t
    rw [show (0:K)+0 = 0 by grind] at h1
    exact h1

/-- Sufficient half-line criterion, including a zero leading coefficient. -/
theorem half_line (a b c s : K) (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (ht : 0 ≤ b ∨ b^2 ≤ 4*a*c) :
    0 ≤ c+b*s+a*s^2 := by
  have h := OrderedRing.mul_nonneg ha (show 0 ≤ s^2 from OrderedRing.sq_nonneg)
  rcases ht with hb | hb
  · have := OrderedRing.mul_nonneg hb hs
    grind
  · by_cases h0 : a = 0
    · subst a
      have hsq : 0 ≤ b^2 := OrderedRing.sq_nonneg
      have hz : b = 0 := by
        by_cases hu : 0 < b
        · have := OrderedRing.mul_pos hu hu
          grind
        by_cases hl : b < 0
        · have := OrderedRing.mul_pos (show 0 < -b by grind) (show 0 < -b by grind)
          grind
        grind
      subst b
      grind
    have hsq : 0 ≤ (2*a*s+b)^2 := OrderedRing.sq_nonneg
    apply Classical.byContradiction
    intro hneg
    have := OrderedRing.mul_pos (show 0 < a by grind)
      (show 0 < -(c+b*s+a*s^2) by grind)
    grind

end DirectRemainder
