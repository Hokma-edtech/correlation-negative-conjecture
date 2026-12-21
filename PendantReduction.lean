import Std

/-!
# Replacing a branch by a terminal leaf

All identities are polynomial after clearing the positive discrete masses.
The graph supplies the nonnegative derivative of a probe and the lower
bound on the derivative under a terminal attachment. In the final
two-interior case the only analytic input is scalar Cauchy--Schwarz.
-/
namespace PendantReduction
open Lean.Grind Std
variable {K : Type} [CommRing K]

def defect (t x y z : K) := t-x*y-x*z-y*z

theorem triple_add (t r x y z u v w : K) :
    defect (t+r+x*(v+w)+y*(u+w)+z*(u+v)) (x+u) (y+v) (z+w) =
    defect t x y z + defect r u v w := by
  unfold defect
  grind only

theorem pairing_add (p r x y u v : K) :
    p+r+x*v+u*y-(x+u)*(y+v) = p-x*y+(r-u*v) := by grind only

/-- Numerator after removing the branch root from the terminal set. -/
def numerator (e x u v b : K) := (1+x)*(e+v)+b-v-u^2

/-- A new leaf of activity h at the branch mean potential p. -/
theorem leaf (e w p j b h : K) :
    numerator e (w+h) (w*p+h*p) (j+w*p^2+h*p^2) b =
      (1+w+h)*(e+j)+b-j := by
  unfold numerator
  grind only

theorem replace (e x u v b f w p j d : K) :
    numerator (e+f) (x+w) (u+w*p) (v+j+w*p^2) (b+d) -
      numerator e (x+w) (u+w*p) (v+w*p^2) b =
      (1+x+w)*(f+j)+d-j := by
  unfold numerator
  grind only

/-- d−j is the difference of the centered terms and t the derivative
of the denominator. The constant part has zero derivative. -/
theorem derivative (g t f j d : K) :
    g*(t*(f+j))-t*(g*(f+j)+d-j) = (j-d)*t := by grind only

theorem budget (n k r m : Nat) (h : r ≤ n)
    (hmin : m ≤ n-r+1+(k+1)) :
    (n+1=m → k=2 → r ≤ 3) ∧ (n+3=m → k=3 → r ≤ 2) := by omega

theorem degrees (r j : Nat) (hr : r ≤ 3) (hj : 1 ≤ j)
    (hd : 3*j+1 ≤ 2*r) (h1 : j=1 → 3 ≤ r) : j=1 ∧ r=3 := by omega

/-- Removing the denominators in the two-interior formula.
x,y denote second moments and u,v first moments. -/
theorem bridge (a b x y u v : K) :
    let g := (1+a)*(1+b)
    g*((a+b)*(x+y)-(u+v)^2) -
      (1+a+b)*((1+b)*(a*x-u^2)+(1+a)*(b*y-v^2)) =
      b*(1+b)*(x+u^2)+a*(1+a)*(y+v^2)-2*g*u*v := by
  dsimp only
  grind only

theorem bridge_square (a b x y u v : K) :
    a*b*(b*(1+b)*(x+u^2)+a*(1+a)*(y+v^2)-2*(1+a)*(1+b)*u*v) =
    (1+a)*(1+b)*(b*u-a*v)^2 +
      b^2*(1+b)*(a*x-u^2)+a^2*(1+a)*(b*y-v^2) := by grind only

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem transfer (g t j d e f : K)
    (hg : 0 < g) (ht : 0 ≤ t) (hj : 0 ≤ j-d)
    (he : g^2*(e-f) = (j-d)*t) (h : e < 0) : f < 0 := by
  have := OrderedRing.mul_nonneg hj ht
  by_cases hf : f < 0
  · exact hf
  · have := OrderedRing.mul_pos (OrderedRing.mul_pos hg hg) (show 0 < f-e by grind)
    grind

theorem bridge_sign (a b x y u v : K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : u^2 ≤ a*x) (hv : v^2 ≤ b*y) :
    0 ≤ b*(1+b)*(x+u^2)+a*(1+a)*(y+v^2)-2*(1+a)*(1+b)*u*v := by
  have hA : 0 ≤ 1+a := by grind
  have hB : 0 ≤ 1+b := by grind
  have sq (w : K) : 0 ≤ w^2 := OrderedRing.sq_nonneg
  by_cases ha0 : a = 0
  · have he : u = 0 := by
      by_cases h : u=0
      · exact h
      · rcases (show u < 0 ∨ 0 < u by grind) with h|h
        · have := OrderedRing.mul_pos (show 0 < -u by grind) (show 0 < -u by grind)
          grind
        · have := OrderedRing.mul_pos h h
          grind
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hb hB) hx
    grind
  by_cases hb0 : b = 0
  · have he : v = 0 := by
      by_cases h : v=0
      · exact h
      · rcases (show v < 0 ∨ 0 < v by grind) with h|h
        · have := OrderedRing.mul_pos (show 0 < -v by grind) (show 0 < -v by grind)
          grind
        · have := OrderedRing.mul_pos h h
          grind
    have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hA) hy
    grind
  have h1 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hA hB) (sq (b*u-a*v))
  have h2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (sq b) hB)
    (show 0 ≤ a*x-u^2 by grind)
  have h3 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (sq a) hA)
    (show 0 ≤ b*y-v^2 by grind)
  have h4 := bridge_square a b x y u v
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (OrderedRing.mul_pos (show 0 < a by grind)
    (show 0 < b by grind))
    (show 0 < -(b*(1+b)*(x+u^2)+a*(1+a)*(y+v^2)-2*(1+a)*(1+b)*u*v) by grind)
  grind

end PendantReduction
