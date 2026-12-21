import Nine

/-!
For a marked side meeting a cut at three terminals, the derivative of
the probability of connecting all three is a linear functional of the
wedge of the two terminal tables.  The inequalities used to compare two
tables already imply the sign of this functional.
-/
namespace TripleConnection
open Lean.Grind Std Nine
variable {R : Type} [CommRing R]

/-- Numerator of the derivative after translation.  The connected masses
are Q(x,y,z)+t and B((x,y,z),(a,b,c))+e. -/
def numerator (x y z a b c t e : R) :=
  (1+x+y+z)*(pol x y z a b c+e) - (a+b+c)*(Q x y z+t)

theorem translation (x y z a b c t e r : R) :
    numerator (x-r*a) (y-r*b) (z-r*c) a b c
      (t-r*e-r^2*Q a b c) (e+2*r*Q a b c) =
    numerator x y z a b c t e := by
  unfold numerator pol Q
  grind only

theorem split (x y z a b c t e A : R) :
    numerator x y z a b c t e =
      numerator x y z A b c t e + (a-A)*numerator x y z 1 0 0 t 0 := by
  unfold numerator pol
  grind only

theorem squares (x y z a b c : R) :
    2*(a+b+c)*((x+y+z)*pol x y z a b c-(a+b+c)*Q x y z) =
      ((a+b+c)*x-(x+y+z)*a)^2 +
      ((a+b+c)*y-(x+y+z)*b)^2 +
      ((a+b+c)*z-(x+y+z)*c)^2 + 2*(x+y+z)^2*Q a b c := by
  unfold pol Q
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
private theorem sq (x : R) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have := OrderedRing.mul_nonneg h h
    grind
  · have hn : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg hn hn
    grind

theorem quadratic (x y z a b c : R)
    (hs : 0 < a+b+c) (hq : 0 ≤ Q a b c) :
    (a+b+c)*Q x y z ≤ (x+y+z)*pol x y z a b c := by
  have he := squares x y z a b c
  have h1 := sq ((a+b+c)*x-(x+y+z)*a)
  have h2 := sq ((a+b+c)*y-(x+y+z)*b)
  have h3 := sq ((a+b+c)*z-(x+y+z)*c)
  have h4 := OrderedRing.mul_nonneg (sq (x+y+z)) hq
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos hs
    (show 0 < (a+b+c)*Q x y z-(x+y+z)*pol x y z a b c by grind)
  grind

/-- If r is the charge assigned to the pivot, the two other
coordinates of the translated table both dominate it. -/
theorem charge (α m n r : R)
    (hr : r*(m+n)=m*n) (hp : 0 < m+n) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (ha : 0 ≤ α) (hb : α ≤ 1) :
    0 ≤ α^2*r ∧ α^2*r ≤ m ∧ α^2*r ≤ n := by
  have hm' := Nine.charge m n r 0 hr hp
  have hn' := Nine.charge m n r 1 hr hp
  have hs : 0 ≤ r := by
    have := OrderedRing.mul_nonneg hm hn
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_pos hp (show 0 < -r by grind)
    grind
  have := OrderedRing.mul_nonneg (sq α) hs
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-α by grind)
    (OrderedRing.mul_nonneg (show 0 ≤ 1+α by grind) hs)
  grind

theorem linear (x y z a b c r : R)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hy : r ≤ y) (hz : r ≤ z)
    (ha : 0 < a) (h1 : 0 ≤ b+c) (h2 : 0 ≤ a+c) (h3 : 0 ≤ a+b) :
    (a+b+c)*r ≤ pol x y z a b c := by
  have := OrderedRing.mul_nonneg hx h1
  have := OrderedRing.mul_nonneg (show 0 ≤ y-r by grind) h2
  have := OrderedRing.mul_nonneg (show 0 ≤ z-r by grind) h3
  have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) hr
  unfold pol
  grind

/-- Pivot in the first position.  In the application H=a+b+c+u,
r=(a/H)^2 R₁ and t is the translated defect. -/
theorem sign (x y z a b c r t D u : R)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hy : r ≤ y) (hz : r ≤ z)
    (ha : 0 < a) (h1 : 0 ≤ b+c) (h2 : 0 ≤ a+c) (h3 : 0 ≤ a+b)
    (hq : 0 ≤ Q a b c) (hd : 0 ≤ D) (hu : 0 ≤ u)
    (ht : (a+b+c+u)*(t-r) ≤ D) :
    0 ≤ numerator x y z a b c t (D+u) := by
  have hs : 0 < a+b+c := by grind
  have hb := linear x y z a b c r hx hr hy hz ha h1 h2 h3
  have hq' := quadratic x y z a b c hs hq
  have hd' := Nine.absorb D t 1 (a+b+c) (a+b+c+u) 1 r hd
    (by grind) (by grind) (by grind) (by grind) ht
  have := OrderedRing.mul_nonneg (show 0 ≤ x+y+z by grind) (show 0 ≤ D+u by grind)
  unfold numerator
  grind

end TripleConnection
