import Std

/-!
# A centered quartic obstruction

The graph input is an ordered set of test nodes and the secant signs
obtained from the two axes. A repeated left node is allowed.
-/
namespace ForestCenteredQuartic
open Lean.Grind Std
variable {R : Type} [CommRing R]

def normal (D E L M N P x y : R) :=
  x^2*y^2-D*y^2-E*x^2+L*x*y+M*x+N*y+P

def quartic (E M C U V x : R) := -4*E*x^4+4*M*x^3+C*x^2+U*x+V

theorem centered (D E L M N P x y : R) :
    4*(x^2-D)*normal D E L M N P x y-(2*y*(x^2-D)+L*x+N)^2 =
      quartic E M (4*(P+D*E)-L^2) (-4*D*M-2*L*N) (-4*D*P-N^2) x := by
  unfold normal quartic
  grind only

def secant (E M C U a b : R) :=
  -4*E*(a^3+a^2*b+a*b^2+b^3)+4*M*(a^2+a*b+b^2)+C*(a+b)+U

def second (E M C a b c : R) :=
  -4*E*(a^2+b^2+c^2+a*b+a*c+b*c)+4*M*(a+b+c)+C

theorem first_difference (E M C U V a b : R) :
    quartic E M C U V b-quartic E M C U V a =
      (b-a)*secant E M C U a b := by
  unfold quartic secant
  grind only

theorem repeated_node (D E L M N P a y : R)
    (hd : D=a^2) (hz : N= -L*a) :
    secant E M (4*(P+D*E)-L^2) (-4*D*M-2*L*N) a a =
      8*a*normal D E L M N P a y := by
  subst D N
  unfold normal secant
  grind only

theorem second_difference (E M C U a b c : R) :
    secant E M C U b c-secant E M C U a b =
      (c-a)*second E M C a b c := by
  unfold second secant
  grind only

theorem third_difference (E M C a b c d : R) :
    second E M C b c d-second E M C a b c =
      (d-a)*(4*M-4*E*(a+b+c+d)) := by
  unfold second
  grind only

theorem recover (E M C a b c d : R) :
    second E M C a b c =
      C+4*E*(a*b+a*c+a*d+b*c+b*d+c*d)+(a+b+c)*(4*M-4*E*(a+b+c+d)) := by
  unfold second
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem positive (a b : R) (h : 0 < a*b) (ha : 0 < a) : 0 < b := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ -b by grind)
  grind

private theorem lower (a b x y : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a ≤ x) (hy : b ≤ y) :
    0 ≤ x*y-a*b := by
  have := OrderedRing.mul_nonneg (show 0 ≤ x-a by grind) hb
  have := OrderedRing.mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ y-b by grind)
  grind

theorem obstruction (E M C U a x b c d : R)
    (he : 0 < E) (ha : 0 ≤ a) (hx : a ≤ x)
    (hb : x ≤ b) (hc : b < c) (hd : c < d)
    (h1 : 0 ≤ secant E M C U a b)
    (h2 : secant E M C U b c < 0)
    (h3 : 0 < secant E M C U c d) :
    M > E*(3*x+a) ∧ C < -12*E*x*(x+a) := by
  have ht1 := second_difference E M C U a b c
  have ht2 := second_difference E M C U b c d
  have ht3 := third_difference E M C a b c d
  have hn := positive (c-a) (-second E M C a b c) (by grind) (by grind)
  have hp := positive (d-b) (second E M C b c d) (by grind) (by grind)
  have ht := positive (d-a) (4*M-4*E*(a+b+c+d)) (by grind) (by grind)
  have he0 : 0 ≤ E := by grind
  have hx0 : 0 ≤ x := by grind
  have hm := OrderedRing.mul_nonneg he0 (show 0 ≤ b+c+d-3*x by grind)
  constructor
  · grind
  · have hs : 0 ≤ a*b+a*c+a*d+b*c+b*d+c*d-3*x*(x+a) := by
      have := lower a x a b ha hx0 (by grind) hb
      have := lower a x a c ha hx0 (by grind) (by grind)
      have := lower a x a d ha hx0 (by grind) (by grind)
      have := lower x x b c hx0 hx0 hb (by grind)
      have := lower x x b d hx0 hx0 hb (by grind)
      have := lower x x c d hx0 hx0 (by grind) (by grind)
      grind
    have := OrderedRing.mul_nonneg he0 hs
    have := OrderedRing.mul_nonneg (show 0 ≤ a+b+c by grind)
      (show 0 ≤ 4*M-4*E*(a+b+c+d) by grind)
    have := recover E M C a b c d
    grind

end ForestCenteredQuartic
