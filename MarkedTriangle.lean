import Std

/-!
# The energy derivative forced by a triangle containing a mark

R and S are twice the shifted masses and C is four times the shifted
defect, so the computation works over an ordered commutative ring.
-/
namespace MarkedTriangle
open Lean.Grind Std
variable {K : Type} [CommRing K]

def Q (R S x y z : K) : K := (R+S)^2*x+S^2*y+R^2*z

/-- Product rule for the two graph counts with one mark inserted.
The lower-case x,y,z,c and E stand for the derivatives of X,Y,Z,d
and the discrete mass D, respectively. -/
theorem derivative (D E X Y Z d x y z c : K) :
    let A := D*(1+Y+Z)
    let A' := E*(1+Y+Z)+D*(y+z)
    let n := (1+X)*A+D*(Y*Z+d)
    let n' := x*A+(1+X)*A'+E*(Y*Z+d)+D*(y*Z+Y*z+c)
    let R := 2*Y+1
    let S := 2*Z+1
    4*(A*n'-n*A') =
      D^2*(Q R S x y z+2*(R+S)*c-(4*d+1)*(y+z)) := by
  dsimp only
  unfold Q
  grind only

def F (q l k r : K) : K := r^2*q+r*l-k

theorem scale (R S x y z c C r : K) :
    Q (r*R) (r*S) x y z+2*(r*R+r*S)*c-C*(y+z) =
      F (Q R S x y z) (2*(R+S)*c) (C*(y+z)) r := by
  unfold Q F
  grind only

theorem difference (q l k r : K) :
    r*F q l k 1-F q l k r=(1-r)*(r*q+k) := by
  unfold F
  grind only

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Nonnegativity at the first deletion and failure at the current
weights force negative energy and failure at every larger scale. -/
theorem obstruction (q l k b : K) (hk : 0 ≤ k) (hb : 0 < b)
    (hb' : b < 1) (h0 : 0 ≤ F q l k b) (h1 : F q l k 1 < 0) :
    q < 0 ∧ ∀ r : K, 1 ≤ r → F q l k r < 0 := by
  have hn := OrderedRing.mul_pos hb (show 0 < -F q l k 1 by grind)
  have hs := difference q l k b
  have hl : b*q+k < 0 := by
    by_cases h : b*q+k < 0
    · exact h
    · have := OrderedRing.mul_nonneg (show 0 ≤ 1-b by grind)
        (show 0 ≤ b*q+k by grind)
      grind
  have hq : q < 0 := by
    by_cases h : q < 0
    · exact h
    · have := OrderedRing.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ q by grind)
      grind
  refine ⟨hq, ?_⟩
  intro r hr
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ r-b by grind) (show 0 ≤ -q by grind)
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ r-1 by grind)
    (show 0 ≤ -(r*q+k) by grind)
  have h4 := OrderedRing.mul_pos (show 0 < r by grind) (show 0 < -F q l k 1 by grind)
  have h5 := difference q l k r
  grind

theorem signs (R S x y z : K) (hr : 0 < R) (hs : 0 < S)
    (hx : 0 ≤ x+y) (hy : 0 ≤ x+z) (hq : Q R S x y z < 0) :
    x < 0 ∧ 0 < y ∧ 0 < z := by
  unfold Q at hq
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ S^2 from OrderedRing.sq_nonneg) hx
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ R^2 from OrderedRing.sq_nonneg) hy
  by_cases h : x < 0
  · grind
  · have := OrderedRing.mul_nonneg (show 0 ≤ R*S by
      have := OrderedRing.mul_pos hr hs
      grind) (show 0 ≤ x by grind)
    grind

end MarkedTriangle
