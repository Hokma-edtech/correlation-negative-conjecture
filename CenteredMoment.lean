import Std
/-!
# The centered coefficient of a four-terminal table

Scalar identities for the formal edge subtraction and the Schur complement.
The graph input, signed partition product and directed cycle expansion are
proved in the article. The seven-vertex coefficient expansion is separate.
-/
namespace CenteredMoment
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- T and P are the original triple (omitting 0) and total pairing
masses. S and U are the corresponding sums of pair products. X sums
pair times addable rank-two mass. F is the tree polynomial. -/
theorem expansion (D T P B S U X F : R) :
    2*D*(D*T-S)+D*(D*P-U)-(D^2*B-D*X+2*F) =
      D^2*(2*T+P-B)+D*(X-2*S-U)-2*F := by grind only

theorem additive (t p k u q l : R) :
    k+l-2*(t+u)-(p+q) = (k-2*t-p)+(l-2*u-q) := by grind only

/-- The derivative in direction i of the two-terminal minor,
divided by D, with d the normalized derivative in direction i. -/
def first (d a b v hi hj dv : R) : R :=
    d*(a*b-v)+hi*b+hj*a-dv

/-- The derivative in directions i,j of the one-terminal minor,
divided by D. The mixed derivative of its centered entry is -z. -/
def second (b d e f h k z : R) : R :=
    b*f+d*k+e*h-z

def thirdLog (a b c ab bc ca abc : R) : R :=
    abc - ab*c-bc*a-ca*b+2*a*b*c

/-- a,b,c and ab,bc,ca,abc are D derivatives divided by D.
v,w,u are the variance differences, x,y,z their derivatives. -/
theorem product_rule
    (a b c ab bc ca abc v w u x y z h12 h13 h21 h23 h31 h32 p q r g : R) :
    -((a*b*c-a*v-b*w-c*u-g)
      - first a b c v h12 h13 x
      - first b c a w h23 h21 y
      - first c a b u h31 h32 z
      + second ab a b c h13 h23 p
      + second bc b c a h21 h31 q
      + second ca c a b h32 h12 r
      - abc)
    = thirdLog a b c ab bc ca abc+p+q+r-x-y-z+g := by
  unfold first second thirdLog
  grind only

/-- The two-vertex determinant correction after multiplying by D². -/
theorem two_vertices (A B w a b c d : R) :
    (B*a^2+2*w*a*b+A*b^2)*(B*c^2+2*w*c*d+A*d^2) -
    (B*a*c+w*(a*d+b*c)+A*b*d)^2 -
    (A*B-w^2-w)*(a*d-b*c)^2 = w*(a*d-b*c)^2 := by grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem moment_sign (h s t g k : R)
    (idn : -k = h+s-t+g)
    (hh : 0 ≤ h) (hs : 0 ≤ s) (ht : t ≤ 0) (hg : 0 ≤ g) :
    k ≤ 0 := by grind

theorem variance_derivative (D d w r t : R)
    (positive : 0 < D) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (ht : D^3*t = -(2*w*r^2*d)) :
    t ≤ 0 := by
  have := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg hw (show 0 ≤ r^2 from OrderedRing.sq_nonneg)) hd
  apply Classical.byContradiction
  intro hp
  have := OrderedRing.mul_pos
    (OrderedRing.mul_pos (OrderedRing.mul_pos positive positive) positive)
    (show 0 < t by grind)
  grind

theorem component (l : List R) (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    rw [List.sum_cons]
    grind

theorem obstruction (l : List R) (h : ∀ x ∈ l, x ≤ 0)
    (eqn : 29791*l.sum = 1787330) : False := by
  have := component l h
  grind

end CenteredMoment
