import Std

/-! Scalar product identity for a chain of two-vertex layers. -/
namespace ChainLayer
open Lean.Grind Std
variable {R : Type} [CommRing R]

def join (g u c v d : R) := (1+g)*u*v + c*v + u*d

/-- Two networks glued across a pair with an optional intermediate rung.
Upper-case symbols denote derivatives in their respective end marks. -/
theorem product (g u c v d U C V D : R) :
    join g U C v d * join g u c V D -
    join g u c v d * join g U C V D = (u*C-c*U)*(v*D-d*V) := by
  unfold join
  grind only

def layer (x y z w : R) :=
  (x*w-y*z)^2+x*w*(1+x+w)+y*z*(1+y+z)

/-- The test edges are the two missing rungs of the four-cycle. -/
theorem four_cycle (x y z w : R) :
    ((1+x+z)*(1+y+w))*((1+x+y)*(1+z+w)) -
    ((1+x)*(1+y)*(1+z)*(1+w)-x*y*z*w)*(1+x+y+z+w) =
    layer x y z w := by
  unfold layer
  grind only

theorem equal_weights (t : R) : layer t t t t = 2*t^2+4*t^3 := by
  unfold layer
  grind only

theorem rank_one (a b c d : R) : (a*c)*(b*d) = (a*d)*(b*c) := by grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem positive (x y z w : R) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    0 < layer x y z w := by
  have h1 := OrderedRing.mul_pos (OrderedRing.mul_pos hx hw) (show 0 < 1+x+w by grind)
  have h2 := OrderedRing.mul_pos (OrderedRing.mul_pos hy hz) (show 0 < 1+y+z by grind)
  have hs : 0 ≤ (x*w-y*z)^2 := OrderedRing.sq_nonneg
  unfold layer
  grind

theorem counts (k n m : Nat) (hn : 2*k+2 ≤ n) (hm : 4*k+2 ≤ m) :
    k ≤ (n-2)/2 ∧ k ≤ (m-2)/4 := by omega
end ChainLayer
