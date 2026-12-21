import Std

/-!
Algebraic verification of the one-sided cubic test. The graph probes
and the realizability of the terminal tables are supplied on paper.
-/
namespace TwoStar
open Lean.Grind Std
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1600000

def Q (x y z : R) := x*y+x*z+y*z
def B (x y z a b c : R) := x*(b+c)+y*(a+c)+z*(a+b)

theorem affine (x y z a b c u d t : R) :
    d-B (x-t*a) (y-t*b) (z-t*c) a b c-u =
    d-B x y z a b c-u+2*t*Q a b c := by
  unfold B Q
  grind only

theorem cubic (x y z a b c r T d t g : R) :
    T-t*d-Q (x-t*a) (y-t*b) (z-t*c)-g+
        Q (x-t*a) (y-t*b) (z-t*c-r) =
    T-t*d-r*((x-t*a)+(y-t*b))-g := by
  unfold Q
  grind only

theorem append (x y z a b c r u δ : R) :
    Q x y z+δ+r*(x+y)=Q x y (z+r)+δ ∧
    r*(a+b)+u+B x y z a b c=B x y (z+r) a b c+u := by
  unfold Q B
  constructor <;> grind only

theorem correction (F J K L W D S δ : R) :
    (F+D)*(J+K)-(L+S)*W-(F*(J+K)-(L+δ)*W)
      = D*(J+K)-(S-δ)*W := by grind only

variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R]

theorem root_bound (C δ q : R) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hc : C ≤ 0 ∨ C*(C+q) ≤ δ*(δ+q)) : C ≤ δ := by
  rcases hc with h | h
  · grind
  by_cases t : C ≤ δ
  · exact t
  have := OrderedRing.mul_pos (show 0 < C-δ by grind) (show 0 < C+δ+q by grind)
  grind

theorem sign (F J K L W D S δ g H q : R)
    (hk : 0 ≤ K) (hw : 0 ≤ W) (hb : W ≤ H*J)
    (hD : 0 ≤ D) (hg : H*g=D) (hH : 0 < H)
    (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (ht : S-g ≤ 0 ∨ (S-g)*(S-g+q) ≤ δ*(δ+q))
    (base : 0 ≤ F*(J+K)-(L+δ)*W) :
    0 ≤ (F+D)*(J+K)-(L+S)*W := by
  have h := root_bound (S-g) δ q hq hδ ht
  have hg' : 0 ≤ g := by
    by_cases g0 : 0 ≤ g
    · exact g0
    have := OrderedRing.mul_pos hH (show 0 < -g by grind)
    grind
  have := OrderedRing.mul_nonneg hg' (show 0 ≤ H*J-W by grind)
  have := OrderedRing.mul_nonneg hw (show 0 ≤ g+δ-S by grind)
  have := OrderedRing.mul_nonneg hD hk
  subst D
  grind

end TwoStar
