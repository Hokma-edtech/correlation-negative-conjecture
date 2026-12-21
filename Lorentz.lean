import Std

/-!
Algebra underlying the comparison through the Lorentz cone.
The reverse Cauchy--Schwarz inequality is an explicit hypothesis.
-/
namespace Lorentz
open Lean.Grind Std
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1500000

def Q (x y z : R) := x*y+x*z+y*z
def B (x y z a b c : R) := x*(b+c)+y*(a+c)+z*(a+b)

theorem expansion (x y z j k l a b : R) :
    Q (b*x+a*j) (b*y+a*k) (b*z+a*l) =
      b^2*Q x y z + a^2*Q j k l + a*b*B x y z j k l := by
  unfold Q B
  grind only

theorem translate (x y z a b c t d : R) (hd : d=B x y z a b c + 2*t*Q a b c) :
    d=B (x+t*a) (y+t*b) (z+t*c) a b c ∧
    Q x y z + t*d = Q (x+t*a) (y+t*b) (z+t*c) + t^2*Q a b c := by
  subst d
  unfold Q B
  constructor <;> grind only

theorem shift (x y z a b c f : R) (hf : 2*f=1) :
    B (f+x) (f+y) (f+z) a b c = a+b+c+B x y z a b c ∧
    4*Q (f+x) (f+y) (f+z)+1=4*(1+x+y+z+Q x y z) := by
  unfold Q B
  have hf' : 4*f^2=1 := by
    calc
      _ = (2*f)*(2*f) := by grind only
      _ = 1 := by rw [hf]; grind only
  constructor <;> grind

variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R]

theorem product (a b x y T c : R)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ T)
    (h : T*(b^2*x^2+a^2*y^2+a*b*c) ≤ a^2*b^2) :
    T*(c+2*x*y) ≤ a*b := by
  have hs : 0 ≤ (b*x-a*y)^2 := by
    by_cases hn : 0 ≤ b*x-a*y
    · have := OrderedRing.mul_nonneg hn hn
      grind
    · have hn' : 0 ≤ a*y-b*x := by grind
      have := OrderedRing.mul_nonneg hn' hn'
      grind
  have := OrderedRing.mul_nonneg ht hs
  by_cases hp : 0 < T*(c+2*x*y)-a*b
  · have := OrderedRing.mul_pos (OrderedRing.mul_pos ha hb) hp
    grind
  · grind

theorem comparison (a b x y T c d : R)
    (h : T*(c+2*x*y) ≤ a*b) (hd : c*d ≤ 2*x*y*T) :
    0 ≤ a*b - c*(T+d) := by grind

end Lorentz
