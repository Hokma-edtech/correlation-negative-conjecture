import Std

/-!
# Opposite direct edges and the order of the contraction defects

The hypotheses are the scalar data at a negative interior minimum.
The proof uses only a linearly ordered commutative ring. Divisions by
positive variables are cleared, including the Hessian estimate.
-/
namespace Imbalance
open Lean.Grind Std
variable {K : Type} [CommRing K]

/-- Here p=b+1/2, q=a+1/2, J=F+1/4, k=G+1/4. The constant
term n of the shifted total mass cancels. -/
theorem coefficients (p q J k y z D E n : K) :
    let S := y+z
    let A := y*z+p*S+J
    let B := y*z+q*S+k
    let nx := (y+p)*(z+q)+E
    let ny := (z+p)*(y+q)+D
    let L := A+B+(y+p)*(y+q)+(z+p)*(z+q)-nx-ny-S*(p+q+S)
    let M := (y+p)*B+(z+q)*A-S*nx-n
    let N := (z+p)*B+(y+q)*A-S*ny-n
    let P := A*B-S*n
    L = J+k-D-E-2*y*z ∧
    4*(P+D*E)-L^2 =
      4*J*k+4*D*E-(J+k-D-E)^2+2*S*(M+N)
       -2*(J+k-D-E)*(y^2+z^2)+4*(J+k)*y*z := by
  dsimp only
  constructor <;> grind only

/-- The two equations use the vanishing gradient. -/
theorem stationary (X Y D E t : K) :
    -(2*X*(Y^2-E)-2*(t+X*Y)*Y) = 2*t*Y+2*E*X ∧
    -(2*Y*(X^2-D)-2*(t+X*Y)*X) = 2*t*X+2*D*Y := by
  constructor <;> grind only

theorem gap_identity (x w : K) :
    let X := 2*x+1
    let Y := 2*w+1
    8*X^2*Y^2+4*X^2+4*Y^2-12*X*Y*(X+Y)+12*X*Y =
      (8*x*w-1)^2+64*(x*w)^2+32*x*w*(x+w)+3 := by
  dsimp only
  grind only

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

private theorem sq_upper (a b : K) (hb : 0 ≤ b) (h : a^2 ≤ b^2) :
    a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (show 0 < a-b by grind) (show 0 < a+b by grind)
  grind

theorem hessian (X Y D E t : K) (hd : 1 ≤ 4*D) (he : 1 ≤ 4*E)
    (hx : 0 ≤ X^2-D) (hy : 0 ≤ Y^2-E)
    (hp : (X*Y-t)^2 ≤ (X^2-D)*(Y^2-E)) :
    X^2+Y^2 ≤ 8*X*Y*t := by
  have sx : 0 ≤ X^2 := OrderedRing.sq_nonneg
  have sy : 0 ≤ Y^2 := OrderedRing.sq_nonneg
  have h1 := OrderedRing.mul_nonneg sy hx
  have h2 := OrderedRing.mul_nonneg sx hy
  have h3 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg sx sy)
    (show 0 ≤ (X^2-D)*(Y^2-E)-(X*Y-t)^2 by grind)
  have h4 : 0 ≤ (Y^2*(X^2-D)-X^2*(Y^2-E))^2 := OrderedRing.sq_nonneg
  have h5 := sq_upper (2*X*Y*(X*Y-t)) (Y^2*(X^2-D)+X^2*(Y^2-E))
    (by grind) (by grind)
  have h6 := OrderedRing.mul_nonneg sy (show 0 ≤ 4*D-1 by grind)
  have h7 := OrderedRing.mul_nonneg sx (show 0 ≤ 4*E-1 by grind)
  grind

theorem gap (x w r H T t : K) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hr : 4*r ≤ 2*x+2*w+1)
    (ht : 4*t = 4*T-(2*x+1)*(2*w+1)-4*(H-r))
    (hh : (2*x+1)^2+(2*w+1)^2 ≤ 8*(2*x+1)*(2*w+1)*t) :
    2*H+r < 2*T := by
  have hp := gap_identity x w
  dsimp only at hp
  have h0 := OrderedRing.mul_pos (show 0 < 2*x+1 by grind) (show 0 < 2*w+1 by grind)
  have h1 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hx hw)
    (show 0 ≤ x+w by grind)
  have h2 : 0 ≤ (8*x*w-1)^2 := OrderedRing.sq_nonneg
  have h3 : 0 ≤ (x*w)^2 := OrderedRing.sq_nonneg
  have h4 := OrderedRing.mul_nonneg (show 0 ≤ (2*x+1)*(2*w+1) by grind)
    (show 0 ≤ 2*x+2*w+1-4*r by grind)
  have h5 : 4*t*((2*x+1)*(2*w+1)) =
      (4*T-(2*x+1)*(2*w+1)-4*(H-r))*((2*x+1)*(2*w+1)) := by rw [ht]
  apply Classical.byContradiction
  intro hn
  have h6 := OrderedRing.mul_nonneg (show 0 ≤ (2*x+1)*(2*w+1) by grind)
    (show 0 ≤ 2*H+r-2*T by grind)
  grind


theorem gradient_bound (X Y D E t : K) (hx : 0 < X) (hy : 0 < Y)
    (hd : 1 ≤ 4*D) (he : 1 ≤ 4*E) (ht : X^2+Y^2 ≤ 8*X*Y*t) :
    X+Y ≤ (2*t*Y+2*E*X)+(2*t*X+2*D*Y) := by
  have ht' : 1 ≤ 4*t := by
    have h1 : 0 ≤ (X-Y)^2 := OrderedRing.sq_nonneg
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos (OrderedRing.mul_pos hx hy)
      (show 0 < 1-4*t by grind)
    grind
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ X by grind) (show 0 ≤ 4*E-1 by grind)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ Y by grind) (show 0 ≤ 4*D-1 by grind)
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ X+Y by grind) (show 0 ≤ 4*t-1 by grind)
  grind

/-- A negative discriminant coefficient at the minimum forces H > r.
Here Z = J k + D E and T = y z. -/
theorem order (Z H r y z g : K) (hz : 0 ≤ Z) (hh : 0 ≤ H)
    (hy : 0 ≤ y) (hw : 0 ≤ z) (hg : 0 ≤ g)
    (hgap : 2*H+r < 2*y*z)
    (hc : 4*Z-4*(H-r)^2+2*(y+z)*g-4*(H-r)*(y^2+z^2)+8*H*y*z < 0) :
    r < H := by
  apply Classical.byContradiction
  intro hn
  have h1 : 0 ≤ (y-z)^2 := OrderedRing.sq_nonneg
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ r-H by grind)
    (show 0 ≤ y^2+z^2-(r-H) by grind)
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ y+z by grind) hg
  have h4 := OrderedRing.mul_nonneg hh (OrderedRing.mul_nonneg hy hw)
  grind

theorem small_baseline (m y z : K) (hm : 0 ≤ m) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : m^2 < y*z) :
    2*m < y+z := by
  have hs : 0 ≤ (y-z)^2 := OrderedRing.sq_nonneg
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ 2*m-y-z by grind)
    (show 0 ≤ 2*m+y+z by grind)
  grind

/-- U is the larger of y,z. -/
theorem defect_spread (m y z U F G : K)
    (hm : 0 ≤ m) (hs : 2*m ≤ y+z) (hu : U ≤ y+z) (hu2 : U^2 ≤ y^2+z^2)
    (hf : 0 ≤ F) (hg : 0 ≤ G) (hF : F ≤ m+U) (hG : G ≤ m+U) :
    2*(F-G)^2 ≤ 2*(y^2+z^2)+5*m*(y+z) := by
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ m+U-(F-G) by grind)
    (show 0 ≤ m+U+(F-G) by grind)
  have h2 := OrderedRing.mul_nonneg hm (show 0 ≤ y+z-2*m by grind)
  have h3 := OrderedRing.mul_nonneg hm (show 0 ≤ y+z-U by grind)
  grind

/-- Final bound in the notation of the paper, with g=M+N.
We use 4 J k = 4 H^2 - (F-G)^2. -/
theorem imbalance (H r m y z F G g D E : K)
    (hr : 0 ≤ r) (hh : r < H) (hde : 0 ≤ D*E)
    (hs : 0 ≤ y+z) (hg : 2*m ≤ g)
    (hf : 2*(F-G)^2 ≤ 2*(y^2+z^2)+5*m*(y+z))
    (hc : 4*H^2-(F-G)^2+4*D*E-4*(H-r)^2+2*(y+z)*g
         -4*(H-r)*(y^2+z^2)+8*H*y*z < 0) :
    8*r^2+4*(4*r-1)*y*z+3*m*(y+z) < (8*(H-r)+2)*(y-z)^2 := by
  have h1 := OrderedRing.mul_nonneg hr (show 0 ≤ H-r by grind)
  have h2 := OrderedRing.mul_nonneg hs (show 0 ≤ g-2*m by grind)
  grind

end Imbalance
