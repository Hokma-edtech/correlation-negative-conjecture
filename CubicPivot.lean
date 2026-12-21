import Std

/-!
# Scalar identities for the endpoint cubic

We verify the partial reciprocal of the normal form, its diagonal
Rayleigh difference, the discriminant argument and the edge coefficient.
The construction from the forest polynomial, differentiations of maps
and change of orthonormal basis are on paper.
-/
namespace ForestCubicPivot
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- Coordinates of a symmetric matrix of order three. -/
def det (a b d x y z : R) :=
  (a*b-d^2)*z-b*x^2+2*d*x*y-a*y^2

def normal (D V W c s t h N a b d x y z : R) :=
  a*b-d^2-D+2*(V*x+W*y)+c*z+z*(s*b+t*a-2*h*d)-
  (t*x^2-2*h*x*y+s*y^2)+N*det a b d x y z

/-- Partial inversion of the third diagonal coordinate, before translation. -/
theorem pivot (D V W c s t h N a b d x y z r : R) (hr : z*r=1) :
    -z*normal D V W c s t h N (a-r*x^2) (b-r*y^2) (d-r*x*y) (r*x) (r*y) (-r)
    = -det a b d x y z+D*z-2*(V*x+W*y)+c+(s*b+t*a-2*h*d)+N*(a*b-d^2) := by
  unfold normal det
  have := congrArg (fun q => q*(-2*(V*x+W*y)+c+(s*b+t*a-2*h*d)+
    N*(a*b-d^2)+b*x^2-2*d*x*y+a*y^2)) hr
  grind only

theorem translate (D V W c s t h N a b d x y z : R) :
    -det a b d x y (z+N)+D*(z+N)-2*(V*x+W*y)+c+
      (s*b+t*a-2*h*d)+N*(a*b-d^2)
    = -det a b d x y z+D*z-2*(V*x+W*y)+(s*b+t*a-2*h*d)+(c+D*N) := by
  unfold det
  grind only

theorem diagonal (a b d x y z k : R) :
    (a-y*z)*(b-x*z)-(-z)*(-x*y*z+a*x+b*y+d*z+k)
    = a*b+d*z^2+k*z := by grind only

theorem volume (s t h V W D : R) :
    det t s (-h) (-V) (-W) D =
      D*(s*t-h^2)-(s*V^2+2*h*V*W+t*W^2) := by
  unfold det
  grind only

/-- On the rank-one line with the bottom coordinate equal to one,
the difference from the constant term is exactly linear. -/
theorem coefficient (D V W c s t h N a b d x y l r : R)
    (hl : a*b-d^2+l=D) :
    normal D V W c s t h N (a+r*x^2) (b+r*y^2) (d+r*x*y) (r*x) (r*y) r
      +l*(1+N*r)
    = r*((b*x^2-2*d*x*y+a*y^2)+2*(V*x+W*y)+(s*b+t*a-2*h*d)+(c+D*N)) := by
  unfold normal det
  rw [← hl]
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem chain_bound (K h v : R) (hK : v^2 ≤ K) : 0 ≤ h^2+2*h*v+K := by
  have := OrderedRing.sq_nonneg (a := h+v)
  grind

private theorem cancel_pos (a b : R) (ha : 0 < a) (h : 0 ≤ a*b) : 0 ≤ b := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_lt_mul_of_pos_left (show b < 0 by grind) ha
  grind

/-- Homogenize the diagonal Rayleigh difference, including its leading
coefficient, before testing the discriminant. -/
theorem discriminant (a b d k : R)
    (h : ∀ x y : R, 0 ≤ d*x^2+k*x*y+a*b*y^2) :
    k^2 ≤ 4*a*b*d := by
  have hd := h 1 0
  have hab := h 0 1
  by_cases h1 : 0 < d
  · have := cancel_pos d (4*a*b*d-k^2) h1 (by have := h (-k) (2*d); grind)
    grind
  by_cases h2 : 0 < a*b
  · have := cancel_pos (a*b) (4*a*b*d-k^2) h2 (by have := h (2*a*b) (-k); grind)
    grind
  have hd0 : d=0 := by grind
  have hab0 : a*b=0 := by grind
  have h0 := h (-k) 1
  rw [hd0, hab0] at h0
  rw [hd0]
  grind

end ForestCubicPivot
