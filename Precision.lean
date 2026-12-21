import Std

/-!
# Inverse connection matrices

We work with the scalar identities supplied by first-edge decomposition,
then prove the equivalence of the two quadratic tests from adjoint data.
The forest interpretation and construction of the maps are on paper.
-/
namespace ForestPrecision
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- The two exclusive masses are those of separated forests with a probe
in the left or the right tree. The joint mass cancels. -/
theorem first_edge (w a b c : R) :
    w*((a+c)-(b+c))-w*(a+b) = -2*(w*b) := by grind only

/-- Summing first-edge events gives a unit row in the matrix product. -/
theorem vertex_row (C r delta : R) (h : r = -2*(C-delta)) :
    2*C+r=2*delta := by grind only

/-- In the edge row the missing probability u is the event that g
is absent although the probe lies in its endpoints' common tree. -/
theorem edge_row (w a b u : R) :
    let p := w*(a+b)
    let c := u+p
    2*w*p+p-w*((a+c)+(b+c)) = -2*w*u := by
  dsimp only
  grind only

theorem diagonal_row (w p q u : R) (hp : p=w*q) (h : p+q+u=1) :
    (w+1)*p = w*(1-u) := by
  rw [hp] at h ⊢
  have := congrArg (fun x => w*x) h
  grind only

/-- The expression with T=P-v e_sᵀ agrees with the extended pinned test.
Here v is the scalar pairing and u is the pairing with P C' e_s. -/
theorem projection (C D v u : R) :
    C-D+2*v*(u-v) = C-v^2-(D-2*v*u+v^2) := by grind only

/-- Duplication of the merged vertex adds exactly s² to the vertex
block. The change from P to T removes this term. -/
theorem cancellation (common s old new : R) :
    common+new-((common+s^2+old)-2*s*s+s^2) = new-old := by
  grind only

/-- The scalar form of the two Schur complements, written using
U[x]=C[x]−(vᵀx)², V[y]=C'⁻¹[y], f=C'Tᵀ, g=C⁻¹T.
The two remainder maps are U[x−gy] and V[y−fx] respectively. -/
structure Data (X Y R : Type) where
  U : X → R
  V : Y → R
  mixed : X → Y → R
  f : X → Y
  g : Y → X
  left : X → Y → R
  right : X → Y → R

variable {X Y : Type}

def Data.primal (D : Data X Y R) (x : X) := D.U x-D.V (D.f x)
def Data.dual (D : Data X Y R) (y : Y) := D.V y-D.U (D.g y)

variable [LE R]

structure Valid (D : Data X Y R) : Prop where
  left : ∀ x y, D.left x y = D.U x - 2*D.mixed x y + D.U (D.g y)
  right : ∀ x y, D.right x y = D.V y - 2*D.mixed x y + D.V (D.f x)
  xpair : ∀ x, D.mixed x (D.f x) = D.V (D.f x)
  ypair : ∀ y, D.mixed (D.g y) y = D.U (D.g y)
  left_sign : ∀ x y, 0 ≤ D.left x y
  right_sign : ∀ x y, 0 ≤ D.right x y

theorem residual (D : Data X Y R) (h : Valid D) (x : X) :
    D.primal x = D.left x (D.f x) + D.dual (D.f x) := by
  unfold Data.primal Data.dual
  rw [h.left, h.xpair]
  grind only

theorem reverse_residual (D : Data X Y R) (h : Valid D) (y : Y) :
    D.dual y = D.right (D.g y) y + D.primal (D.g y) := by
  unfold Data.primal Data.dual
  rw [h.right, h.ypair]
  grind only

variable [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem order_iff (D : Data X Y R) (h : Valid D) :
    (∀ x, 0 ≤ D.primal x) ↔ (∀ y, 0 ≤ D.dual y) := by
  constructor
  · intro hp y
    rw [reverse_residual D h]
    have := h.right_sign (D.g y) y
    have := hp (D.g y)
    grind
  · intro hd x
    rw [residual D h]
    have := h.left_sign x (D.f x)
    have := hd (D.f x)
    grind

theorem direction_iff (D : Data X Y R) (h : Valid D) (x : X) :
    0 ≤ D.primal x ↔ -D.left x (D.f x) ≤ D.dual (D.f x) := by
  rw [residual D h]
  grind

end ForestPrecision
