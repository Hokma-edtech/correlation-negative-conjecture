import TerminalEnergy

/-!
# A weighted Laplacian after deleting both endpoints

The graph supplies the root elimination formulas, the derivatives of
the row identity and the Laplacian sign hypothesis. Here we evaluate
their consequences on arbitrary vectors over a linearly ordered field.
-/

namespace SplitLaplacian
open Lean.Grind Std TerminalEnergy
variable {R I : Type} [Field R]

/-- All columns are evaluated on z and all matrices at (z,z).
k and L are the evaluations of K_W and L_W, respectively. -/
theorem response (q a b w k L c d C : R)
    (hc : c=q^2*b)
    (hd : d=(1-q)*c+q^2*w-2*q^2*(a-q*b))
    (hC : C=2*w*c-2*q^2*(k-L-q*b^2)) :
    2*c*d-q^2*C=2*q^4*(k-L-a^2+(b-a)^2) := by
  rw [hd,hC,hc]
  grind only

/-- The cancellation using C_z m. Here r=lᵀK_{diag z}z,
D=K_{diag l}[z], C=C_l[z], t=pᵀC_z l, and h=u''/2. -/
theorem centered (k L D a r C t h : R)
    (hk : k=D+C+a^2) (ht : t=r-D-C) (hh : h= -L+r) :
    h-t=k-L-a^2 := by grind only

/-- The shifted pinning identity, including the factor two. Here h=N_jj,
w=(Nz)_j, d=(diag K_{diag z})_j, r=(K_{diag z}z)_j, c=K_j[z]
and t is the shift λ/N_jj. -/
theorem shifted_row (h w d r c L l t : R) (ht : t*h=l) :
    2*((-L+r)+2*l*(d-w)+l^2*(1-h)-(r-c)) =
      2*(c-L)-2*t*(2*h*(w-d))+t^2*(2*h^2*(1-h)) := by
  rw [← ht]
  grind only

/-- r_j=p_j/m_j, d_j=(Bm)_j and a_j=(Bp)_j. The two sums
represent twice pᵀBl and twice the Laplacian form at p. -/
theorem split_sum (s : List I) (p l r d a D : I → R)
    (hr : ∀ j ∈ s, r j*(p j+l j)=p j)
    (hD : ∀ j ∈ s, D j=2*d j) :
    2*sum s (fun j => p j*(d j-a j)) =
    2*sum s (fun j => p j*(r j*d j-a j))+
      sum s (fun j => r j*l j*D j) := by
  rw [← sum_mul, ← sum_mul, ← sum_add]
  apply sum_congr
  intro j hj
  have he := congrArg (fun v : R => 2*v*d j) (hr j hj)
  rw [hD j hj]
  grind only

/-- Exact recovery of the enlarged pinned form at λ=−q*(y+b).
No division by the connection odds u is needed. -/
theorem reconstruction (q u k L a b y : R) (hq : q*(1+u)=1) :
    k-L-q*b^2+2*y*(a-q*b)+(1-q)*y^2 =
    (k-L-a^2+2*(-q*(y+b))*(b-a)+(-q*(y+b))^2*u) +
      (y+a-q*(y+b))^2 := by
  have he := congrArg (fun v : R => v*q*(y+b)^2) hq
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Inductive use of the split identity. -/
theorem split_nonneg (s : List I) (p l r d a D : I → R)
    (hr : ∀ j ∈ s, r j*(p j+l j)=p j)
    (hD : ∀ j ∈ s, D j=2*d j)
    (hl : ∀ j ∈ s, 0 ≤ l j)
    (hf : ∀ j ∈ s, 0 ≤ r j)
    (hi : ∀ j ∈ s, 0 ≤ D j)
    (hL : 0 ≤ sum s (fun j => p j*(r j*d j-a j))) :
    0 ≤ sum s (fun j => p j*(d j-a j)) := by
  have h := split_sum s p l r d a D hr hD
  have hs := sum_nonneg s (fun j => r j*l j*D j)
    (fun j hj => OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (hf j hj) (hl j hj)) (hi j hj))
  grind

/-- A nonnegative pencil gives the whole tagged vertex form by
one evaluation, also when u=0. -/
theorem pin_nonneg (q u k L a b y : R) (hq : q*(1+u)=1)
    (h : ∀ t : R, 0 ≤ k-L-a^2+2*t*(b-a)+t^2*u) :
    0 ≤ 2*q^2*(k-L-q*b^2+2*y*(a-q*b)+(1-q)*y^2) := by
  rw [reconstruction q u k L a b y hq]
  have hq2 : 0 ≤ q^2 := OrderedRing.sq_nonneg
  apply OrderedRing.mul_nonneg (by grind)
  have hs : 0 ≤ (y+a-q*(y+b))^2 := OrderedRing.sq_nonneg
  have := h (-q*(y+b))
  grind

/-- Minimize at t=−f/u. The conclusion is the strengthened
response bound multiplied by u. -/
theorem response_lower (q u P f H : R) (hu : 0 < u)
    (he : H=2*q^4*(P+f^2))
    (h : ∀ t : R, 0 ≤ P+2*t*f+t^2*u) :
    2*q^4*(1+u)*f^2 ≤ u*H := by
  let t := -f/u
  have ht : t*u = -f := Field.div_mul_cancel (by grind)
  have hp := OrderedRing.mul_nonneg (show 0 ≤ u by grind) (h t)
  have hsq := congrArg (fun v : R => v^2) ht
  have hlin := congrArg (fun v : R => v*f) ht
  have hb : 0 ≤ u*P-f^2 := by grind
  have h4 : 0 ≤ (q^2)^2 := OrderedRing.sq_nonneg
  have := OrderedRing.mul_nonneg h4 hb
  rw [he]
  grind

end SplitLaplacian
