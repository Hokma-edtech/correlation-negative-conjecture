import TerminalEnergy

/-!
# A differential identity for splitting a vertex

The input is the list of tree components after removing the vertex.
For each component, z is its old incident weight, x is the part moved
to the new vertex, and r satisfies r*(1+z)=x. We check the finite
component sums, the Rayleigh response from the derivative data, and
the extrapolation of a negative value along a feasible ray.
-/

namespace StarSplit
open Lean.Grind Std TerminalEnergy

variable {R I : Type} [Field R]

/-- The two contributions for one pair of distinct components.
The first comes from adding a new edge and the second from L²/2. -/
theorem pair_weight (r s x y z w : R) (hr : r*(1+z)=x) (hs : s*(1+w)=y) :
    r*s*(1+z+w) + r*s = r*y+s*x := by
  rw [← hr, ← hs]
  grind only

def pairs (x r : I → R) : List I → R
  | [] => 0
  | i :: l => pairs x r l + r i*sum l x + x i*sum l r

theorem pairs_sum (l : List I) (x r : I → R) :
    pairs x r l = sum l x * sum l r - sum l (fun i => x i*r i) := by
  induction l with
  | nil => simp [pairs, sum]; grind only
  | cons i l ih =>
    simp only [pairs, ih, sum, List.map_cons, List.sum_cons]
    grind only

/-- Partition identity on a fixed forest, divided by the product of
the factors 1+z. The variable y is the marked edge weight. -/
theorem component_sum (l : List I) (x z r : I → R) (y : R)
    (hr : ∀ i ∈ l, r i*(1+z i)=x i) :
    y + (1+sum l x)*(1-sum l r) + pairs x r l =
      1+y+sum l (fun i => r i*(z i-x i)) := by
  have he : sum l (fun i => r i*(z i-x i)) =
      sum l (fun i => x i-r i-x i*r i) := by
    apply sum_congr
    intro i hi
    have := hr i hi
    grind only
  rw [he, sum_sub, sum_sub, pairs_sum]
  grind only

/-- Twice the differential operator, with N=Z_H and l,t,q its
derivatives along L,T,L², respectively. -/
def twice (N l t q X y : R) : R := 2*y*N+2*(1+X)*(N-l)+2*t+q

/-- Use Nf=(1-p)*N and the product rules for L,T,L². Here u=X-L log N.
The identity returns twice the Rayleigh difference. -/
theorem response (N l t q X y p lp tp qp u : R) (hu : l=(X-u)*N) :
    N * twice ((1-p)*N) ((1-p)*l-lp*N)
      ((1-p)*t-tp*N) ((1-p)*q-2*lp*l-qp*N) X y -
      ((1-p)*N) * twice N l t q X y =
      N^2 * (2*(1+u)*lp-2*tp-qp) := by
  unfold twice
  rw [hu]
  grind only

/-- With one variable, q is the second connection derivative and d
the first. The diagonal coefficient of the response is positive if d is. -/
theorem diagonal (p d q : R) (hq : q = -2*(1-p)*d) :
    2*p*d-q=2*d := by
  rw [hq]
  grind only

theorem radial (u l t q s : R) :
    2*(1+s*u)*(s*l)-2*s^2*t-s^2*q =
      s^2*(2*(1+u)*l-2*t-q)+2*s*(1-s)*l := by grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem extrapolate (u l t q s : R) (hs : 1 ≤ s) (hl : 0 ≤ l)
    (h : 2*(1+u)*l-2*t-q < 0) :
    2*(1+s*u)*(s*l)-2*s^2*t-s^2*q < 0 := by
  rw [radial]
  have hs' : 0 < s := by grind
  have hs2 : 0 < s^2 := by have := OrderedRing.mul_pos hs' hs'; grind
  have := OrderedRing.mul_pos hs2 (show 0 < -(2*(1+u)*l-2*t-q) by grind)
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ 2*s by grind)
    (OrderedRing.mul_nonneg (show 0 ≤ s-1 by grind) hl)
  grind

/-- The sign argument for two independent copies of the scale.
No integration result or graph monotonicity is assumed in this identity. -/
theorem scale_order (p q u v : R) (hu : 0 < u) (hv : 0 < v)
    (hp : 0 ≤ (p-q)*(u-v)) : 0 ≤ (p-q)*(-1/u-(-1/v)) := by
  have a : (-1/u)*u = (-1:R) := Field.div_mul_cancel (by grind)
  have b : (-1/v)*v = (-1:R) := Field.div_mul_cancel (by grind)
  have h : ((-1/u)-(-1/v))*(u*v)=u-v := by
    have h₁ := congrArg (fun w => w*v) a
    have h₂ := congrArg (fun w => w*u) b
    grind only
  rw [← h] at hp
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos (show 0 < -((p-q)*(-1/u-(-1/v))) by grind)
    (OrderedRing.mul_pos hu hv)
  grind

end StarSplit
