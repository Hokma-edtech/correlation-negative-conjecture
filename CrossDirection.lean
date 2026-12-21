import Std

/-!
# Splits with a missing direct edge

The mixed derivatives on the smaller graph supply the row identities and
the coefficients of a two-coordinate rational function. The reductions
below are over an ordered commutative ring and use no division.
-/
namespace CrossDirection
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- The second-derivative terms and mixed derivatives cancel between
a diagonal entry and the corresponding row applied to m. -/
theorem row (diag rowVal L K n a u v b c t : R)
    (hd : diag = L-K+n^2+2*t*u+t^2*b)
    (hr : rowVal = K-L+2*t*v+t^2*c)
    (h1 : u+v = -n) (h2 : b+c = 1) (ha : a = n-t) :
    diag+rowVal = a^2 := by
  have h3 := congrArg (fun x : R => 2*t*x) h1
  have h4 := congrArg (fun x : R => t^2*x) h2
  grind only

/-- Discriminant of the reciprocal of the directional resolvent. -/
theorem discriminant (x y a b c w : R) :
    let n := a*x^2+2*c*x*y+b*y^2
    let A := a*x+b*y
    let D := (a*b-w)*x*y
    let L := D*(x+y)
    n*A*L-n^2*D-L^2 =
      (a*b-w)*x^2*y^2*(((a-c)*x-(b-c)*y)^2+(w-c^2)*(x+y)^2) := by
  grind only

/-- With (n+L s)/(1+A s+D s²), f and g are the two coefficients
after the constant. Here Q is the value of B on the test direction. -/
theorem complete_square (n A D L t f g Q : R)
    (hf : f+n*A=L) (hg : g+A*f+n*D=0) (hq : Q=g+2*t*f+t^2*n) :
    n*Q = n*A*L-n^2*D-L^2+(f+t*n)^2 := by
  have h1 := congrArg (fun u : R => n*u) hg
  have h2 := congrArg (fun u : R => n*u) hq
  have h3 := congrArg (fun u : R => f*u) hf
  have h4 := congrArg (fun u : R => L*u) hf
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Sign for arbitrary support once the positive simple-pole expansion
is given. The three sums are F''(0)/2, −F'(0), and F(0). -/
theorem residue_sign (poles : List (R × R)) (t : R)
    (h : ∀ a ∈ poles, 0 ≤ a.1) :
    0 ≤ (poles.map (fun a => a.1*a.2^2)).sum
      - 2*t*(poles.map (fun a => a.1*a.2)).sum
      + t^2*(poles.map (fun a => a.1)).sum := by
  induction poles with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    grind
  | cons a tail ih =>
    have h1 := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have h2 := OrderedRing.mul_nonneg (h a (List.mem_cons_self))
      (show 0 ≤ (t-a.2)^2 from OrderedRing.sq_nonneg)
    simp only [List.map_cons, List.sum_cons]
    have h3 : a.1*a.2^2 - 2*t*(a.1*a.2) + t^2*a.1 = a.1*(t-a.2)^2 := by grind only
    grind

/-- Sign on the two-coordinate direction including the free shift t. -/
theorem direction (x y a b c w t f g Q : R)
    (hw : w ≤ a*b) (hc : c^2 ≤ w)
    (hn : 0 < a*x^2+2*c*x*y+b*y^2)
    (hf : f+(a*x^2+2*c*x*y+b*y^2)*(a*x+b*y)=(a*b-w)*x*y*(x+y))
    (hg : g+(a*x+b*y)*f+(a*x^2+2*c*x*y+b*y^2)*((a*b-w)*x*y)=0)
    (hq : Q=g+2*t*f+t^2*(a*x^2+2*c*x*y+b*y^2)) : 0 ≤ Q := by
  have h := complete_square _ _ _ _ _ _ _ _ hf hg hq
  have h0 := discriminant x y a b c w
  dsimp only at h0
  rw [h0] at h
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ w-c^2 by grind)
    (show 0 ≤ (x+y)^2 from OrderedRing.sq_nonneg)
  have h2 : 0 ≤ ((a-c)*x-(b-c)*y)^2 := OrderedRing.sq_nonneg
  have h3 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg (show 0 ≤ a*b-w by grind)
      (show 0 ≤ x^2 from OrderedRing.sq_nonneg))
    (show 0 ≤ y^2 from OrderedRing.sq_nonneg))
    (show 0 ≤ ((a-c)*x-(b-c)*y)^2+(w-c^2)*(x+y)^2 by grind)
  have h4 : 0 ≤ (f+t*(a*x^2+2*c*x*y+b*y^2))^2 := OrderedRing.sq_nonneg
  apply Classical.byContradiction
  intro bad
  have h5 := OrderedRing.mul_pos hn (show 0 < -Q by grind)
  grind

/-- A negative row gives a negative split with a single full coordinate. -/
theorem singleton (m d r z : R)
    (hm : 0 < m) (hr : r < 0) (he : d+r=z^2) :
    m*r-m^2*d < 0 := by
  have hz : 0 ≤ z^2 := OrderedRing.sq_nonneg
  have h1 := OrderedRing.mul_pos hm (show 0 < -r by grind)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ m^2 from OrderedRing.sq_nonneg)
    (show 0 ≤ d by grind)
  grind

/-- The scale step on a split or its reflection. -/
theorem radial (f t d : R) (hf : f < 0) (ht : 1 ≤ t) (hd : 0 ≤ d) :
    t^2*f+t*(1-t)*d < 0 := by
  have h1 := OrderedRing.mul_pos (show 0 < t by grind) (show 0 < t by grind)
  have h2 := OrderedRing.mul_pos h1 (show 0 < -f by grind)
  have h3 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg
    (show 0 ≤ t by grind) (show 0 ≤ t-1 by grind)) hd
  have h4 : t^2*f= -(t*t*(-f)) := by grind only
  grind

/-- For the feasible interval [-a,b], one endpoint of the concave
quadratic is no higher than the initial value. -/
theorem lower_endpoint (a b f slope Q : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hQ : 0 ≤ Q) :
    f-a*slope-a^2*Q ≤ f ∨ f+b*slope-b^2*Q ≤ f := by
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ a^2 from OrderedRing.sq_nonneg) hQ
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ b^2 from OrderedRing.sq_nonneg) hQ
  by_cases hs : 0 ≤ slope
  · have := OrderedRing.mul_nonneg ha hs
    grind
  · have := OrderedRing.mul_nonneg hb (show 0 ≤ -slope by grind)
    grind

end CrossDirection
