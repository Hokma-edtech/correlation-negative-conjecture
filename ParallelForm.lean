import TerminalEnergy

/-!
# The scalar calculation for the parallel-path interior form

The first identities expand the elimination of the two boundary rows.
They use polynomial moments of the independent edge signs. The graph
interpretation of these moments and the path cofactor identities are in
the manuscript. The last theorem assembles arbitrary finite lists of
paths from pathwise quadratic estimates.
-/

namespace ParallelForm

open Lean.Grind Std TerminalEnergy

variable {R I : Type} [CommRing R]

/-- The extra edge shifts each diagonal by w, and the sign times
its modulus has first moment w and second moment w(1+w). -/
theorem extra_edge (P Q C w : R) :
    (P+w)*(Q+w) - (C^2 + 2*C*w + w*(1+w)) =
    P*Q-C^2+w*(P+Q-1-2*C) := by
  grind only

/-- At either pole, multiplying the opposite endpoint recurrence
by the first or last row of the tridiagonal inverse gives this formula. -/
theorem weighted_defect (u c t : R) :
    c*(t*(1+u)-c-t*(u-t*c)) = c*t-c^2*(1-t^2) := by
  grind only

theorem three_terminal (x y h c t : R) (hh : h=c*t) :
    (1+x+h)*(1+y+h)-c^2 =
    1+x+y+h+x*y+h*(x+y)+(h-c^2*(1-t^2)) := by
  rw [hh]
  grind only

/-- The expected determinant coefficients when Var C = H-D. -/
theorem mean_coefficients (X Y H D g : R) (hg : (1+X+Y)*g=X*Y+D) :
    (1+X+H)*(1+Y+H)-(H^2+H-D)=(1+X+Y)*(1+g+H) ∧
    (1+X+H)+(1+Y+H)-1-2*H=1+X+Y := by
  grind

/-- Numerator in the derivative of the scalar quotient. -/
theorem quotient_cross (S l H w n₀ n₁ : R) :
    (n₀+w*n₁)*S - n₁*(S*(l+H)+w*S) =
      S*(n₀-(l+H)*n₁) := by grind only

/-- Centering isolates the coefficient of the signed inverse block.
Here xx, yy, xy are the boundary forms, and r is the internal trace. -/
theorem center (X Y H D g C r xx yy xy : R)
    (hg : (1+X+Y)*g=X*Y+D) :
    let P := 1+X+H
    let Q := 1+Y+H
    let l := 1+g
    (P*Q-C^2)*r + Q*xx+P*yy+2*C*xy -
      (l+H)*((P+Q-1-2*C)*r + xx+yy+2*xy) =
    (2*l*(C-H)-((C-H)^2-(H-D)))*r +
      (Y-g)*xx + (X-g)*yy + 2*(C-H-l)*xy := by
  dsimp only
  have h := congrArg (fun z => z*r) hg
  grind only

/-- Conditional expectation onto one branch, after the variance from
all other branches has cancelled. -/
theorem path_sign (l c t e : R) (he : e^2=1) :
    2*l*c*(e-t) - (c^2*(e-t)^2-c^2*(1-t^2)) =
    2*(l+c*t)*c*(e-t) := by
  have h := congrArg (fun z => z*(c^2)) he
  grind only

/-- Collecting the centered mixed moment and the signed inverse. -/
theorem collect_mixed (l h xy yx c₁ c₂ r : R) :
    -l*(xy+yx)+c₁+c₂+2*(l+h)*r =
      -l*(xy+yx-2*r) + (c₁+c₂+2*h*r) := by grind only

/-- Path-product coordinates phi, psi at the two vertices and
eta = l_i^2/l_j^2. -/
theorem path_products (p q r s T eta : R)
    (hp : (1+p)*(1+r)=1+T) (hq : (1+q)*(1+s)=1+T)
    (he : eta*(1+p)=1+q) (hf : eta*(1+s)=1+r) :
    eta*p*s=q*r-T*(eta-1) := by
  have hh := congrArg (fun x => x*eta) hp
  have hi := congrArg (fun x => x*q) hf
  have hj := congrArg (fun x => x*eta) hq
  have hk := congrArg (fun x => x*r) he
  grind

/-- Off-diagonal form of h DD = abᵀ+baᵀ + h² T CC. -/
theorem dd_entry (h T u v u' v' p q r s eta : R)
    (hpath : eta*p*s=q*r-T*(eta-1)) :
    let cc := -(u'*v*(eta-1))
    let dd := h*p*s*(u*v'+eta*u'*v)
    h*dd = (h*u*p)*(h*v'*s)+(h*v*r)*(h*u'*q)+h^2*T*cc := by
  dsimp only
  have hh := congrArg (fun z => h^2*u'*v*z) hpath
  grind only

theorem dd_diagonal (h T u v p r m' : R) :
    h*(2*h*u*v*(p*r+T*m')) =
    2*(h*u*p)*(h*v*r)+h^2*T*(2*u*v*m') := by grind only

/-- After translating z by a multiple of m we have Uᵀz=α and Vᵀz=−α. -/
theorem centered_form (X Y g L α a b : R) :
    L+(Y-g)*α^2+(X-g)*(-α)^2 - 2*(1+g)*α*(-α)
      + 2*a*(-α)+2*b*α =
    L+(X+Y+2)*α^2 + 2*α*(b-a) := by grind only

section Bound

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- This scalar estimate avoids division even if a path has zero cost. -/
theorem path_square (L h c α : K) (hL : 0 ≤ L) (hc : 0 ≤ c) (hh : h^2 ≤ c*L) :
    0 ≤ L+c*α^2+2*α*h := by
  by_cases h0 : 0 < c
  · have h1 : 0 ≤ (c*α+h)^2 := OrderedRing.sq_nonneg
    apply Classical.byContradiction
    intro hbad
    have h2 := OrderedRing.mul_lt_mul_of_pos_left
      (show L+c*α^2+2*α*h < 0 by grind) h0
    grind
  · have h1 : c = 0 := by grind
    rw [h1] at hh ⊢
    have he : h=0 := by
      by_cases hp : 0 < h
      · have := OrderedRing.mul_pos hp hp
        grind
      · by_cases hn : h < 0
        · have := OrderedRing.mul_pos (show 0 < -h by grind) (show 0 < -h by grind)
          grind
        · grind
    rw [he]
    grind

/-- The pathwise estimates assemble into the full sign. The scalar
term pole is the sum of the two nonnegative pole contributions. -/
theorem assembled (paths : List I) (L h c : I → K) (α M pole : K)
    (hL : ∀ i ∈ paths, 0 ≤ L i) (hc : ∀ i ∈ paths, 0 ≤ c i)
    (hh : ∀ i ∈ paths, (h i)^2 ≤ c i*L i)
    (hb : sum paths c ≤ M+2) (hp : 0 ≤ pole) :
    0 ≤ pole + sum paths L + (M+2)*α^2 + 2*α*sum paths h := by
  have hs := sum_nonneg paths (fun i => L i+c i*α^2+2*α*h i)
    (fun i hi => path_square _ _ _ α (hL i hi) (hc i hi) (hh i hi))
  have aux : ∀ x : K, x*α^2 = α^2*x := by intro x; grind only
  simp only [aux, sum_add, sum_mul] at hs
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ M+2-sum paths c by grind)
    (show 0 ≤ α^2 from OrderedRing.sq_nonneg)
  grind

end Bound

end ParallelForm
