import TerminalEnergy

/-!
# A single negative direction and diagonal correction

The inputs are scalar evaluations of the response form. We check
nonnegativity on the orthogonal complement even at a null vector,
the diagonal argument, the finite weighted correction, and the
rank-one estimate for the residue. The graph identities, continuity
and the spectral theorem are used in the paper.
-/
namespace Response
open Lean.Grind Std TerminalEnergy

variable {R I : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- On span(z,m,V), a linear functional cuts out a nonnegative subspace.
Here D[z,V]=0, D[V]=D[m]=h and D[V,m]=g is nonzero. -/
theorem orthogonal (d f h g l n v : R) (hh : h ≤ 0) (hg : g < 0)
    (H : ∀ a b c : R, a*l+b*n+c*v=0 →
       0 ≤ a^2*d+2*a*b*f+b^2*h+2*b*c*g+c^2*h) : 0 ≤ d := by
  have hs (c : R) : 0 ≤ c^2*(-h) := OrderedRing.mul_nonneg
    OrderedRing.sq_nonneg (by grind)
  by_cases hv : v=0
  · by_cases hl : l=0
    · have := H 1 0 0 (by grind)
      grind
    · let a := -n/l
      have ha : a*l = -n := Field.div_mul_cancel hl
      let c := -(a^2*d+2*a*f+h+1)/(2*g)
      have hc : c*(2*g) = -(a^2*d+2*a*f+h+1) :=
        Field.div_mul_cancel (by grind)
      have := H a 1 c (by grind)
      have := hs c
      grind
  · let c := -l/v
    have hc : c*v = -l := Field.div_mul_cancel hv
    have := H 1 0 c (by grind)
    have := hs c
    grind

/-- The two changes of separation probability under successive
contractions, including a strictly positive first drop. -/
theorem spoke (first ratio sep middle last : R)
    (h : 0 ≤ first) (hr : 0 < ratio) (hv : middle < sep)
    (hj : last ≤ middle) : 0 < first+ratio*(sep-last) := by
  have := OrderedRing.mul_pos hr (show 0 < sep-last by grind)
  grind

/-- Take V=m+2e_v, U=m+2e_j. On the line z=m−tU the hypothesis
is nonnegativity when D[z,V]=0. The diagonal entry is d. -/
theorem diagonal (h alpha beta d : R) (hh : h ≤ 0)
    (ha : 0 < alpha) (hb : 0 < beta)
    (H : ∀ t : R, h-2*alpha-t*(h-2*beta)=0 →
        0 ≤ h-2*t*(h-2*d)+t^2*h) : 0 ≤ d := by
  let t := (h-2*alpha)/(h-2*beta)
  have ht : t*(h-2*beta)=h-2*alpha := Field.div_mul_cancel (by grind)
  have hp : 0 < t := by
    apply Classical.byContradiction
    intro he
    have := OrderedRing.mul_nonneg (show 0 ≤ -t by grind)
      (show 0 ≤ -(h-2*beta) by grind)
    grind
  have hx := H t (by grind)
  have hs := OrderedRing.mul_nonneg (show 0 ≤ (1-t)^2 from OrderedRing.sq_nonneg)
    (show 0 ≤ -h by grind)
  apply Classical.byContradiction
  intro he
  have := OrderedRing.mul_pos hp (show 0 < -d by grind)
  grind

/-- The distinguished summand is strictly positive. -/
theorem strict_total (m d other h : R) (hm : 0 < m) (hd : 0 < d)
    (hr : 0 ≤ other) (he : h=-(m*d+other)) : h < 0 := by
  have := OrderedRing.mul_pos hm hd
  grind

/-- Weighted Cauchy after projection off m, with z_i=m_i*q_i
and r_i=m_i*D_ii. A is D[z] and D[m] = -sum r. -/
theorem corrected (l : List I) (q r : I → R) (A : R)
    (hr : ∀ i ∈ l, 0 ≤ r i) (hs : 0 < sum l r)
    (H : ∀ t : R, sum l (fun i => q i*r i) = t * sum l r →
      0 ≤ A+2*t*sum l (fun i => q i*r i)-t^2*sum l r) :
    0 ≤ A+sum l (fun i => (q i)^2*r i) := by
  let t := sum l (fun i => q i*r i)/sum l r
  have ht : t*sum l r = sum l (fun i => q i*r i) :=
    Field.div_mul_cancel (by grind)
  have hv := TerminalEnergy.variance l r q t hr ht.symm
  have h := H t ht.symm
  rw [← ht] at h
  grind

/-- Nonnegativity of C_z[y] from matrix stability on y+t z. -/
theorem curvature (a b c : R) (ha : 0 < a)
    (h : ∀ t : R, 0 ≤ c+2*t*b*a+t^2*a^2) : 0 ≤ c-b^2 := by
  let t := -b/a
  have ht : t*a = -b := Field.div_mul_cancel (by grind)
  have hh := h t
  have e : c+2*t*b*a+t^2*a^2=c-b^2 := by
    have e' : t*a+b=0 := by grind only
    have := congrArg (fun x : R => x^2) e'
    grind only
  rwa [e] at hh

/-- Complete the square in C_{p-s e_i}. The final term of rank one
vanishes on the hyperplane (Ne_i)ᵀy=0. The remaining first square
comes from the upper left entry of the full residue matrix. -/
theorem residue (s B P L I u v : R) (hs : 1 < s)
    (hS : 0 ≤ (s-1)*B-P)
    (hC : 0 ≤ P-2*(s-1)*L+(s-1)^2*I)
    (hu : u=0) :
    0 ≤ v^2+B-s*(I+u^2)+P-2*s*L+s^2*I := by
  have h := OrderedRing.mul_nonneg (show 0 ≤ s by grind) hC
  have sq := OrderedRing.mul_nonneg (show 0 ≤ s-1 by grind)
    (show 0 ≤ v^2 from OrderedRing.sq_nonneg)
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (show 0 < s-1 by grind)
    (show 0 < -(v^2+B-s*(I+u^2)+P-2*s*L+s^2*I) by grind)
  subst u
  grind

end Response
