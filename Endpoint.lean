import Std

/-!
# Moving endpoint marks at a negative root

All equalities are division free. The graph supplies the three-terminal
masses, the affine coefficient formulas for the matrix numerators and
the rank-one mixed inequality. The last theorem transports the supported
quadratic form using the correction at the retained endpoint.
-/
namespace Endpoint
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- The normalized forest polynomial after inserting the three edges.
Here x,y already include the two endpoint marks. -/
theorem root (x y z d w k : R)
    (hk : (1+x+y)*k = (1+x)*(1+y)+d) :
    1+x+y+(z+w)+x*y+(x+y)*(z+w)+d =
      (1+x+y)*(w+z+k) := by
  grind only

/-- The line remains a level set of (X−h)/(Y+h).
The unscaled changes of B, A and k are t, ρ²t and ρt. -/
theorem line (X Y h p t : R) (hx : X-h=p*(Y+h)) :
    (X-p*t)-h=p*((Y-t)+h) ∧
    (X+Y)*(Y-h)=(1+p)*(Y^2-h^2) ∧
    (1+p)*t-t=p*t ∧ (1+p)*p*t-p*t=p^2*t := by
  have hm := congrArg (fun u : R => u*(Y-h)) hx
  grind only

/-- Expansion of the direction W on an arbitrary vector.
P,Q are diagonal forms and x,y are the two linear forms. -/
theorem direction (P Q x y p : R) :
    (1+p)*(P+x^2+p*(Q+y^2))-p*(P+Q+(x+y)^2)
      = P+p^2*Q+(x-p*y)^2 := by
  grind only

/-- The two off-diagonal columns of the numerator update. -/
theorem columns (x y p : R) :
    (1+p)*x-p*(x+y)=x-p*y ∧
    (1+p)*p*y-p*(x+y) = -p*(x-p*y) := by
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem cancel (p q : R) (hp : 0 < p) (h : 0 ≤ p*q) : 0 ≤ q := by
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos hp (show 0 < -q by grind)
  grind

/-- With g=cᵀNc and z=yᵀNc, the rank-one inequality is evaluated at
a parameter t satisfying g*t=−z. This gives the required square. -/
theorem rank_bound (g z t K : R) (_hg : 0 < g) (ht : g*t = -z)
    (hm : 0 ≤ K+2*t*g*z+t^2*g^2) : z^2 ≤ K := by
  have h1 := congrArg (fun x : R => 2*x*z) ht
  have h2 := congrArg (fun x : R => x^2) ht
  have he : K+2*t*g*z+t^2*g^2 = K-z^2 := by grind only
  rw [he] at hm
  grind

/-- The entire block increment is nonnegative, before diagonal correction. -/
theorem block (u v p z K : R) (h : z^2 ≤ K) :
    0 ≤ u^2-2*p*u*v+p^2*v^2+2*(u-p*v)*z+K := by
  have hs : 0 ≤ (u-p*v+z)^2 := OrderedRing.sq_nonneg
  grind

/-- With b'=0, a' positive and a≥ρ(Y−h), the correction B/a does
not decrease. U and V denote B/a and B'/a' respectively. -/
theorem cost (a b p Y h B B' U V : R) (ha : 0 < a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (ha' : 0 < a-p*b) (hband : p*(Y-h) ≤ a)
    (hB : (1+p)*B = Y-h) (hB' : (1+p)*B' = Y-h-b)
    (hU : a*U = B) (hV : (a-p*b)*V = B') : V ≤ U := by
  have h1 := congrArg (fun x : R => (a-p*b)*x) hB
  have h2 := congrArg (fun x : R => a*x) hB'
  have h3 := congrArg (fun x : R => (1+p)*(a-p*b)*x) hU
  have h4 := congrArg (fun x : R => (1+p)*a*x) hV
  have he : (1+p)*a*(a-p*b)*(U-V) = b*(a-p*(Y-h)) := by grind only
  have hz := OrderedRing.mul_nonneg hb (show 0 ≤ a-p*(Y-h) by grind)
  have hc := cancel _ (U-V)
    (OrderedRing.mul_pos (OrderedRing.mul_pos (show 0 < 1+p by grind) ha) ha')
    (by rw [he]; exact hz)
  grind

/-- Transport a supported form along the line. The common-potential
case uses u=0, so that no cost comparison is needed. -/
theorem transport (f f' delta diag u U V d : R)
    (he : f=f'+d*delta+diag+(U-V)*u^2)
    (hd : 0 ≤ d) (hdelta : 0 ≤ delta) (hdiag : 0 ≤ diag)
    (hcost : V ≤ U ∨ u=0) (hbase : 0 ≤ f') : 0 ≤ f := by
  have hp := OrderedRing.mul_nonneg hd hdelta
  cases hcost with
  | inl h =>
    have := OrderedRing.mul_nonneg (show 0 ≤ U-V by grind)
      (show 0 ≤ u^2 from OrderedRing.sq_nonneg)
    grind
  | inr h =>
    have h1 : f = f'+d*delta+diag := by grind only
    grind
/-- Cleared square in the stronger block bound. -/
theorem diagonal_slack (M u z : R) :
    M*u^2 ≤ M*(1+M)*(u+z)^2+(1+M)*z^2 := by
  have : 0 ≤ (M*u+(1+M)*z)^2 := OrderedRing.sq_nonneg
  grind

/-- V denotes y+1/2−h. After clearing denominators the slack
offsets the change in the endpoint correction. -/
theorem improved_cost (M a b p V B B' : R) (hb : 0 ≤ b)
    (h1 : (1+p)*B = V+b) (h2 : (1+p)*B' = V)
    (hbound : p*V*(1+M) ≤ (a-p*b)*(1+M+a)) :
    0 ≤ (1+p)*(1+M)*((a-p*b)*B-a*B')+b*a*(a-p*b) := by
  have h3 := congrArg (fun x : R => (1+M)*(a-p*b)*x) h1
  have h4 := congrArg (fun x : R => (1+M)*a*x) h2
  have he : (1+p)*(1+M)*((a-p*b)*B-a*B')+b*a*(a-p*b) =
    b*((a-p*b)*(1+M+a)-p*V*(1+M)) := by grind only
  rw [he]
  exact OrderedRing.mul_nonneg hb (by grind)
end Endpoint
