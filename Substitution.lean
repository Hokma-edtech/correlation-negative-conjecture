import Std

/-!
# A two-pole quadratic form and substitution with interior probes

The scalar conditional moments come from the graph decomposition in
the paper. All normalization identities use cleared denominators.
-/
namespace ForestSubstitution
open Lean.Grind Std

variable {R : Type} [CommRing R]

def pinned (C C' v v' : R) := C-C'+2*v*(v'-v)

def reduced (t V₀ V₁ J g L R' : R) :=
  t*(V₁-V₀-(g-L-R')^2)-J

/-- Schur complement obtained by minimizing the coordinate of the second pole. -/
theorem pole_square (t V₀ V₁ J g L R' : R) :
    pinned ((1-t)*(V₀+L^2+R'^2)+t*(V₁+g^2)) (V₀+(L+R')^2+J)
      ((1-t)*L+t*g) (L+R') =
    reduced t V₀ V₁ J g L R' + 2*t*(1-t)*(g-L)^2 := by
  unfold pinned reduced
  grind only

/-- The diagonal case with the three-terminal normalized masses X,Y,H,T.
The numerator is exactly twice the slack in the three-terminal inequality. -/
theorem diagonal (X Y H T : R) :
    let s := 1+X+Y
    let k := H+T
    2*(X*Y*k*(s+k)-(T*s-X*k)*(T*s-Y*k)) =
      2*s*(X*Y*H-(T-X*Y-H*(X+Y))*T) := by
  dsimp only
  grind only

/-- The two-edge path has zero reduced form. L,R' are its conditional
assignment probabilities. -/
theorem path (t L R' : R)
    (hl : L*R'*(1-t)=t*(1-L-R')) :
    reduced t (1-L^2-R'^2) 0 (-2*L*R') 1 L R' = 0 := by
  unfold reduced
  grind only

/-- p is the use probability of the effective edge and b is the probability
of connection without using it. In the separated law the conditional
covariance J contributes only when the two poles are externally connected. -/
theorem averaging (p b t V₀ V₁ J W g L R' : R)
    (hb : t*(1-b)=p) :
    t*(W+(1-p)*V₀+p*V₁+b*J) =
      t*(W+V₀+J+p*(g-L-R')^2)+p*reduced t V₀ V₁ J g L R' := by
  unfold reduced
  have hm := congrArg (fun x => x*J) hb
  grind only

/-- A scalar response in either exterior is preserved by the path lift. -/
theorem lift (L R' z l r k a b u : R) (hk : (1-l-r)*k=z) :
    (L-k*l)*a+(R'-k*r)*b+k*(l*a+r*b+(1-l-r)*u) =
      L*a+R'*b+z*u := by
  rw [← hk]
  grind only

/-- The correction for the substitution is a product of two signed
quantities. The additive constants of the two tests cancel. -/
theorem identity (t S p p' K K' C C' D D' v v' : R)
    (h : t*C = t*(D+K-K')+p*S)
    (h' : t*C' = t*(D'+K-K')+p'*S) :
    t*pinned C C' v v' = t*pinned D D' v v'+(p-p')*S := by
  unfold pinned
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- No sign of the original graph form is assumed. The two scalar
matching hypotheses encode the conditional expectations for the two
graphs, and the remaining inputs are the exterior and interior tests. -/
theorem nonnegative (t S p p' K K' C C' D D' v v' : R)
    (h : t*C = t*(D+K-K')+p*S)
    (h' : t*C' = t*(D'+K-K')+p'*S)
    (ht : 0 < t) (hs : 0 ≤ S) (hp : p' ≤ p)
    (he : 0 ≤ pinned D D' v v') : 0 ≤ pinned C C' v v' := by
  have hi := identity t S p p' K K' C C' D D' v v' h h'
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ t by grind) he
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ p-p' by grind) hs
  apply Classical.byContradiction
  intro hneg
  have h₃ := OrderedRing.mul_lt_mul_of_pos_left
      (show pinned C C' v v' < 0 by grind) ht
  grind

end ForestSubstitution
