import Std

/-!
# Composition of the normalized connection response

These are the scalar polynomial identities after conditioning the two
networks on whether their poles are connected. All denominators are
cleared. The conditioning argument and the geometry are on paper.
-/

namespace Composition
open Lean.Grind Std
variable {R : Type} [CommRing R]

/-- Here delta = g - L - M and the covariance term is J.
The result is the symmetric pole form divided by the separation
probability. -/
theorem pole (x L M delta V₀ V₁ J : R) :
    let g := L+M+delta
    let K := (1+x)*(V₀+(L+M)^2+J)-(V₀+L^2+M^2)-x*(V₁+g^2)
    2*(M-x*delta)*(L-x*delta)-K-2*x*(1+x)*delta^2 =
      x*(V₁-V₀-delta^2)-(1+x)*J := by
  dsimp only
  grind only

/-- The off-diagonal block of J for pieces in parallel. -/
theorem parallel_cross (a b h A B H : R) :
    (b+h)*(A+H)+(a+h)*(B+H)
      -(a*B+b*A+h*(A+B)+(a+b)*H) = 2*h*H := by
  grind only

/-- The rank-one correction in a parallel join, multiplied by xy(x+y). -/
theorem parallel_variance (x y h H : R) :
    x*y*(x+y)*4*h*H - 2*x*y*(1+x+y)*(h+H)^2
      + 2*y*(x+y)*(1+x)*h^2 + 2*x*(x+y)*(1+y)*H^2 =
    2*(y*h-x*H)^2 := by
  grind only

/-- Restriction to one side in series. The probabilities of the
states 10, 01 and 00 are a, b and 1-a-b respectively.
The identity is multiplied by ab. -/
theorem series_side (a b c d h K : R) :
    let g := 1-a-b
    let k := b*(1-a)
    let l := a*(1-b)
    let c' := k*c
    let d' := d+l*c-2*(1-b)*h
    let h' := b*(h-a*c)
    a*b*(2*c'*d'-k*K)-2*(a*b+g)*h'^2 =
      b*k*(a*(2*c*d-K)-2*(a+g)*h^2) := by
  dsimp only
  grind only

/-- A mixed entry in series. Each primed vector coordinate on
the right-hand side of the composition law has been multiplied
by s², and the mixed response coefficient by s². -/
theorem series_cross (x y a b u A B U : R) :
    let s := 1+x+y
    let l := (1+y)*(a+b-u)-b
    let r := (1+x)*(A+B-U)-B
    let c₁ := s*y*b+x*y*l
    let d₁ := s*((1+y)*a+x*u)+x*y*l
    let c₂ := s*((1+x)*A+y*U)+x*y*r
    let d₂ := s*x*B+x*y*r
    let K := (s+x*y)*(a*A+b*B+x*u*(A+B)+y*(a+b)*U)
             -s*(b*B+x*u*B+y*b*U)-x*y*s*u*U
    c₁*d₂+d₁*c₂-s^2*K = 2*x*y*(s+x*y)*l*r := by
  dsimp only
  grind only

/-- A residual inner product z recovers the original response k. -/
theorem sphere (c d h C D H k w : R) :
    let z := c*D+d*C-k-2*w*h*H
    (c+d)*(C+D)-((c-d)*(C-D)+4*w*h*H+2*z) = 2*k := by
  dsimp only
  grind only

end Composition
