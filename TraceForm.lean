import Std

/-!
# Diagonal and off-diagonal terms of the trace comparison

After spectral decomposition the imaginary diagonal terms give a
two-by-two form when the trace on the three-dimensional range is real.
Here we check the reduction, determinant expansion and positivity.
-/
namespace TraceForm
open Lean.Grind Std
variable {R : Type} [CommRing R]

def imag (a b t x y : R) : R :=
  let g := 1+a+b+t
  a*(1+2*a)*x^2+b*(1+2*b)*y^2-g*(1-2*g)*(x+y)^2 -
    (a*x+b*y+g*(x+y))^2

def cross (a b t : R) := -a*b+(a+b)*t+t^2+t

theorem diagonal (a b t x y : R) :
    imag a b t x y = (b+t)*(1+b+t)*x^2 +
      2*cross a b t*x*y+(a+t)*(1+a+t)*y^2 := by
  unfold imag cross
  grind only

theorem determinant (a b t : R) :
    (b+t)*(1+b+t)*((a+t)*(1+a+t))-(cross a b t)^2 =
    a*b*(1+a+b) + t*(4*a*b*(a+b)+a^2+6*a*b+b^2+a+b) +
      t^2*(4*a*b+a+b) := by
  unfold cross
  grind only

theorem off_diagonal (a b : R) :
    a*(1+a)*(b*(1+b))-(a*b)^2=a*b*(1+a+b) := by grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem quadratic (u v w x y : R) (hu : 0 < u) (h : 0 ≤ u*w-v^2) :
    0 ≤ u*x^2+2*v*x*y+w*y^2 := by
  have h1 := OrderedRing.mul_nonneg h (show 0 ≤ y^2 from OrderedRing.sq_nonneg)
  have h2 : 0 ≤ (u*x+v*y)^2 := OrderedRing.sq_nonneg
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos hu (show 0 < -(u*x^2+2*v*x*y+w*y^2) by grind)
  grind

theorem imaginary_nonneg (a b t x y : R) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) : 0 ≤ imag a b t x y := by
  rw [diagonal]
  apply quadratic
  · exact OrderedRing.mul_pos (by grind) (by grind)
  rw [determinant]
  have ab := OrderedRing.mul_pos ha hb
  have h₁ := OrderedRing.mul_pos ab (show 0 < 1+a+b by grind)
  have h₂ := OrderedRing.mul_pos ab (show 0 < a+b by grind)
  have h₃ : 0 ≤ a^2 := OrderedRing.sq_nonneg
  have h₄ : 0 ≤ b^2 := OrderedRing.sq_nonneg
  have h₅ := OrderedRing.mul_nonneg ht
    (show 0 ≤ 4*a*b*(a+b)+a^2+6*a*b+b^2+a+b by grind)
  have h₆ := OrderedRing.mul_nonneg (show 0 ≤ t^2 from OrderedRing.sq_nonneg)
    (show 0 ≤ 4*a*b+a+b by grind)
  grind
end TraceForm
