import Std

/-!
# Algebraic certificate for a matrix-stable obstruction above 90/89

This file proves strict positivity of the contrast Rayleigh difference
with denominators cleared, for symmetric two-by-two blocks over every
linearly ordered commutative ring. It also checks the exact four-mass ratio.
The determinant expansion is checked independently by MatrixBarrier.py.
Propagation to all matrices and nonrealizability are proved in the paper.
-/
namespace MatrixBarrier

open Lean.Grind Std
section Ordered
variable {R : Type} [CommRing R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private def sq (v : R) := v^2

private theorem sq_nonneg (v : R) : 0 ≤ sq v := OrderedRing.sq_nonneg

/-- The parameters a,b,ε are 207/184,24/184,20/184.
The block is [[p,r],[r,q]], d = pq − r². This definition is 184³
times the Rayleigh difference with respect to the two contrast variables. -/
def rayleigh (p q r d : R) : R :=
  184 * (207*p + 24*q) * (207*q + 24*p) -
    (184*d-24) * (32961 - 4416*d + 7360*(p+q+2*r))

private def sos (p q r v : R) : R :=
  77964743672 * sq (184*27*(p+q) - 20*v) +
  341619 * sq (184*33489*r - 7360*v) +
  529 * sq (39608*v + 184*301401)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem square_identity (p q r : R) :
    2105048079144 * rayleigh p q r (p*q-r*r) =
    sos p q r (184*(p*q-r*r)-24) + 33856*1917787436910 := by
  unfold sos rayleigh sq
  grind

private theorem sos_nonneg (p q r v : R) : 0 ≤ sos p q r v := by
  unfold sos
  have add : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → 0 ≤ x+y := by grind
  repeat' apply add
  all_goals apply OrderedRing.mul_nonneg
  all_goals first | exact sq_nonneg _ | grind

private theorem cancel (x y : R)
    (h : 2105048079144 * x = y + 33856*1917787436910) (hy : 0 ≤ y) :
    0 < x := by
  grind

theorem contrast_positive (p q r : R) :
    0 < rayleigh p q r (p*q-r*r) :=
  cancel _ _ (square_identity p q r) (sos_nonneg _ _ _ _)

end Ordered

def a : Rat := 9/8
def b : Rat := 3/23
def eps : Rat := 5/46
def u : Rat := 1+4*b
def A : Rat := (1+2*b)^2 + a*u
def n : Rat := (1+b)^4 - b^4 + 2*a*(1+2*b)^2 + a^2*u + eps

theorem margin :
    4*(a-b)^2*b^2 - (3*eps-2*a*b)^2 - 4*eps^2*(a+b)^2/a = 95/2238728 :=
  by decide +kernel

theorem violates_target :
    n*u/(A*A) = 197438745/195244729 ∧ 90/89 < n*u/(A*A) := by decide +kernel

end MatrixBarrier
