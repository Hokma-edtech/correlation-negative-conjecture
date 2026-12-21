import Std

/-!
The normalized polynomial on a harmonic triple. The external coefficient
calculation assigns the 463 terms to four classes under cyclic permutation
and collection in a, b, c. Here the identities for all four classes and
the final nonnegativity are checked in the Lean kernel. The shifted entry
at i is 1 + yᵢ in this notation.
-/
namespace HarmonicTriple
open Lean.Grind Std

variable {R : Type} [CommRing R]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def h (X Y x y : R) := X*(1+y)-Y*x
def p (u x y w z : R) := u*(x*(1+z)-w*(1+y))
def g (X Y x5 x6 x7 y5 y6 y7 _u5 u6 u7 : R) :=
  h X Y x6 y6 - h X Y x7 y7 - p u6 x7 y7 x5 y5 - p u7 x5 y5 x6 y6

def C1 (X Y x5 x6 x7 y5 y6 y7 _u5 u6 u7 : R) : R :=
    ((((((X^2*y6^2 + -2*X^2*y6*y7) +
    (X^2*y7^2 + -2*X*x5*y6^2*u7)) +
    ((2*X*x5*y6*y7*u6 + 2*X*x5*y6*y7*u7) +
    (2*X*x5*y6*u6 + (-2*X*x5*y6*u7 + -2*X*x5*y7^2*u6)))) +
    (((-2*X*x5*y7*u6 + 2*X*x5*y7*u7) +
    (-2*X*x6*Y*y6 + (2*X*x6*Y*y7 + 2*X*x6*y5*y6*u7))) +
    ((-2*X*x6*y5*y7*u7 + 2*X*x6*y6*u7) +
    (-2*X*x6*y7*u7 + (2*X*x7*Y*y6 + -2*X*x7*Y*y7))))) +
    ((((-2*X*x7*y5*y6*u6 + 2*X*x7*y5*y7*u6) +
    (-2*X*x7*y6*u6 + 2*X*x7*y7*u6)) +
    ((x5^2*y6^2*u7^2 + -2*x5^2*y6*y7*u6*u7) +
    (-2*x5^2*y6*u6*u7 + (2*x5^2*y6*u7^2 + x5^2*y7^2*u6^2)))) +
    (((2*x5^2*y7*u6^2 + -2*x5^2*y7*u6*u7) +
    (x5^2*u6^2 + (-2*x5^2*u6*u7 + x5^2*u7^2))) +
    ((2*x5*x6*Y*y6*u7 + -2*x5*x6*Y*y7*u6) +
    (-2*x5*x6*Y*u6 + (2*x5*x6*Y*u7 + -2*x5*x6*y5*y6*u7^2)))))) +
    (((((2*x5*x6*y5*y7*u6*u7 + 2*x5*x6*y5*u6*u7) +
    (-2*x5*x6*y5*u7^2 + -2*x5*x6*y6*u7^2)) +
    ((2*x5*x6*y7*u6*u7 + 2*x5*x6*u6*u7) +
    (-2*x5*x6*u7^2 + (-2*x5*x7*Y*y6*u7 + 2*x5*x7*Y*y7*u6)))) +
    (((2*x5*x7*Y*u6 + -2*x5*x7*Y*u7) +
    (2*x5*x7*y5*y6*u6*u7 + (-2*x5*x7*y5*y7*u6^2 + -2*x5*x7*y5*u6^2))) +
    ((2*x5*x7*y5*u6*u7 + 2*x5*x7*y6*u6*u7) +
    (-2*x5*x7*y7*u6^2 + (-2*x5*x7*u6^2 + 2*x5*x7*u6*u7))))) +
    ((((x6^2*Y^2 + -2*x6^2*Y*y5*u7) +
    (-2*x6^2*Y*u7 + (x6^2*y5^2*u7^2 + 2*x6^2*y5*u7^2))) +
    ((x6^2*u7^2 + -2*x6*x7*Y^2) +
    (2*x6*x7*Y*y5*u6 + (2*x6*x7*Y*y5*u7 + 2*x6*x7*Y*u6)))) +
    (((2*x6*x7*Y*u7 + -2*x6*x7*y5^2*u6*u7) +
    (-4*x6*x7*y5*u6*u7 + (-2*x6*x7*u6*u7 + x7^2*Y^2))) +
    ((-2*x7^2*Y*y5*u6 + -2*x7^2*Y*u6) +
    (x7^2*y5^2*u6^2 + (2*x7^2*y5*u6^2 + x7^2*u6^2)))))))

theorem class1 (X Y x5 x6 x7 y5 y6 y7 u5 u6 u7 : R) :
    C1 X Y x5 x6 x7 y5 y6 y7 u5 u6 u7 =
      (g X Y x5 x6 x7 y5 y6 y7 u5 u6 u7)^2 := by
  unfold C1 g p h
  grind only

def C2 (X Y x5 x6 x7 y5 y6 y7 u5 u6 u7 : R) : R :=
    (((((2*X^2*y5 + (2*X^2*y5^2 + -2*X^2*y5*y7)) +
    ((2*X^2*y6 + 2*X^2*y6^2) +
    (-2*X^2*y6*y7 + -4*X^2*y7))) +
    ((-2*X*x5*Y + (-4*X*x5*Y*y5 + 2*X*x5*Y*y7)) +
    ((2*X*x5*y5*y6*u7 + 2*X*x5*y5*u7) +
    (-2*X*x5*y6^2*u7 + 2*X*x5*y6*y7*u6)))) +
    (((2*X*x5*y6*u6 + (-2*X*x5*y6*u7 + 2*X*x5*y7*u6)) +
    ((2*X*x5*u6 + -2*X*x6*Y) +
    (-4*X*x6*Y*y6 + 2*X*x6*Y*y7))) +
    (((-2*X*x6*y5^2*u7 + 2*X*x6*y5*y6*u7) +
    (2*X*x6*y5*y7*u5 + 2*X*x6*y5*u5)) +
    ((-2*X*x6*y5*u7 + 2*X*x6*y6*u7) +
    (2*X*x6*y7*u5 + 2*X*x6*u5))))) +
    ((((4*X*x7*Y + (2*X*x7*Y*y5 + 2*X*x7*Y*y6)) +
    ((-2*X*x7*y5*y6*u5 + -2*X*x7*y5*y6*u6) +
    (-2*X*x7*y5*u5 + -2*X*x7*y5*u6))) +
    (((-2*X*x7*y6*u5 + -2*X*x7*y6*u6) +
    (-2*X*x7*u5 + -2*X*x7*u6)) +
    ((2*x5^2*Y^2 + -2*x5^2*Y*y6*u7) +
    (-2*x5^2*Y*u7 + 2*x5*x6*Y*y5*u7)))) +
    (((2*x5*x6*Y*y6*u7 + (-2*x5*x6*Y*y7*u5 + -2*x5*x6*Y*y7*u6)) +
    ((-2*x5*x6*Y*u5 + -2*x5*x6*Y*u6) +
    (4*x5*x6*Y*u7 + -2*x5*x7*Y^2))) +
    (((2*x5*x7*Y*y6*u5 + 2*x5*x7*Y*u5) +
    (2*x6^2*Y^2 + -2*x6^2*Y*y5*u7)) +
    ((-2*x6^2*Y*u7 + -2*x6*x7*Y^2) +
    (2*x6*x7*Y*y5*u6 + 2*x6*x7*Y*u6))))))

theorem class2 (X Y x5 x6 x7 y5 y6 y7 u5 u6 u7 : R) :
    C2 X Y x5 x6 x7 y5 y6 y7 u5 u6 u7 =
      2*((g X Y x5 x6 x7 y5 y6 y7 u5 u6 u7)*(h X Y x6 y6) - (g X Y x6 x7 x5 y6 y7 y5 u6 u7 u5)*(h X Y x5 y5)) := by
  unfold C2 g p h
  grind only

def C3 (X Y x5 x6 x7 y5 y6 y7 _u5 _u6 _u7 : R) : R :=
    ((((-6*X^2 + -4*X^2*y5) +
    (-2*X^2*y5*y6 + -2*X^2*y5*y7)) +
    ((-4*X^2*y6 + -2*X^2*y6*y7) +
    (-4*X^2*y7 + (4*X*x5*Y + 2*X*x5*Y*y6)))) +
    (((2*X*x5*Y*y7 + 4*X*x6*Y) +
    (2*X*x6*Y*y5 + (2*X*x6*Y*y7 + 4*X*x7*Y))) +
    ((2*X*x7*Y*y5 + 2*X*x7*Y*y6) +
    (-2*x5*x6*Y^2 + (-2*x5*x7*Y^2 + -2*x6*x7*Y^2)))))

theorem class3 (X Y x5 x6 x7 y5 y6 y7 u5 u6 u7 : R) :
    C3 X Y x5 x6 x7 y5 y6 y7 u5 u6 u7 =
      -2*((h X Y x6 y6)*(h X Y x7 y7)+(h X Y x5 y5)*(h X Y x7 y7)+(h X Y x5 y5)*(h X Y x6 y6)) := by
  unfold C3 h
  grind only

def C4 (X Y x5 _x6 _x7 y5 _y6 _y7 _u5 _u6 _u7 : R) : R :=
    ((X^2 + (2*X^2*y5 + X^2*y5^2)) +
    (-2*X*x5*Y + (-2*X*x5*Y*y5 + x5^2*Y^2)))

theorem class4 (X Y x5 x6 x7 y5 y6 y7 u5 u6 u7 : R) :
    C4 X Y x5 x6 x7 y5 y6 y7 u5 u6 u7 =
      (h X Y x5 y5)^2 := by
  unfold C4 h
  grind only

def poly (X Y a b c x5 x6 x7 y5 y6 y7 u5 u6 u7 : R) : R :=
  a*C1 X Y x5 x6 x7 y5 y6 y7 u5 u6 u7 +
  b*C1 X Y x6 x7 x5 y6 y7 y5 u6 u7 u5 +
  c*C1 X Y x7 x5 x6 y7 y5 y6 u7 u5 u6 +
  a*b*C2 X Y x5 x6 x7 y5 y6 y7 u5 u6 u7 +
  b*c*C2 X Y x6 x7 x5 y6 y7 y5 u6 u7 u5 +
  c*a*C2 X Y x7 x5 x6 y7 y5 y6 u7 u5 u6 +
  a*b*c*C3 X Y x5 x6 x7 y5 y6 y7 u5 u6 u7 +
  (b+c)*a^2*C4 X Y x5 x6 x7 y5 y6 y7 u5 u6 u7 +
  (a+c)*b^2*C4 X Y x6 x7 x5 y6 y7 y5 u6 u7 u5 +
  (a+b)*c^2*C4 X Y x7 x5 x6 y7 y5 y6 u7 u5 u6

def form (a b c A B C U V W : R) :=
  a*(A+b*V-c*W)^2+b*(B+c*W-a*U)^2+c*(C+a*U-b*V)^2

theorem identity (X Y a b c x5 x6 x7 y5 y6 y7 u5 u6 u7 : R) :
    poly X Y a b c x5 x6 x7 y5 y6 y7 u5 u6 u7 =
      form a b c
        (g X Y x5 x6 x7 y5 y6 y7 u5 u6 u7)
        (g X Y x6 x7 x5 y6 y7 y5 u6 u7 u5)
        (g X Y x7 x5 x6 y7 y5 y6 u7 u5 u6)
        (h X Y x5 y5) (h X Y x6 y6) (h X Y x7 y7) := by
  unfold poly form
  rw [class1,class1,class1,class2,class2,class2,class3,class4,class4,class4]
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
private theorem sq (x : R) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have := OrderedRing.mul_nonneg h h
    grind
  · have h' : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg h' h'
    grind

theorem nonneg (X Y a b c x5 x6 x7 y5 y6 y7 u5 u6 u7 : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ poly X Y a b c x5 x6 x7 y5 y6 y7 u5 u6 u7 := by
  rw [identity]
  suffices ∀ A B C U V W : R, 0 ≤ form a b c A B C U V W from this _ _ _ _ _ _
  intro A B C U V W
  unfold form
  have := OrderedRing.mul_nonneg ha (sq (A+b*V-c*W))
  have := OrderedRing.mul_nonneg hb (sq (B+c*W-a*U))
  have := OrderedRing.mul_nonneg hc (sq (C+a*U-b*V))
  grind

end HarmonicTriple
