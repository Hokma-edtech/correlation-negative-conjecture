import Std

/-!
# Rank-one crossing at three terminals

The five rows are indexed by x|y|z, xy|z, xz|y, yz|x, xyz, numbered
0 through 4. The three coordinates of a wedge are its 01, 02, 12
minors, in that order. We write ij for the wedge of rows i and j.

At c = 1 the four representatives are 01, 04 + 12, 24 + 34 − 14
and 04 − 14. The sign requirements for a wedge combination (a,b,d)
concern the three entries (a,b,b+h²d). Each exact identity below
exhibits a formula with only nonnegative coefficients.
-/
namespace Crossing
open Lean.Grind Std

structure Triple (R : Type) where
  a : R
  b : R
  d : R

variable {R : Type} [CommRing R]

def row (x y z h : R) : Triple R :=
  let s := x+y+z
  let u := x*y+x*z+y*z
  let v := x*y*z
  ⟨(1+x*h)*(1+y*h)*(1+z*h),
   s^2-2*u+(s*u-3*v)*h+s*v*h^2,
   s^3-3*s*u+3*v+h*(s^2*u-5*s*v)+h^2*v*s^2⟩

def wedge (p q : Triple R) : Triple R :=
  ⟨p.a*q.b-p.b*q.a, p.a*q.d-p.d*q.a, p.b*q.d-p.d*q.b⟩

def plus (p q : Triple R) : Triple R := ⟨p.a+q.a, p.b+q.b, p.d+q.d⟩
def minus (p q : Triple R) : Triple R := ⟨p.a-q.a, p.b-q.b, p.d-q.d⟩

def test (h : R) (p : Triple R) : Triple R := ⟨p.a, p.b, p.b+h^2*p.d⟩

def ray0 (x y z h : R) : Triple R :=
  wedge (row x y z h) (row (x+y) z 0 h)

def ray3 (x y z h : R) : Triple R :=
  plus (wedge (row x y z h) (row (x+y+z) 0 0 h))
       (wedge (row (x+y) z 0 h) (row (x+z) y 0 h))

def ray9 (x y z h : R) : Triple R :=
  let r := row (x+y+z) 0 0 h
  minus (plus (wedge (row (x+z) y 0 h) r) (wedge (row (y+z) x 0 h) r))
        (wedge (row (x+y) z 0 h) r)

def ray12 (x y z h : R) : Triple R :=
  let r := row (x+y+z) 0 0 h
  minus (wedge (row x y z h) r) (wedge (row (x+y) z 0 h) r)

set_option maxHeartbeats 1000000 in
theorem formula0 (x y z h : R) :
    let s := x+y
    let l := s+z
    test h (ray0 x y z h) =
    ⟨x*y*(1+h*z)^2*(2+h*s),
     x*y*(1+h*z)*(3*s+h*(2*s^2+3*s*z+4*z^2)+2*h^2*s*z*l),
     x*y*(3*s+2*h*l*(s+2*z)+h^2*l^2*(s+2*z)+3*h^2*s*z^2+
       2*h^3*z*l*(s*l+z^2)+h^4*s*z^2*l^2)⟩ := by
  dsimp only [test, ray0, wedge, row]
  congr 1 <;> grind only

set_option maxHeartbeats 1000000 in
theorem formula3 (x y z h : R) :
    let l := x+y+z
    let p := 2*x+y
    let q := 2*x*(x+z)+y*(y+z)
    let b := z*(3*(q+2*x*y)+2*h*l*(p*l+x*y)+4*h^2*x*y*l^2)
    test h (ray3 x y z h) =
    ⟨z*(2*p+h*(q+6*x*y)+2*h^2*x*y*l),
     b, b+h^2*z*l^2*(q+2*h*x*y*l)⟩ := by
  dsimp only [test, ray3, plus, wedge, row]
  congr 1 <;> grind only

set_option maxHeartbeats 1000000 in
theorem formula9 (x y z h : R) :
    let l := x+y+z
    test h (ray9 x y z h) =
    ⟨2*x*y*(h*l+2), 2*x*y*l*(2*h*l+3), 2*x*y*l*(3+2*h*l+h^2*l^2)⟩ := by
  dsimp only [test, ray9, minus, plus, wedge, row]
  congr 1 <;> grind only

set_option maxHeartbeats 1000000 in
theorem formula12 (x y z h : R) :
    let s := x+y
    let l := s+z
    test h (ray12 x y z h) =
    ⟨x*y*(2+h*(s+4*z)+2*h^2*z*l),
     x*y*(3*s+2*h*l*(s+2*z)+4*h^2*z*l^2),
     x*y*(3*s+2*h*l*(s+2*z)+h^2*l^2*(s+2*z)+2*h^3*z*l^3)⟩ := by
  dsimp only [test, ray12, minus, wedge, row]
  congr 1 <;> grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

private theorem add_nonneg {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ u+v := by grind

private theorem pow_nonneg {u : R} {n : Nat} (hu : 0 ≤ u) : 0 ≤ u^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_nonneg ih hu

local macro "positive_entries" : tactic =>
  `(tactic| (refine ⟨?_, ?_, ?_⟩
             all_goals repeat' first
               | assumption
               | apply add_nonneg
               | apply OrderedRing.mul_nonneg
               | apply pow_nonneg
               | exact OrderedRing.ofNat_nonneg _))

def Nonnegative (h : R) (v : Triple R) : Prop :=
  0 ≤ (test h v).a ∧ 0 ≤ (test h v).b ∧ 0 ≤ (test h v).d

theorem nonnegative0 (x y z h : R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hh : 0 ≤ h) : Nonnegative h (ray0 x y z h) := by
  unfold Nonnegative
  rw [formula0]
  positive_entries

theorem nonnegative3 (x y z h : R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hh : 0 ≤ h) : Nonnegative h (ray3 x y z h) := by
  unfold Nonnegative
  rw [formula3]
  positive_entries

theorem nonnegative9 (x y z h : R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hh : 0 ≤ h) : Nonnegative h (ray9 x y z h) := by
  unfold Nonnegative
  rw [formula9]
  positive_entries

theorem nonnegative12 (x y z h : R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hh : 0 ≤ h) : Nonnegative h (ray12 x y z h) := by
  unfold Nonnegative
  rw [formula12]
  positive_entries

end Crossing
