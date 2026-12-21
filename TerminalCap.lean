import Std

/-!
# Three-terminal probe reduction

The normalized state is (1,x,y,z,xy+xz+yz+t), with tangent (a,b,c,e)
in coordinates (x,y,z,t). The second graph has compatible counts
(n,h,i,j,d) and their marked derivatives (m,H,I,J,D). The graph sign
hypotheses for the individual direct probes and star arms are explicit.
-/
namespace TerminalCap
open Lean.Grind Std
variable {R : Type} [CommRing R]

def mass (x y z t n h i j d : R) :=
  n+x*h+y*i+z*j+(x*y+x*z+y*z+t)*d

def tangent (x y z h i j d a b c e : R) :=
  a*h+b*i+c*j+(a*(y+z)+b*(x+z)+c*(x+y)+e)*d

def gain (x y z t n h i j d m H I J D a b c e : R) :=
  mass x y z t m H I J D * tangent x y z h i j d a b c e -
  mass x y z t n h i j d * tangent x y z H I J D a b c e

theorem defect (x y z t n h i j d m H I J D : R) :
    gain x y z t n h i j d m H I J D 0 0 0 1 =
    m*d-n*D+x*(H*d-h*D)+y*(I*d-i*D)+z*(J*d-j*D) := by
  unfold gain tangent mass
  grind only

theorem linear (x y z t n h i j d m H I J D a b c e p q r s k : R) :
    gain x y z t n h i j d m H I J D (a+k*p) (b+k*q) (c+k*r) (e+k*s) =
    gain x y z t n h i j d m H I J D a b c e +
      k*gain x y z t n h i j d m H I J D p q r s := by
  unfold gain tangent
  grind only

theorem star_direction (u v w l r s t : R)
    (hu : u=l*r) (hv : v=l*s) (hw : w=l*t) :
    -(v*w)=l^2*(-(s*t)) ∧ w*l-u*w=l^2*(t*(1-r)) ∧
    v*l-u*v=l^2*(s*(1-r)) ∧ v*w*l-2*u*v*w=l^3*(s*t*(1-2*r)) := by
  rw [hu,hv,hw]
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- A direction admitted by the probe tests. The predicate arms records
the allowed scaled star derivatives, in any ordering of the terminals. -/
inductive Admits (arms : R → R → R → R → Prop) : R → R → R → R → Prop where
  | zero : Admits arms 0 0 0 0
  | first : Admits arms 1 0 0 0
  | second : Admits arms 0 1 0 0
  | third : Admits arms 0 0 1 0
  | fourth : Admits arms 0 0 0 1
  | arm {a b c e} : arms a b c e → Admits arms a b c e
  | combine {a b c e p q r s k} : 0 ≤ k →
      Admits arms a b c e → Admits arms p q r s →
      Admits arms (a+k*p) (b+k*q) (c+k*r) (e+k*s)

theorem sign (x y z t n h i j d m H I J D : R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hn : 0 ≤ m*d-n*D) (hh : 0 ≤ H*d-h*D)
    (hi : 0 ≤ I*d-i*D) (hj : 0 ≤ J*d-j*D)
    (h₁ : 0 ≤ gain x y z t n h i j d m H I J D 1 0 0 0)
    (h₂ : 0 ≤ gain x y z t n h i j d m H I J D 0 1 0 0)
    (h₃ : 0 ≤ gain x y z t n h i j d m H I J D 0 0 1 0)
    (arms : R → R → R → R → Prop)
    (ha : ∀ a b c e, arms a b c e → 0 ≤ gain x y z t n h i j d m H I J D a b c e)
    (a b c e : R) (hv : Admits arms a b c e) :
    0 ≤ gain x y z t n h i j d m H I J D a b c e := by
  induction hv with
  | zero =>
    unfold gain tangent
    grind
  | first => exact h₁
  | second => exact h₂
  | third => exact h₃
  | fourth =>
    rw [defect]
    have h4 := OrderedRing.mul_nonneg hx hh
    have h5 := OrderedRing.mul_nonneg hy hi
    have h6 := OrderedRing.mul_nonneg hz hj
    grind
  | arm h => exact ha _ _ _ _ h
  | combine hk _ _ ihu ihv =>
    rw [linear]
    have h7 := OrderedRing.mul_nonneg hk ihv
    grind

end TerminalCap
