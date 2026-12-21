import Std

/-!
# Scalar comparisons for shifted three-terminal directions

Complete the quadratic form in the second variable. Its mixed
coefficient can have either sign.
-/
namespace ShiftedCriterion
open Lean.Grind Std
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1600000

def form (A B r X Y : R) := A*X^2+B*Y^2-2*r*X*Y

theorem completion (A B r q X Y s w C : R) (hq : q=A*B-r^2) :
    B*q*(form A B r X Y + 2*s*w*X+s^2*C) =
      q*(B*Y-r*X)^2+(q*X+B*s*w)^2+B*s^2*(q*C-B*w^2) := by
  unfold form
  grind only

def delta (s t h j k A B r X Y Cj Ck I Lj Lk J M N w K : R) :=
  form A B r X Y + s^2*Cj+t^2*Ck+2*s*t*I +
    h*(s^2*Lj+t^2*Lk+2*s*t*J) +
    j*(t^2*M+2*s*t*w) + k*(s^2*N+2*s*t*K)

theorem transfer (s t h j k A B r X Y Cj Ck I Lj Lk J M N w K : R)
    (hst : t+s=1) (hx : X=t*j+h) :
    delta s t h j k A B r X Y Cj Ck I Lj Lk J M N w K =
    form A B r X Y + 2*s*w*X+s^2*Cj +
      (t^2*Ck+2*s*t*I+h*(s^2*(Lj-2*w)+t^2*Lk+2*s*t*(J-w))+
       j*t^2*M+k*(s^2*N+2*s*t*K)) := by
  unfold delta
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R]

private theorem cancel {a b : R} (ha : 0 < a) (hab : 0 ≤ a*b) : 0 ≤ b := by
  by_cases h : 0 ≤ b
  · exact h
  · have := OrderedRing.mul_pos ha (show 0 < -b by grind)
    grind

private theorem sq (a : R) : 0 ≤ a^2 := by
  by_cases h : 0 ≤ a
  · have := OrderedRing.mul_nonneg h h
    grind
  · have h' : 0 ≤ -a := by grind
    have := OrderedRing.mul_nonneg h' h'
    grind

private theorem add_nn {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by grind

local macro "nn" : tactic =>
  `(tactic| (repeat' first
               | assumption
               | apply add_nn
               | apply OrderedRing.mul_nonneg
               | apply sq
               | exact OrderedRing.ofNat_nonneg _))

theorem quadratic (A B r q X Y s w C : R)
    (hB : 0 < B) (he : q=A*B-r^2) (hq : 0 < q) (hw : B*w^2 ≤ q*C) :
    0 ≤ form A B r X Y + 2*s*w*X+s^2*C := by
  apply cancel (OrderedRing.mul_pos hB hq)
  rw [completion A B r q X Y s w C he]
  have : 0 ≤ q := by grind
  have : 0 ≤ B := by grind
  have : 0 ≤ q*C-B*w^2 := by grind
  nn

/-- The bound holds for arbitrary Y, including Y = s*k+h. -/
theorem shifted (s t h j k A B r q X Y Cj Ck I Lj Lk J M N w K : R)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : t+s=1)
    (hh : 0 ≤ h) (hj : 0 ≤ j) (hk : 0 ≤ k) (hx : X=t*j+h)
    (hB : 0 < B) (he : q=A*B-r^2) (hq : 0 < q) (hw : B*w^2 ≤ q*Cj)
    (hCk : 0 ≤ Ck) (hI : 0 ≤ I) (hLj : 0 ≤ Lj-2*w) (hLk : 0 ≤ Lk)
    (hJ : 0 ≤ J-w) (hM : 0 ≤ M) (hN : 0 ≤ N) (hK : 0 ≤ K) :
    0 ≤ delta s t h j k A B r X Y Cj Ck I Lj Lk J M N w K := by
  rw [transfer s t h j k A B r X Y Cj Ck I Lj Lk J M N w K hst hx]
  apply add_nn (quadratic A B r q X Y s w Cj hB he hq hw)
  nn

theorem direct (h j u a b B : R)
    (hh : 0 ≤ h) (hj : 0 ≤ j) (hs : 0 < h+j) (hu : u*(h+j)=h*j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : B ≤ a+b) :
    B*u ≤ a*h+b*j := by
  have eq : (h+j)*(a*h+b*j-B*u) =
      a*h^2+b*j^2+(a+b-B)*h*j := by grind only
  have hl : 0 ≤ a+b-B := by grind
  have h0 : 0 ≤ (h+j)*(a*h+b*j-B*u) := by rw [eq]; nn
  have := cancel hs h0
  grind

end ShiftedCriterion
