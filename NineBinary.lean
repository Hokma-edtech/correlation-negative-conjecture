import Std

/-! Exact positivity tests for homogeneous binary forms in ascending
order of the exponent of the first variable. -/
namespace NineBinary

/-- Add a to (1+t) times a polynomial by a single pass. -/
def push (a : Int) : List Int → List Int
  | [] => [a]
  | b :: l => (a+b) :: push b l

/-- Ascending coefficients after translating t by one. -/
def shift : List Int → List Int
  | [] => []
  | a :: l => push a (shift l)

def nonneg : List Int → Bool
  | [] => true
  | a :: l => decide (0 ≤ a) && nonneg l

def check (c : List Int) : Bool :=
  nonneg (shift c) && nonneg (shift c.reverse)

theorem length_push (a : Int) (l : List Int) :
    (push a l).length = l.length+1 := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [push, List.length_cons, ih]

theorem length_shift (c : List Int) : (shift c).length = c.length := by
  induction c with
  | nil => rfl
  | cons a l ih => simp only [shift, length_push, List.length_cons, ih]

open Lean.Grind Std
attribute [local instance] Ring.intCast
variable {R : Type} [CommRing R]

/-- Homogeneous Horner evaluation of a list of integer coefficients.
For a nonempty list of length n+1 the i-th term is cᵢ xⁱ yⁿ⁻ⁱ. -/
def form (c : List Int) (x y : R) : R :=
  match c with
  | [] => 0
  | a :: l => (a : R)*y^l.length + x*form l x y

theorem form_push (a : Int) (l : List Int) (x y : R) :
    form (push a l) x y = (a : R)*y^l.length+(x+y)*form l x y := by
  induction l generalizing a with
  | nil => simp only [push, form]; grind only
  | cons b l ih =>
    simp only [push, form, length_push, List.length_cons, Ring.intCast_add, ih]
    rw [Semiring.pow_succ]
    grind only

/-- Each shift simultaneously translates all rays by x = t + y. -/
theorem translate (c : List Int) (t y : R) :
    form (shift c) t y = form c (t+y) y := by
  induction c with
  | nil => rfl
  | cons a l ih =>
    rw [shift, form_push, length_shift, ih]
    rfl

theorem form_append (l : List Int) (a : Int) (x y : R) :
    form (l ++ [a]) x y = y*form l x y + (a : R)*x^l.length := by
  induction l with
  | nil =>
    simp only [List.nil_append, form, List.length_nil, Semiring.pow_zero]
    grind only
  | cons b l ih =>
    simp only [List.cons_append, form, List.length_append, List.length_cons,
      List.length_nil, ih]
    rw [Semiring.pow_succ, Semiring.pow_succ]
    grind only

theorem swap (c : List Int) (x y : R) :
    form c.reverse y x = form c x y := by
  induction c with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, form_append, List.length_reverse, ih]
    conv => rhs; rw [form]
    grind only

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem eval_nonneg (c : List Int) (x y : R)
    (hc : nonneg c = true) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ form c x y := by
  have pow (n : Nat) : 0 ≤ y^n := by
    induction n with
    | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
    | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hy
  induction c with
  | nil => rw [form]; grind
  | cons a l ih =>
    simp only [nonneg, Bool.and_eq_true, decide_eq_true_eq] at hc
    have ha := OrderedRing.nonneg_intCast_of_nonneg (R := R) a hc.1
    have := OrderedRing.mul_nonneg ha (pow l.length)
    have := OrderedRing.mul_nonneg hx (ih hc.2)
    rw [form]
    grind

theorem ray (c : List Int) (x y : R)
    (hc : nonneg (shift c) = true) (hy : 0 ≤ y) (hxy : y ≤ x) :
    0 ≤ form c x y := by
  have h := eval_nonneg (shift c) (x-y) y hc (by grind) hy
  rw [translate, show x-y+y=x by grind] at h
  exact h

/-- Both binomial transforms are nonnegative, so the binary form is
nonnegative on the entire closed first quadrant. -/
theorem positive (c : List Int) (x y : R)
    (hc : check c = true) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ form c x y := by
  rw [check, Bool.and_eq_true] at hc
  by_cases h : y ≤ x
  · exact ray c x y hc.1 hy h
  · rw [← swap]
    exact ray c.reverse y x hc.2 hx (by grind)

end NineBinary
