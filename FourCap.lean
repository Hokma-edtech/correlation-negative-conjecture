import Std

/-!
A seven-vertex terminal network with a four-vertex interior. Coefficients
run from the constant term upward, with both tables scaled by 16.
The integer calculations below are reduced in the Lean kernel.
-/
namespace FourCap
open Lean.Grind Std
abbrev Poly := List Int

def add : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | x::a, y::b => (x+y) :: add a b

def neg (a : Poly) := a.map (fun x => -x)
def sub (a b : Poly) := add a (neg b)
def mul : Poly → Poly → Poly
  | [], _ => []
  | x::a, b => add (b.map (fun y => x*y)) (0 :: mul a b)

def n : Poly := [16,1617,41987,293124,736164]
def x : Poly := [0,0,1088,88392,751636,2378376]
def y : Poly := [0,0,18240,695784,5274804,14157000]
def z : Poly := [0,0,256,25364,304524,1019304]
def r : Poly := [0,0,0,3264,1954016,19805176,68633136]

def m : Poly := [16,1617,40835,198198]
def X : Poly := [0,0,1280,100436,640332]
def Y : Poly := [0,0,18384,708356,3811500]
def Z : Poly := [0,0,256,25236,274428]
def R : Poly := [0,0,0,3840,2221520,18478152]

def a := sub (mul n X) (mul x m)
def b := sub (mul n Y) (mul y m)
def c := sub (mul n Z) (mul z m)
def d := sub (mul n R) (mul r m)
def e := sub (mul x Y) (mul y X)
def f := sub (mul x Z) (mul z X)
def g := sub (mul x R) (mul r X)

def Q := add (mul a b) (mul (add a b) c)
def N := add (mul a (add d c)) (add (mul e (add a c)) (mul f (add a b)))
def E := add (mul a g) (mul e f)
def T := add (mul a N) (mul (add a b) E)
def L := add (mul x (add b c)) (mul y c)

def positive (p : Poly) (count : Nat) : Bool :=
  p.all (· ≥ 0) && ((p.filter (· > 0)).length == count)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem signs : positive a 6 ∧ positive b 6 ∧ positive (neg c) 5 ∧
    positive (neg e) 5 ∧ positive (neg f) 5 ∧ positive (add a c) 6 ∧
    positive (add b c) 6 := by decide +kernel

theorem quadratic : positive Q 11 ∧ positive N 11 := by decide +kernel

theorem comparison : positive T 17 := by decide +kernel

theorem obstruction : L.sum = -2983731656802336 := by decide +kernel

variable {K : Type} [CommRing K]
attribute [local instance] Ring.intCast Semiring.natCast

def val (t : K) : Poly → K
  | [] => 0
  | u::p => (u:K) + t * val t p

theorem add_val (t : K) (p q : Poly) :
    val t (add p q) = val t p + val t q := by
  induction p generalizing q with
  | nil => simp only [val,add] <;> grind
  | cons u p ih =>
    cases q with
    | nil => simp only [add,val] <;> grind
    | cons v q =>
      simp only [add,val,ih]
      grind

theorem neg_val (t : K) (p : Poly) :
    val t (neg p) = -val t p := by
  induction p with
  | nil => simp only [neg,List.map_nil,val] <;> grind
  | cons u p ih =>
    change val t ((-u)::neg p) = -val t (u::p)
    simp only [val,ih]
    grind

theorem scale_val (t : K) (u : Int) (p : Poly) :
    val t (p.map (fun v => u*v)) = (u:K)*val t p := by
  induction p with
  | nil => simp only [List.map_nil,val] <;> grind
  | cons v p ih =>
    simp only [List.map_cons,val,ih]
    grind

theorem mul_val (t : K) (p q : Poly) :
    val t (mul p q) = val t p * val t q := by
  induction p with
  | nil => simp only [mul,val] <;> grind
  | cons u p ih =>
    simp only [mul,add_val,scale_val,val,ih]
    grind

variable [LE K] [LT K] [IsLinearOrder K] [OrderedRing K] [LawfulOrderLT K]

theorem val_nn (t : K) (ht : 0 ≤ t) (p : Poly) (h : p.all (· ≥ 0)) :
    0 ≤ val t p := by
  induction p with
  | nil => simp only [val] <;> grind
  | cons u p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := OrderedRing.mul_nonneg ht (ih h.2)
    have hu : 0 ≤ (u:K) := by
      have e : ((u.toNat : Nat) : Int) = u := by omega
      conv => rhs; rw [← e, Ring.intCast_natCast]
      exact OrderedRing.natCast_nonneg
    simp only [val]
    grind

theorem margin (t : K) (ht : 0 ≤ t) :
    0 ≤ val t a * val t N + (val t a + val t b) * val t E := by
  have h := comparison
  unfold positive at h
  have h0 := val_nn t ht T (Bool.and_eq_true _ _ |>.mp h).1
  simpa only [T,add_val,mul_val] using h0

end FourCap
