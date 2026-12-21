import EightCycles

/-!
# Combining the cycle inequalities

A row records a spoke weight and the corresponding signed cycle sum.
The weighted square identity below also covers zero total weight.
The coefficient identity for the graph and the allocation of the
two-edge sets are checked separately.
-/
namespace EightAssembly
open Lean.Grind Std
set_option maxHeartbeats 1400000
variable {R : Type} [CommRing R]

abbrev Row (R : Type) := R × R
def weight (xs : List (Row R)) := (xs.map Prod.fst).sum
def moment (xs : List (Row R)) := (xs.map (fun a => a.1*a.2)).sum
def energy (xs : List (Row R)) := (xs.map (fun a => a.1*a.2^2)).sum
def residual (xs : List (Row R)) (k y : R) :=
  (xs.map (fun a => a.1*(k*a.2-y)^2)).sum

theorem expand (xs : List (Row R)) (k y : R) :
    residual xs k y = k^2*energy xs - 2*k*y*moment xs + y^2*weight xs := by
  induction xs with
  | nil => simp [residual, energy, moment, weight]; grind only
  | cons a xs ih =>
    unfold residual energy moment weight at *
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    grind only

theorem identity (xs : List (Row R)) (k w p q : R)
    (hp : moment xs = 2*p) :
    k^2*(4*q+energy xs) =
      residual xs k (2*w*p) + 4*k*(k*q+w*p^2) + 4*w*(k-w*weight xs)*p^2 := by
  rw [expand, hp]
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem residual_nonneg (xs : List (Row R)) (k y : R)
    (hw : ∀ a ∈ xs, 0 ≤ a.1) : 0 ≤ residual xs k y := by
  induction xs with
  | nil => simp [residual]
  | cons a xs ih =>
    have ha := OrderedRing.mul_nonneg (hw a (by simp))
      (show 0 ≤ (k*a.2-y)^2 from OrderedRing.sq_nonneg)
    have hb := ih (fun b h => hw b (by simp [h]))
    unfold residual at *
    simp only [List.map_cons, List.sum_cons]
    grind

theorem charge (xs : List (Row R)) (k w p q : R)
    (hw : ∀ a ∈ xs, 0 ≤ a.1) (hk : 0 < k) (h : 0 ≤ w)
    (hm : w * weight xs ≤ k) (hp : moment xs = 2*p)
    (hq : 0 ≤ k*q+w*p^2) : 0 ≤ 4*q+energy xs := by
  have h₁ := residual_nonneg xs k (2*w*p) hw
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ k by grind) hq
  have h₃ := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg h (show 0 ≤ k-w*weight xs by grind))
    (show 0 ≤ p^2 from OrderedRing.sq_nonneg)
  have e := identity xs k w p q hp
  by_cases hn : 0 ≤ 4*q+energy xs
  · exact hn
  · have := OrderedRing.mul_pos (OrderedRing.mul_pos hk hk)
      (show 0 < -(4*q+energy xs) by grind)
    grind

/-- One choice of the internal edge h. The orientation of each
    accompanying amplitude is chosen before forming the list. -/
structure Group (R : Type) where
  h : R
  w : R
  m : R
  n : R
  F : R
  X : R
  Y : R
  U : R
  V : R
  xs : List (Row R)

namespace Group
variable (b : Group R)

def r := 1+b.w+b.m
def s := 1+b.w+b.n
def g := b.r*b.s
def d := b.g-b.w*(b.w+1)
def L := b.s*b.X+b.r*b.Y
def P := b.L+b.w*b.U+2*b.V
def T := b.d*b.F+b.P-b.V
def defect := b.w*(b.U^2-4*b.X*b.Y+4*b.V*b.F)
def valid := 0 ≤ b.h ∧ 0 ≤ b.w ∧ 0 ≤ b.m ∧ 0 ≤ b.n ∧
  (∀ a ∈ b.xs, 0 ≤ a.1) ∧ weight b.xs = b.m+b.n ∧ moment b.xs = 2*b.P
def contribution :=
  b.h * (4*(2*b.T^2+b.defect)+energy b.xs)

theorem nonneg (h : b.valid) : 0 ≤ b.contribution := by
  obtain ⟨hh,hw,hm,hn,hx,hM,hP⟩ := h
  have hz := EightCycles.parameters b.w b.m b.n b.r b.s b.d b.g
    hw hm hn rfl rfl rfl rfl
  have hq := EightCycles.cleared_nonnegative b.w b.d b.g b.r b.s
    b.X b.Y b.U b.V b.F b.L (b.s*b.X-b.r*b.Y) b.P b.T
    hw hz.1 hz.2.1 hz.2.2 rfl rfl rfl rfl
  have hmass : b.w * weight b.xs ≤ b.d-b.w := by
    rw [hM]
    unfold d g r s
    rw [EightCycles.denominator]
    have := OrderedRing.mul_nonneg hm hn
    grind
  apply OrderedRing.mul_nonneg hh
  exact charge b.xs (b.d-b.w) b.w b.P (2*b.T^2+b.defect)
    hx (by grind) hw hmass hP hq

end Group

theorem sum_nonnegative (bs : List (Group R)) (hb : ∀ b ∈ bs, b.valid) :
    0 ≤ (bs.map Group.contribution).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h₁ := b.nonneg (hb b (by simp))
    have h₂ := ih (fun c hc => hb c (by simp [hc]))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- The coefficient identity supplies the remainder. The reserved
    squares use one eighth of each listed two-edge occurrence. -/
theorem graph_bound (bs : List (Group R)) (delta rem full unused : R)
    (hb : ∀ b ∈ bs, b.valid)
    (hH : 2*rem = (bs.map (fun b => b.h*b.defect)).sum)
    (hSetup : 8*(delta-rem-full) = unused +
      (bs.map (fun b => b.h*(8*b.T^2+energy b.xs))).sum)
    (hu : 0 ≤ unused) : full ≤ delta := by
  have e : (bs.map Group.contribution).sum =
      4*(bs.map (fun b => b.h*b.defect)).sum +
      (bs.map (fun b => b.h*(8*b.T^2+energy b.xs))).sum := by
    clear hb hH hSetup
    induction bs with
    | nil => simp; grind
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      unfold Group.contribution
      grind only
  have := sum_nonnegative bs hb
  grind

end EightAssembly
