import TripleCompression
import TripleTable
import ShiftWeights

/-!
The two lists of weighted component data describe exterior forests with
the opposite mark deleted and forced, respectively. The five smaller
inequalities are explicit hypotheses. No bound on the lengths of the
lists or the number of components is imposed.
-/
namespace TripleApplication
open Lean.Grind Std TripleCount TripleTable ShiftProbe TripleCompression
set_option maxHeartbeats 3500000

variable {K : Type} [CommRing K]

def test (t v : Row K) (a b : Row K → K) := bracket (a t) (a v) (b t) (b v)

def splitEq (t : Row K) (r s G e C : K) :=
  (1+r)^2*t.N + r*(1+r)*t.X + s*(1+s)*t.Y + G*t.U +
    2*s^2*(e-1)*t.D + s^2*t.E = C*t.M

theorem input (t v : Row K) (r s G e C : K)
    (ht : splitEq t r s G e C) (hv : splitEq v r s G e C) :
    (1+r)^2*test t v Row.N Row.M =
    r*(1+r)*test t v Row.M Row.X + s*(1+s)*test t v Row.M Row.Y +
    G*test t v Row.M Row.U + 2*s^2*(e-1)*test t v Row.M Row.D +
    s^2*test t v Row.M Row.E := by
  unfold splitEq at ht hv
  have := congrArg (fun a => a*v.M) ht
  have := congrArg (fun a => a*t.M) hv
  clear ht hv
  unfold test bracket
  grind only

theorem changed (t v : Row K) (s k h : K)
    (ht : (1+s)^2*t.Y-2*s*(1+s)*t.D+s*(1+s)*t.E=t.Q+(k-h)*t.D)
    (hv : (1+s)^2*v.Y-2*s*(1+s)*v.D+s*(1+s)*v.E=v.Q+(k-h)*v.D) :
    (1+s)^2*test t v Row.M Row.Y-2*s*(1+s)*test t v Row.M Row.D+
    s*(1+s)*test t v Row.M Row.E =
    test t v Row.M Row.Q - h*test t v Row.M Row.D + k*test t v Row.M Row.D := by
  have := congrArg (fun a => a*v.M) ht
  have := congrArg (fun a => a*t.M) hv
  clear ht hv
  unfold test bracket
  grind only

variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
abbrev Data (K : Type) := List (K × List (Contact K))

theorem positive_rows (r s y : K) (L : Data K)
    (hr : 0 ≤ r) (hy : ∀ a ∈ L, total Contact.y a.2 = y)
    (hp : ∀ a ∈ L, 0 ≤ a.1 ∧ ∀ i ∈ a.2, 0 ≤ i.x ∧ 0 ≤ i.y) :
    ∀ a ∈ rows r s L, 0 ≤ a.1 ∧ ShiftIdentity.total a.2 = y ∧
      ∀ i ∈ a.2, 0 ≤ i.y ∧ s*i.y ≤ i.m := by
  intro a ha
  have h := fixed_total r s y L hy a ha
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
  refine ⟨(hp _ hw).1,h,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hx,hj'⟩ := (hp _ hw).2 _ hj
  have := OrderedRing.mul_nonneg hr hx
  simp only [TripleBridge.merge, m, b]
  exact ⟨hj',by grind⟩

def Smaller (t v : Row K) : Prop :=
  0 ≤ test t v Row.M Row.U ∧ 0 ≤ test t v Row.U Row.D ∧
  0 ≤ test t v Row.A Row.U ∧ 0 ≤ test t v Row.B Row.Q ∧
  0 ≤ test t v Row.M Row.X

/-- The sign on the input lists follows from five tests in which the
marked triple has been replaced by at most two centres. -/
theorem sign [DecidableLE K] (r s p q h x y e : K) (L R : Data K)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hy : 0 ≤ y) (he : 0 ≤ e) (hz : 0 < p+q)
    (hh : r*p-q=s*(p+q+y+e)) (hh' : h=if shift s y (p+q) ≤ 0 then 0 else shift s y (p+q))
    (hxL : ∀ a ∈ L, total (m r s) a.2 = x) (hyL : ∀ a ∈ L, total Contact.y a.2 = y)
    (hxR : ∀ a ∈ R, total (m r s) a.2 = x) (hyR : ∀ a ∈ R, total Contact.y a.2 = y)
    (hL : ∀ a ∈ L, 0 ≤ a.1 ∧ ∀ i ∈ a.2, 0 ≤ i.x ∧ 0 ≤ i.y)
    (hw : ∃ a ∈ L, 0 < a.1)
    (tests : Smaller (tab r s p q h L) (tab r s p q h R)) :
    0 ≤ test (tab r s p q h L) (tab r s p q h R) Row.N Row.M := by
  obtain ⟨hl,hj,hi,hq',hX⟩ := tests
  let t := tab r s p q h L
  let v := tab r s p q h R
  let k := shift s y (p+q)
  have hcase : h=k ∨ (h=0 ∧ k ≤ 0) := by unfold k; grind
  have h0 : 0 ≤ h := by grind
  have hpos : ∃ a ∈ rows r s L, 0 < a.1 := by
    obtain ⟨a,ha,hw'⟩ := hw
    exact ⟨_,List.mem_map_of_mem ha,hw'⟩
  obtain ⟨hM,hU,hD,hMD,hB,hQ,hQB⟩ := ShiftWeights.bounds s (p+q) h y
    (rows r s L) hs (by grind) h0 (positive_rows r s y L hr hyL hL) hpos
  obtain ⟨i₁,i₂,i₃,i₄⟩ := identities r s p q h x y e L hxL hyL hh
  obtain ⟨j₁,j₂,j₃,j₄⟩ := identities r s p q h x y e R hxR hyR hh
  exact compression r s p q e y (p+q) h t.M v.M t.U v.U t.D v.D t.A v.A
    t.B v.B t.Q v.Q (test t v Row.M Row.X) (test t v Row.M Row.Y)
    (test t v Row.M Row.Q-h*test t v Row.M Row.D)
    (test t v Row.M Row.E) (test t v Row.N Row.M)
    hs hr hp hq he hy hz rfl hh hcase i₂ j₂ i₃ j₃ hM hU hD hMD hB hQ hQB hl hj hi hq' hX
    (by unfold test; grind only) (changed t v s k h i₄ j₄)
    (input t v r s (gap r s p q e) e (multiplier r s p q x y e) i₁ j₁)

end TripleApplication
