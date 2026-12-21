import TerminalEnergy

/-!
# A complete interior with multiplicative edge weights

The input to the induction is the one-step graph inequality from the
one-sided compression lemma. Only reachable contracted tables are needed.
The conclusion sums over all orders, counting each last vertex (n-3)! times.
-/

namespace Clique
open Lean.Grind Std TerminalEnergy

variable {I R : Type} [DecidableEq I] [Field R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def four (p q r s : R) :=
  (p*s-q*r)^2 + p*s*(1+p+s) + q*r*(1+q+r)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem last_gap (p q r s : R) :
    (1+p+r)*(1+q+s)*(1+p+q)*(1+r+s) -
      ((1+p)*(1+q)*(1+r)*(1+s)-p*q*r*s)*(1+p+q+r+s) =
      four p q r s := by
  unfold four
  grind only

theorem last_pos (p q r s : R) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ four p q r s := by
  have h1 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hp hs)
    (show 0 ≤ 1+p+s by grind)
  have h2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hq hr)
    (show 0 ≤ 1+q+r by grind)
  have h3 : 0 ≤ (p*s-q*r)^2 := OrderedRing.sq_nonneg
  unfold four
  grind

/-- Clearing the denominator u+v in the compression coefficient.
Here c = uvw/(u+v), h is the product of all the other squared weights. -/
theorem normalize (u v w c h : R) (hc : (u+v)*c = u*v*w) :
    c*((u+v)*w*h) = u*v*w^2*h := by
  have := congrArg (fun z => z*w*h) hc
  grind only

def count : Nat → R
  | 0 => 0
  | n+1 => count n + 1

def fact : Nat → R
  | 0 => 1
  | n+1 => count (n+1) * fact n

omit [DecidableEq I] in
private theorem const_sum (l : List I) (z : R) :
    sum l (fun _ => z) = count l.length * z := by
  induction l with
  | nil => simp [sum,count]; grind
  | cons j l ih =>
    simp only [sum,List.map_cons,List.sum_cons,List.length_cons,count] at *
    grind only

private theorem erase_sum (l : List I) (d : I → R) (j : I) (hj : j ∈ l) :
    sum (l.erase j) d = sum l d - d j := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    by_cases h : i = j
    · subst i
      rw [List.erase_cons_head]
      simp only [sum,List.map_cons,List.sum_cons]
      grind only
    · rw [List.erase_cons_tail (by simpa using h)]
      have := ih (by grind)
      simp only [sum,List.map_cons,List.sum_cons] at *
      grind only

theorem omissions (l : List I) (d : I → R) (n : Nat) (hn : l.length = n+1) :
    sum l (fun j => sum (l.erase j) d) = count n * sum l d := by
  have he : sum l (fun j => sum (l.erase j) d) =
      sum l (fun j => sum l d - d j) :=
    sum_congr _ _ _ (fun j hj => erase_sum _ _ j hj)
  rw [he, sum_sub, const_sum, hn, count]
  grind only

/-- An inductive record of the estimates on the contraction tree.
The first argument of gap is the last vertex selected. -/
inductive Covers (gap : I → List I → R) (d : I → R) : I → List I → Prop
  | leaf (k) (h : d k ≤ gap k []) : Covers gap d k []
  | node (k) (l : List I) (hl : l ≠ [])
      (h : sum l (fun j => gap j (l.erase j)) ≤ gap k l)
      (children : ∀ j ∈ l, Covers gap d j (l.erase j)) : Covers gap d k l

theorem lower (gap : I → List I → R) (d : I → R) (k : I) (l : List I)
    (tree : Covers gap d k l) :
    match l.length with
    | 0 => d k ≤ gap k l
    | n+1 => fact n * sum l d ≤ gap k l := by
  induction tree with
  | leaf k h => exact h
  | node k l hl h _ ih =>
    have hp : 0 < l.length := List.length_pos_iff.mpr hl
    cases hn : l.length with
    | zero => omega
    | succ n =>
      simp only
      cases n with
      | zero =>
        have H : ∀ j ∈ l, 0 ≤ gap j (l.erase j) - d j := by
          intro j hj
          have tr := ih j hj
          rw [List.length_erase_of_mem hj,hn] at tr
          change d j ≤ gap j (l.erase j) at tr
          grind
        have h0 := sum_nonneg l _ H
        rw [sum_sub] at h0
        rw [fact]
        grind
      | succ n =>
        have H : ∀ j ∈ l, 0 ≤ gap j (l.erase j) - fact n * sum (l.erase j) d := by
          intro j hj
          have tr := ih j hj
          rw [List.length_erase_of_mem hj,hn] at tr
          change fact n * sum (l.erase j) d ≤ gap j (l.erase j) at tr
          grind
        have h0 := sum_nonneg l _ H
        rw [sum_sub, sum_mul, omissions l d (n+1) hn] at h0
        rw [fact]
        grind

end Clique
