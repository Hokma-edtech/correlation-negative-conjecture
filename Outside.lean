import Std
/-!
# Two-forest support bounds
Path compression for a tested edge, the bound for the number of choices
on a cycle, and summation of the losses assigned to each cycle.
The decomposition into blocks and active paths is proved on paper.
-/
namespace Outside
open Lean.Grind Std
variable {R : Type} [CommRing R]

theorem marked_path (a b n e f ef : R) :
    ((a-b)*n + b*e)*(a*f) - (a*n)*((a-b)*f + b*ef) =
      a*b*(e*f - n*ef) := by grind only

theorem states (x : R) : x+x+x*x = x*(2+x) := by grind only

theorem choices (h r : Nat) (h2 : 2 ≤ h) (bound : h ≤ 2*r) :
    2^(h-2)-1 ≤ 4^(r-1)-1 := by
  have eq : 4^(r-1) = 2^(2*(r-1)) := by rw [Nat.pow_mul]
  rw [eq]
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1

def mass (a : R) : List R → R
  | [] => 1
  | x :: xs => (1+a*x)*mass a xs

/-- Subsets of size j are counted with multiplier 4^(j-1) - 1
for j at least two. The multiplier vanishes for singletons. -/
def excess : List R → R
  | [] => 0
  | x :: xs => excess xs + x*(mass 4 xs - mass 1 xs)

theorem tail (xs : List R) : 4 * excess xs = mass 4 xs - 4*mass 1 xs + 3 := by
  induction xs with
  | nil => simp only [mass, excess]; grind only
  | cons x t ih =>
    simp only [mass, excess]
    grind only

variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R]

theorem product_test (xs : List R) (H : R) (h : H ≤ excess xs)
    (hp : mass 4 xs < 1 + 4 * mass 1 xs) : H < 1 := by
  have := tail xs
  grind

/-- An entry gives the cost of an extension and the weight of
outside forests admissible for that extension. -/
def charge : List (R × R) → R
  | [] => 0
  | (x,w) :: t => x*w + charge t

theorem outside_bound (W : R) (l : List (R × R))
    (h : ∀ i ∈ l, 0 ≤ i.1 ∧ i.2 ≤ W) :
    charge l ≤ W * (l.map Prod.fst).sum := by
  induction l with
  | nil => simp only [charge, List.map_nil, List.sum_nil]; grind
  | cons e t ih =>
    obtain ⟨x,w⟩ := e
    have h1 : 0 ≤ x ∧ w ≤ W := h (x,w) (by simp)
    have h2 := OrderedRing.mul_nonneg h1.1 (show 0 ≤ W-w by grind)
    have h3 := ih (by intro i hi; exact h i (by simp [hi]))
    simp only [charge, List.map_cons, List.sum_cons]
    grind

theorem cycle_bound (b W : R) (l : List (R × R))
    (hb : 0 < b) (hw : 0 < W) (h : ∀ i ∈ l, 0 ≤ i.1 ∧ i.2 ≤ W)
    (hH : (l.map Prod.fst).sum < 1) : 0 < W*b - b*charge l := by
  have h1 := outside_bound W l h
  have h2 := OrderedRing.mul_pos hw (show 0 < 1 - (l.map Prod.fst).sum by grind)
  have h3 := OrderedRing.mul_pos hb (show 0 < W - charge l by grind)
  grind

theorem grouped_sign (D : R) (entries : List R)
    (lb : entries.sum ≤ D)
    (hn : ∀ x ∈ entries, 0 ≤ x) (hp : ∃ x ∈ entries, 0 < x) : 0 < D := by
  have aux (l : List R) (hl : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
    induction l with
    | nil => simp
    | cons a t ih =>
      have := ih (by intro x hx; exact hl x (by simp [hx]))
      have := hl a (by simp)
      rw [List.sum_cons]; grind
  obtain ⟨x,hx,hpos⟩ := hp
  obtain ⟨s,t,eq⟩ := List.append_of_mem hx
  subst entries
  have := aux s (by intro y hy; exact hn y (by simp [hy]))
  have := aux t (by intro y hy; exact hn y (by simp [hy]))
  have app (a b : List R) : (a ++ b).sum = a.sum+b.sum := by
    induction a with
    | nil => simp only [List.nil_append, List.sum_nil]; grind only
    | cons z a ih => simp only [List.cons_append, List.sum_cons, ih]; grind only
  rw [app, List.sum_cons] at lb
  grind
end Outside
