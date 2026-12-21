import Std

/-!
# Exterior cone for a boundary of size three

A bivector is represented by its alternating evaluation on two test
columns. The columns have five entries indexed by the discrete partition,
the three possible pairs, and the one-block partition. The cone has
fifteen generators. Its definition permits finite nonnegative linear
combinations over an arbitrary linearly ordered field.
-/
namespace LayerCone
open Lean.Grind Std

inductive Pair where
  | p | q | r
  deriving DecidableEq

def Pair.next : Pair → Pair
  | .p => .q
  | .q => .r
  | .r => .p

inductive Part where
  | discrete
  | pair (i : Pair)
  | triple

open Part

abbrev Column (R : Type) := Part → R
abbrev Form (R : Type) := Column R → Column R → R

variable {R : Type} [Field R]

def wedge (a b : Part) (x y : Column R) := x a * y b - x b * y a
def plus (u v : Form R) : Form R := fun x y => u x y + v x y
def scale (s : R) (v : Form R) : Form R := fun x y => s * v x y

def A (i : Pair) : Form R := wedge discrete (pair i)
def B (i j : Pair) : Form R := plus (wedge discrete triple) (wedge (pair i) (pair j))
def X (i : Pair) : Form R := wedge (pair i) triple
def C (i : Pair) : Form R := fun x y =>
  X i.next x y + X i.next.next x y - X i x y
def D (i : Pair) : Form R := fun x y => wedge discrete triple x y - X i x y

/-- Pullback of a test column by insertion of a pair edge of activity s. -/
def insert (s : R) (j : Pair) (x : Column R) : Column R
  | discrete => x discrete + s*x (pair j)
  | pair i => if i = j then x (pair i) else x (pair i) + s*x triple
  | triple => x triple

/-- Second exterior power of edge insertion. -/
def step (s : R) (j : Pair) (v : Form R) : Form R :=
  fun x y => v (insert s j x) (insert s j y)

theorem twice_X (i : Pair) :
    scale (2 : R) (X i) = plus (C i.next) (C i.next.next) := by
  funext x y
  cases i <;> simp only [scale, plus, C, Pair.next] <;> grind only

theorem C_other (i j k : Pair) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x y : Column R) : C k x y = X i x y + X j x y - X k x y := by
  cases i <;> cases j <;> cases k <;> simp_all [C, Pair.next] <;> grind only

theorem insert_A_same (s : R) (j : Pair) : step s j (A j) = A j := by
  funext x y
  simp only [step, A, wedge, insert]
  grind only

theorem insert_A_other (s : R) (i j : Pair) (h : i ≠ j) :
    step s j (A i) = plus (A i) (plus (scale s (B j i)) (scale (s^2) (X j))) := by
  funext x y
  simp only [step, A, B, X, wedge, insert, ite_eq_right h, plus, scale]
  grind only

theorem insert_B_first (s : R) (i k : Pair) (h : i ≠ k) :
    step s i (B i k) = plus (B i k) (scale (2*s) (X i)) := by
  funext x y
  simp only [step, B, X, wedge, insert, ite_eq_right (Ne.symm h),
    plus, scale]
  grind only

theorem insert_B_second (s : R) (i k : Pair) (h : i ≠ k) :
    step s k (B i k) = B i k := by
  funext x y
  simp only [step, B, wedge, insert, ite_eq_right h, plus]
  grind only

theorem insert_B_other (s : R) (i k j : Pair) (h : i ≠ k) (hi : i ≠ j) (hk : k ≠ j) :
    step s j (B i k) = plus (B i k) (scale s (C k)) := by
  funext x y
  simp only [step, B, plus, scale, C_other i j k hi h (Ne.symm hk), X, wedge,
    insert, ite_eq_right hi, ite_eq_right hk]
  grind only

theorem insert_X (s : R) (i j : Pair) : step s j (X i) = X i := by
  funext x y
  simp only [step, X, wedge, insert]
  split <;> grind only

theorem insert_C (s : R) (i j : Pair) : step s j (C i) = C i := by
  funext x y
  change step s j (X i.next) x y + step s j (X i.next.next) x y -
    step s j (X i) x y = _
  rw [insert_X, insert_X, insert_X]
  rfl

theorem insert_D (s : R) (i j : Pair) :
    step s j (D i) = plus (D i) (scale s (X j)) := by
  funext x y
  change wedge discrete triple (insert s j x) (insert s j y) -
    step s j (X i) x y = _
  rw [insert_X]
  simp only [plus, scale, D, X, wedge, insert]
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

inductive Cone : Form R → Prop where
  | a (i : Pair) : Cone (A i)
  | b (i k : Pair) (h : i ≠ k) : Cone (B i k)
  | c (i : Pair) : Cone (C i)
  | d (i : Pair) : Cone (D i)
  | add {u v : Form R} : Cone u → Cone v → Cone (plus u v)
  | smul {s : R} {u : Form R} : 0 ≤ s → Cone u → Cone (scale s u)

theorem X_mem (i : Pair) : Cone (R := R) (X i) := by
  have hp : (0 : R) < 1 := OrderedRing.zero_lt_one
  have h2 : (0 : R) < 2 := by grind
  have he : (2 : R) * (2 : R)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hn : (0 : R) ≤ (2 : R)⁻¹ := by
    apply Classical.byContradiction
    intro h
    have hl : (0 : R) < -(2 : R)⁻¹ := by grind
    have := OrderedRing.mul_pos h2 hl
    grind
  have hu : scale ((2 : R)⁻¹) (plus (C i.next) (C i.next.next)) = X i := by
    rw [← twice_X]
    funext x y
    simp only [scale]
    grind only
  rw [← hu]
  exact Cone.smul hn (Cone.add (Cone.c _) (Cone.c _))

theorem invariant (s : R) (hs : 0 ≤ s) (j : Pair) {v : Form R} (hv : Cone v) :
    Cone (step s j v) := by
  induction hv with
  | a i =>
    by_cases h : i = j
    · subst i
      rw [insert_A_same]
      exact Cone.a _
    · rw [insert_A_other s i j h]
      exact Cone.add (Cone.a _) (Cone.add (Cone.smul hs (Cone.b _ _ (Ne.symm h)))
        (Cone.smul OrderedRing.sq_nonneg (X_mem _)))
  | b i k h =>
    by_cases hi : i = j
    · subst j
      rw [insert_B_first s i k h]
      exact Cone.add (Cone.b _ _ h) (Cone.smul (by grind) (X_mem _))
    by_cases hk : k = j
    · subst j
      rw [insert_B_second s i k h]
      exact Cone.b _ _ h
    rw [insert_B_other s i k j h hi hk]
    exact Cone.add (Cone.b _ _ h) (Cone.smul hs (Cone.c _))
  | c i =>
    rw [insert_C]
    exact Cone.c _
  | d i =>
    rw [insert_D]
    exact Cone.add (Cone.d _) (Cone.smul hs (X_mem _))
  | add _ _ hu hv => exact Cone.add hu hv
  | smul h _ hu => exact Cone.smul h hu

/-- Compatibility matrix. Its discrete row is the all-ones column and
its pair rows indicate whether a last edge would be accepted. -/
def J : Part → Column R
  | discrete => fun _ => 1
  | pair i => fun
    | discrete => 1
    | pair k => if i = k then 0 else 1
    | triple => 0
  | triple => fun
    | discrete => 1
    | _ => 0

/-- Terminal Rayleigh sign, equivalently the pairing with Aᵢ. -/
theorem terminal {v : Form R} (hv : Cone v) (i : Pair) :
    v (J discrete) (J (pair i)) ≤ 0 := by
  have hp : (0 : R) < 1 := OrderedRing.zero_lt_one
  induction hv with
  | a j =>
    simp only [A, wedge, J]
    split <;> grind
  | b j k _ =>
    simp only [B, plus, wedge, J]
    grind
  | c j =>
    cases i <;> cases j <;> simp [C, X, wedge, J, Pair.next] <;> grind
  | d j =>
    simp only [D, X, wedge, J]
    grind
  | add _ _ hu hw =>
    unfold plus
    grind
  | @smul s u h _ hu =>
    have hh := OrderedRing.mul_nonneg h (show (0 : R) ≤ -(u (J discrete) (J (pair i))) by grind)
    unfold scale
    grind

/-- Pairing with Bᵢⱼ under the second compound of J. -/
theorem pairing_B {v : Form R} (hv : Cone v) (i j : Pair) :
    v (J discrete) (J triple) + v (J (pair i)) (J (pair j)) ≤ 0 := by
  have hp : (0 : R) < 1 := OrderedRing.zero_lt_one
  induction hv with
  | a k => simp only [A, wedge, J]; grind
  | b k l _ =>
    simp only [B, plus, wedge, J]
    repeat' split
    all_goals grind
  | c k => simp only [C, X, wedge, J]; grind
  | d k => simp only [D, X, wedge, J]; grind
  | add _ _ hu hw => unfold plus; grind
  | @smul s u h _ hu =>
    have hh := OrderedRing.mul_nonneg h
      (show (0 : R) ≤ -(u (J discrete) (J triple) + u (J (pair i)) (J (pair j))) by grind)
    unfold scale
    grind

/-- Pairing with Cᵢ under the second compound of J. -/
theorem pairing_C {v : Form R} (hv : Cone v) (i : Pair) :
    v (J (pair i.next)) (J triple) + v (J (pair i.next.next)) (J triple) -
      v (J (pair i)) (J triple) ≤ 0 := by
  have hp : (0 : R) < 1 := OrderedRing.zero_lt_one
  induction hv with
  | a k => cases i <;> cases k <;> simp [A, wedge, J, Pair.next] <;> grind
  | b k l _ => simp only [B, plus, wedge, J]; grind
  | c k => simp only [C, X, wedge, J]; grind
  | d k => simp only [D, X, wedge, J]; grind
  | add _ _ hu hw => unfold plus; grind
  | @smul s u h _ hu =>
    have hh := OrderedRing.mul_nonneg h
      (show (0 : R) ≤ -(u (J (pair i.next)) (J triple) + u (J (pair i.next.next)) (J triple) -
        u (J (pair i)) (J triple)) by grind)
    unfold scale
    grind

/-- Pairing with Dᵢ under the second compound of J. -/
theorem pairing_D {v : Form R} (hv : Cone v) (i : Pair) :
    v (J discrete) (J triple) - v (J (pair i)) (J triple) ≤ 0 := by
  have hp : (0 : R) < 1 := OrderedRing.zero_lt_one
  induction hv with
  | a k => simp only [A, wedge, J]; grind
  | b k l _ => simp only [B, plus, wedge, J]; grind
  | c k => simp only [C, X, wedge, J]; grind
  | d k => simp only [D, X, wedge, J]; grind
  | add _ _ hu hw => unfold plus; grind
  | @smul s u h _ hu =>
    have hh := OrderedRing.mul_nonneg h
      (show (0 : R) ≤ -(u (J discrete) (J triple) - u (J (pair i)) (J triple)) by grind)
    unfold scale
    grind

theorem antisymm {v : Form R} (hv : Cone v) (x y : Column R) : v y x = -(v x y) := by
  induction hv with
  | a i => unfold A wedge; grind only
  | b i j _ => unfold B plus wedge; grind only
  | c i => unfold C X wedge; grind only
  | d i => unfold D X wedge; grind only
  | add _ _ hu hw => unfold plus; grind only
  | smul _ _ hu => unfold scale; grind only

def basis : Part → Column R
  | discrete => fun
    | discrete => 1
    | _ => 0
  | pair i => fun
    | pair j => if i = j then 1 else 0
    | _ => 0
  | triple => fun
    | triple => 1
    | _ => 0

open Pair

/-- The contraction u (∧² J) vᵀ, in coordinates 01,02,03,04,12,13,14,23,24,34. -/
def compound (u v : Form R) : R :=
  let entry := fun a b => u (J a) (J b) * v (basis a) (basis b)
  entry discrete (pair p) + entry discrete (pair q) + entry discrete (pair r) +
  entry discrete triple + entry (pair p) (pair q) + entry (pair p) (pair r) +
  entry (pair p) triple + entry (pair q) (pair r) + entry (pair q) triple +
  entry (pair r) triple

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem compound_A {u : Form R} (i : Pair) :
    compound u (A i) = u (J discrete) (J (pair i)) := by
  cases i <;> simp [compound, A, wedge, basis] <;> grind only

theorem compound_B {u : Form R} (hu : Cone u) (i j : Pair) (h : i ≠ j) :
    compound u (B i j) = u (J discrete) (J triple) + u (J (pair i)) (J (pair j)) := by
  have hf := antisymm hu (J (pair i)) (J (pair j))
  cases i <;> cases j <;> simp_all only [ne_eq, not_true_eq_false,
    compound, B, plus, wedge, basis] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem compound_C {u : Form R} (i : Pair) :
    compound u (C i) = u (J (pair i.next)) (J triple) +
      u (J (pair i.next.next)) (J triple) - u (J (pair i)) (J triple) := by
  cases i <;> simp [compound, C, X, wedge, basis, Pair.next] <;> grind only

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem compound_D {u : Form R} (i : Pair) :
    compound u (D i) = u (J discrete) (J triple) - u (J (pair i)) (J triple) := by
  cases i <;> simp [compound, D, X, wedge, basis] <;> grind only

theorem compound_nonpos {u v : Form R} (hu : Cone u) (hv : Cone v) :
    compound u v ≤ 0 := by
  induction hv with
  | a i => rw [compound_A]; exact terminal hu i
  | b i j h => rw [compound_B hu i j h]; exact pairing_B hu i j
  | c i => rw [compound_C]; exact pairing_C hu i
  | d i => rw [compound_D]; exact pairing_D hu i
  | @add v w _ _ hv hw =>
    have he : compound u (plus v w) = compound u v + compound u w := by
      unfold compound plus
      grind only
    rw [he]
    grind
  | @smul s v h _ hv =>
    have he : compound u (scale s v) = s * compound u v := by
      unfold compound scale
      grind only
    have hh := OrderedRing.mul_nonneg h (show 0 ≤ -compound u v by grind)
    rw [he]
    grind

/-- Any list of nonnegative terminal edges preserves the final sign. -/
theorem terminal_list {v : Form R} (hv : Cone v) (edges : List (R × Pair))
    (hs : ∀ e ∈ edges, 0 ≤ e.1) (j : Pair) :
    (edges.foldl (fun u e => step e.1 e.2 u) v) (J discrete) (J (pair j)) ≤ 0 := by
  induction edges generalizing v with
  | nil => exact terminal hv j
  | cons e es ih =>
    rw [List.foldl_cons]
    exact ih (invariant _ (hs e (by simp)) e.2 hv) (fun a ha => hs a (by simp [ha]))

end LayerCone
