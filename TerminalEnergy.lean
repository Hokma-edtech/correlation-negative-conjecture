import Std

/-!
# Terminal energy identities

Algebraic part of the terminal network argument over an arbitrary linearly
ordered field. The graph-theoretic identification of the two leading terms
of the spanning forest polynomial is on paper. The following identities
operate on arbitrary finite lists of pairs and attachments.
-/
namespace TerminalEnergy

open Lean.Grind Std

variable {R : Type} [Field R] {I J : Type}

def sum (l : List I) (f : I → R) : R := (l.map f).sum

theorem sum_add (l : List I) (f g : I → R) :
    sum l (fun i => f i + g i) = sum l f + sum l g := by
  induction l with
  | nil => simp [sum]; grind
  | cons i l ih =>
    simp only [sum,List.map_cons,List.sum_cons] at *
    rw [ih]
    grind only

theorem sum_sub (l : List I) (f g : I → R) :
    sum l (fun i => f i - g i) = sum l f - sum l g := by
  induction l with
  | nil => simp [sum]; grind
  | cons i l ih =>
    simp only [sum,List.map_cons,List.sum_cons] at *
    rw [ih]
    grind only

theorem sum_mul (l : List I) (c : R) (f : I → R) :
    sum l (fun i => c*f i) = c*sum l f := by
  induction l with
  | nil => simp [sum]; grind
  | cons i l ih =>
    simp only [sum,List.map_cons,List.sum_cons] at *
    rw [ih]
    grind only

theorem sum_congr (l : List I) (f g : I → R)
    (h : ∀ i ∈ l, f i = g i) : sum l f = sum l g := by
  unfold sum
  rw [List.map_congr_left h]

/-- Tree count after merging two ordinary spoke vertices. -/
theorem two_spokes (t x y : R) :
    2*(t-x*(1-x)-y*(1-y))+(x+y)*(2-x-y) = 2*t + (x-y)^2 := by grind only

/-- Both choices of merging a pole and a spoke vertex. -/
theorem one_spoke (t x : R) :
    t-x*(1-x)+(1-x) = t+(1-x)^2 ∧ t-x*(1-x)+x = t+(0-x)^2 := by grind only

/-- At next-to-top degree the terms proportional to the network tree
weight cancel exactly, for any number of terminal pairs. -/
theorem leading (pairs : List I) (d gamma q : I → R) (t : R) :
    sum pairs (fun i => d i*(gamma i*t + (q i)^2)) -
       t*sum pairs (fun i => d i*gamma i) =
    sum pairs (fun i => d i*(q i)^2) := by
  rw [← sum_mul, ← sum_sub]
  apply sum_congr
  intro i hi
  grind only

/-- Differentiating a private terminal construction in an interior edge.
The diagonal identity is a consequence of the row-sum identity for an
optional mark matrix, differentiated at fixed marks. -/
theorem laplacian (l : List I) (m q : I → R) (T : I → I → R)
    (hs : ∀ i j, T i j = T j i)
    (hr : ∀ i ∈ l, sum l (fun j => m j*T i j) = -(T i i)) :
    sum l (fun i => sum l (fun j => m i*m j*T i j*(q i-q j)^2)) =
      2 * (sum l (fun i => -(T i i)*m i*(q i)^2) -
        sum l (fun i => sum l (fun j => (m i*q i)*(m j*q j)*T i j))) := by
  let A := fun i j => (m i*(q i)^2)*(m j*T i j)
  let B := fun i j => (m i*q i)*(m j*q j)*T i j
  have swap : ∀ (u v : List I) (f : I → I → R),
      sum u (fun i => sum v (f i)) = sum v (fun j => sum u (fun i => f i j)) := by
    intro u v f
    induction u with
    | nil =>
      induction v with
      | nil => simp [sum]
      | cons j v ih =>
        simp only [sum,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons] at *
        grind
    | cons i u ih =>
      have cons (g : I → R) := show sum (i::u) g = g i + sum u g by simp [sum]
      simp only [cons,sum_add,ih]
  have eqA : sum l (fun i => sum l (A i)) = sum l (fun i => -(T i i)*m i*(q i)^2) := by
    apply sum_congr
    intro i hi
    unfold A
    rw [sum_mul,hr i hi]
    grind only
  have eq : ∀ i j, m i*m j*T i j*(q i-q j)^2 = A i j + A j i - 2*B i j := by
    intro i j
    unfold A B
    rw [hs j i]
    grind only
  simp only [eq,sum_sub,sum_add,sum_mul]
  rw [← swap l l A,eqA]
  unfold B
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem sum_nonneg (l : List I) (f : I → R) (h : ∀ i ∈ l, 0 ≤ f i) :
    0 ≤ sum l f := by
  induction l with
  | nil => simp [sum]
  | cons i l ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [sum,List.map_cons,List.sum_cons] at *
    grind

/-- The weighted variance bound written with z=m*u. No positive
weight hypothesis is needed. -/
theorem variance (l : List I) (r q : I → R) (u : R)
    (hr : ∀ i ∈ l, 0 ≤ r i) (hu : sum l (fun i => q i*r i) = u * sum l r) :
    (u^2)*sum l r ≤ sum l (fun i => (q i)^2*r i) := by
  have h := sum_nonneg l (fun i => (q i-u)^2*r i)
    (fun i hi => OrderedRing.mul_nonneg OrderedRing.sq_nonneg (hr i hi))
  have he : ∀ i, (q i-u)^2*r i = (q i)^2*r i - (2*u)*(q i*r i) + u^2*r i := by
    intro i; grind only
  simp only [he,sum_add,sum_sub,sum_mul,hu] at h
  grind

/-- If the interior matrix form at private-terminal potentials is
nonnegative, so is the full expression for any nonnegative attachments
having the same total marks m and first moments z=m*u. -/
theorem interior (vertices : List I) (terminals : List J) (r : I → J → R)
    (q : J → R) (u d : I → R) (quadratic : R)
    (hr : ∀ i ∈ vertices, ∀ j ∈ terminals, 0 ≤ r i j)
    (hd : ∀ i ∈ vertices, 0 ≤ d i)
    (hu : ∀ i ∈ vertices, sum terminals (fun j => q j*r i j) = u i*sum terminals (r i))
    (h : quadratic ≤ sum vertices (fun i => d i*((u i)^2 * sum terminals (r i)))) :
    quadratic ≤ sum vertices (fun i => d i * sum terminals (fun j => (q j)^2*r i j)) := by
  have bound := sum_nonneg vertices
    (fun i => d i * (sum terminals (fun j => (q j)^2*r i j) - (u i)^2 * sum terminals (r i)))
    (fun i hi => OrderedRing.mul_nonneg (hd i hi) (by
      have := variance terminals (r i) q (u i) (hr i hi) (hu i hi)
      grind))
  have dist : ∀ a b c : R, a*(b-c) = a*b-a*c := by intros; grind only
  simp only [dist,sum_sub] at bound
  grind


/-- Schur cost estimate from testing the positive form B at z'−u m'.
The hypothesis represents exactly its quadratic form on this line. -/
theorem pendant_cost (B c W : R) (hc : 0 < c)
    (h : ∀ u : R, 0 ≤ B-2*u*W+c*u^2) :
    W^2 ≤ c*B := by
  let u := W/c
  have hu : u*c = W := Field.div_mul_cancel (by grind)
  have hp := OrderedRing.mul_nonneg (show 0 ≤ c by grind) (h u)
  have id : c*(B-2*u*W+c*u^2) = c*B-W^2 := by rw [← hu]; grind only
  rw [id] at hp
  grind

/-- Scalar completion of squares for the effective mark at an articulation
vertex. The separate terms A and A' are the costs before and after gluing,
with their respective positive denominators cleared. -/
theorem pendant_sign (B c W m z A A' v core : R) (hc : 0 < c) (hm : 0 < m)
    (ha : m*A = z^2) (ha' : (m+c)*A' = (z+W)^2)
    (hv : v ≤ 0) (hcore : 0 ≤ core)
    (h : ∀ u : R, 0 ≤ B-2*u*W+c*u^2) :
    0 ≤ core-v*(B+A-A') := by
  have hb := pendant_cost B c W hc h
  have hmc : 0 < m+c := by grind
  have pos := OrderedRing.mul_pos (OrderedRing.mul_pos hm hc) hmc
  have sum := OrderedRing.mul_nonneg
      (show 0 ≤ m*(m+c) from by have := OrderedRing.mul_pos hm hmc; grind)
      (show 0 ≤ c*B-W^2 by grind)
  have sq : 0 ≤ (c*z-m*W)^2 := OrderedRing.sq_nonneg
  have hid : m*c*(m+c)*(B+A-A') = m*(m+c)*(c*B-W^2)+(c*z-m*W)^2 := by grind only
  have hp : 0 ≤ B+A-A' := by
    by_cases bad : B+A-A' < 0
    · have := OrderedRing.mul_lt_mul_of_pos_left bad pos
      grind
    · grind
  have := OrderedRing.mul_nonneg (show 0 ≤ -v by grind) hp
  grind

end TerminalEnergy
