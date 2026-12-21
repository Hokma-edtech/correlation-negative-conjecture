import Std

/-!
# Energy inequalities on finite arrays

The singular-coordinate estimate is proved for arbitrary finite index lists
over a linearly ordered field. No assumption is required on the signs or
distinctness of the diagonal entries. Orthogonal changes of basis are external
to this file. The second part proves the mark cost bound pointwise and sums it
over arbitrary finite lists.
-/
namespace ForestEnergy
open Lean.Grind Std

variable {R : Type} [Field R] {I J : Type}

def total (L : List I) (f : I → R) : R := (L.map f).sum

theorem total_add (L : List I) (f g : I → R) :
    total L (fun i => f i + g i) = total L f + total L g := by
  induction L with
  | nil => simp [total]; grind
  | cons i L ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    grind only

theorem total_sub (L : List I) (f g : I → R) :
    total L (fun i => f i - g i) = total L f - total L g := by
  induction L with
  | nil => simp [total]; grind
  | cons i L ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    grind only

theorem total_mul (L : List I) (x : R) (f : I → R) :
    total L (fun i => x * f i) = x * total L f := by
  induction L with
  | nil => simp [total]; grind
  | cons i L ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    grind only

theorem total_congr (L : List I) (f g : I → R)
    (h : ∀ i ∈ L, f i = g i) : total L f = total L g := by
  unfold total
  rw [List.map_congr_left h]

theorem total_swap (L : List I) (M : List J) (f : I → J → R) :
    total L (fun i => total M (f i)) = total M (fun j => total L (fun i => f i j)) := by
  induction L with
  | nil =>
    induction M with
    | nil => rfl
    | cons j M ih =>
      unfold total at *
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at *
      grind
  | cons i L ih =>
    have cons (g : I → R) : total (i::L) g = g i + total L g := by simp [total]
    simp only [cons,total_add,ih]

def doubleSum (L : List I) (f : I → I → R) := total L (fun i => total L (f i))

theorem double_add (L : List I) (f g : I → I → R) :
    doubleSum L (fun i j => f i j + g i j) = doubleSum L f + doubleSum L g := by
  simp only [doubleSum,total_add]

theorem double_sub (L : List I) (f g : I → I → R) :
    doubleSum L (fun i j => f i j - g i j) = doubleSum L f - doubleSum L g := by
  simp only [doubleSum,total_sub]

theorem double_mul (L : List I) (x : R) (f : I → I → R) :
    doubleSum L (fun i j => x * f i j) = x * doubleSum L f := by
  simp only [doubleSum,total_mul]

theorem double_swap (L : List I) (f : I → I → R) :
    doubleSum L (fun i j => f j i) = doubleSum L f := (total_swap L L f).symm

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem total_nonneg (L : List I) (f : I → R) (h : ∀ i ∈ L, 0 ≤ f i) :
    0 ≤ total L f := by
  induction L with
  | nil => simp [total]
  | cons i L ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    unfold total at *
    simp only [List.map_cons,List.sum_cons]
    grind

private theorem div_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x/y := by
  have hm := Field.div_mul_cancel (x := x) (y := y) (by grind)
  apply Classical.byContradiction
  intro h
  have hl : x/y < 0 := by grind
  have hh := OrderedRing.mul_lt_mul_of_pos_right hl hy
  grind

def D (u : R) := 1+u^2

theorem positive (u : R) : 0 < D u := by
  have h : 0 ≤ u^2 := OrderedRing.sq_nonneg
  unfold D
  grind

def traceTerm (u v a : R) := a^2 * D v / D u

def squareTerm (u v a b : R) :=
    (D v*u*a - D u*v*b)^2 / (D u * D v)

theorem pair_identity (u v a b : R) :
    a^2+b^2+(a*v-b*u)^2 - (traceTerm u v a + traceTerm v u b) =
      squareTerm u v a b := by
  have hu := positive u
  have hv := positive v
  have hp := OrderedRing.mul_pos hu hv
  have ha : traceTerm u v a * D u = a^2 * D v := Field.div_mul_cancel (by grind)
  have hb : traceTerm v u b * D v = b^2 * D u := Field.div_mul_cancel (by grind)
  have hs : squareTerm u v a b * (D u * D v) = (D v*u*a-D u*v*b)^2 :=
    Field.div_mul_cancel (by grind)
  have cancel {x y : R} (h : x * (D u * D v) = y * (D u * D v)) : x = y := by
    have hm := Field.mul_inv_cancel (a := D u * D v) (by grind)
    calc
      x = x * (D u * D v) * (D u * D v)⁻¹ := by grind only
      _ = y * (D u * D v) * (D u * D v)⁻¹ := by rw [h]
      _ = y := by grind only
  apply cancel
  rw [hs]
  generalize traceTerm u v a = X at ha ⊢
  generalize traceTerm v u b = Y at hb ⊢
  unfold D at ha hb ⊢
  grind only

/-- The squared Frobenius norm of A. -/
def normSq (L : List I) (A : I → I → R) := doubleSum L (fun i j => (A i j)^2)

/-- The squared Frobenius norm of ABᵀ − BAᵀ for B = diag d. -/
def skewSq (L : List I) (d : I → R) (A : I → I → R) :=
  doubleSum L (fun i j => (A i j*d j - A j i*d i)^2)

/-- The trace tr[Aᵀ(I+BBᵀ)⁻¹ A (I+BᵀB)] for B = diag d. -/
def traceEnergy (L : List I) (d : I → R) (A : I → I → R) :=
  doubleSum L (fun i j => traceTerm (d i) (d j) (A i j))

/-- The exact doubled gap. Ordered pairs give two copies of each
unordered square, and diagonal terms are zero. -/
theorem frobenius_identity (L : List I) (d : I → R) (A : I → I → R) :
    2*normSq L A + skewSq L d A - 2*traceEnergy L d A =
      doubleSum L (fun i j => squareTerm (d i) (d j) (A i j) (A j i)) := by
  let N := fun i j => (A i j)^2
  let T := fun i j => traceTerm (d i) (d j) (A i j)
  let V := fun i j => (A i j*d j - A j i*d i)^2
  have h : (fun i j => squareTerm (d i) (d j) (A i j) (A j i)) =
      fun i j => N i j + N j i + V i j - (T i j + T j i) :=
    funext fun i => funext fun j => (pair_identity _ _ _ _).symm
  rw [h,double_sub,double_add,double_add,double_add,double_swap L N,double_swap L T]
  change 2*doubleSum L N + doubleSum L V - 2*doubleSum L T = _
  grind only

theorem frobenius (L : List I) (d : I → R) (A : I → I → R) :
    2*traceEnergy L d A ≤ 2*normSq L A + skewSq L d A := by
  have h : 0 ≤ 2*normSq L A + skewSq L d A - 2*traceEnergy L d A := by
    rw [frobenius_identity]
    apply total_nonneg
    intro i _
    apply total_nonneg
    intro j _
    exact div_nonneg OrderedRing.sq_nonneg (OrderedRing.mul_pos (positive _) (positive _))
  grind

/-- Finite coordinate inner product. -/
def dot (M : List J) (f x : J → R) := total M (fun j => f j * x j)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_square (M : List J) (f x : J → R) (c : R) :
    total M (fun j => (x j-c*f j)^2) =
      dot M x x - 2*c*dot M f x + c^2*dot M f f := by
  have h : (fun j => (x j-c*f j)^2) =
      (fun j => x j*x j - 2*c*(f j*x j) + c^2*(f j*f j)) := by
    funext j
    grind only
  rw [h,total_add,total_sub,total_mul,total_mul]
  rfl

theorem dot_cauchy (M : List J) (f x : J → R) (h : 0 < dot M f f) :
    dot M f x ^ 2 ≤ dot M f f * dot M x x := by
  let c := dot M f x / dot M f f
  have hc : c * dot M f f = dot M f x := Field.div_mul_cancel (by grind)
  have hn : 0 ≤ total M (fun j => (x j-c*f j)^2) :=
    total_nonneg M _ (fun _ _ => OrderedRing.sq_nonneg)
  rw [dot_square] at hn
  have hp := OrderedRing.mul_nonneg (show 0 ≤ dot M f f by grind) hn
  have hid : dot M f f * (dot M x x - 2*c*dot M f x + c^2*dot M f f) =
      dot M f f * dot M x x - dot M f x ^ 2 := by
    rw [← hc]
    grind only
  rw [hid] at hp
  grind

theorem mark_cost (M : List J) (f x : J → R) (r z : R)
    (h : 0 < dot M f f) (hr : 0 ≤ r) (hz : dot M f x = z) :
    r*z^2 / dot M f f ≤ r*dot M x x := by
  have hc := dot_cauchy M f x h
  rw [hz] at hc
  have hm := OrderedRing.mul_le_mul_of_nonneg_left hc hr
  have he := Field.div_mul_cancel (x := r*z^2) (y := dot M f f) (by grind)
  apply Classical.byContradiction
  intro hbad
  have hl : r*dot M x x < r*z^2 / dot M f f := by grind
  have hh := OrderedRing.mul_lt_mul_of_pos_right hl h
  grind only

def markBound (L : List I) (M : List J) (f : I → J → R) (r z : I → R) :=
  total L (fun i => r i*(z i)^2 / dot M (f i) (f i))

def addedEnergy (L : List I) (M : List J) (x : I → J → R) (r : I → R) :=
  total L (fun i => r i * dot M (x i) (x i))

theorem total_cost (L : List I) (M : List J) (f x : I → J → R) (r z : I → R)
    (h : ∀ i ∈ L, 0 < dot M (f i) (f i))
    (hr : ∀ i ∈ L, 0 ≤ r i) (hz : ∀ i ∈ L, dot M (f i) (x i) = z i) :
    markBound L M f r z ≤ addedEnergy L M x r := by
  have hdiff : 0 ≤ addedEnergy L M x r - markBound L M f r z := by
    unfold addedEnergy markBound
    rw [← total_sub]
    apply total_nonneg
    intro i hi
    have hm := mark_cost M (f i) (x i) (r i) (z i) (h i hi) (hr i hi) (hz i hi)
    grind
  grind


/-- Inner product on vector-valued arrays. -/
def inner (L : List I) (M : List J) (x y : I → J → R) :=
  total L (fun i => dot M (x i) (y i))

/-- The supplied operator represents B ⊗ I on the arrays. The three
properties are precisely those used by the constrained minimum argument. -/
structure PositiveOperator (L : List I) (M : List J)
    (B : (I → J → R) → I → J → R) : Prop where
  sub : ∀ x y i j, B (fun k l => x k l-y k l) i j = B x i j - B y i j
  symmetric : ∀ x y, inner L M x (B y) = inner L M y (B x)
  nonneg : ∀ x, 0 ≤ inner L M x (B x)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem inner_sub_left (L : List I) (M : List J) (x y z : I → J → R) :
    inner L M (fun k l => x k l - y k l) z =
      inner L M x z - inner L M y z := by
  have h : ∀ a b c : R, (a-b)*c = a*c-b*c := by intros; grind only
  simp only [inner,dot,h,total_sub]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem inner_sub_right (L : List I) (M : List J) (z x y : I → J → R) :
    inner L M z (fun k l => x k l - y k l) =
      inner L M z x - inner L M z y := by
  have h : ∀ a b c : R, a*(b-c) = a*b-a*c := by intros; grind only
  simp only [inner,dot,h,total_sub]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dual_pairing (L : List I) (M : List J) (f x y : I → J → R)
    (z v : I → R) (hz : ∀ i ∈ L, dot M (f i) (x i) = z i)
    (hy : ∀ i ∈ L, ∀ j ∈ M, y i j = v i * f i j) :
    inner L M x y = dot L v z := by
  unfold inner dot
  apply total_congr
  intro i hi
  rw [← hz i hi]
  unfold dot
  rw [← total_mul]
  apply total_congr
  intro j hj
  rw [hy i hi j hj]
  grind only

/-- If Bx=Uᵀv and Ux=z, then the minimum energy subject to Uξ=z is
exactly vᵀz. This is the completion-of-squares argument with the
coordinatewise constraints and Lagrange multipliers written explicitly. -/
theorem minimum (L : List I) (M : List J) (B : (I → J → R) → I → J → R)
    (hB : PositiveOperator L M B) (f x : I → J → R) (z v : I → R)
    (hx : ∀ i ∈ L, dot M (f i) (x i) = z i)
    (hv : ∀ i ∈ L, ∀ j ∈ M, B x i j = v i * f i j) :
    inner L M x (B x) = dot L v z ∧
    ∀ y : I → J → R, (∀ i ∈ L, dot M (f i) (y i) = z i) →
      dot L v z ≤ inner L M y (B y) := by
  have hxx := dual_pairing L M f x (B x) z v hx hv
  refine ⟨hxx,?_⟩
  intro y hy
  have hxy := dual_pairing L M f y (B x) z v hy hv
  have hsub : B (fun k l => y k l-x k l) = (fun i j => B y i j - B x i j) :=
    funext (fun i => funext (fun j => hB.sub y x i j))
  have h := hB.nonneg (fun k l => y k l-x k l)
  rw [hsub, inner_sub_right, inner_sub_left, inner_sub_left, hB.symmetric x y,
    hxx,hxy] at h
  grind

/-- Energy comparison for the base and marked operators. The assumptions
specify constrained solutions Bx = Uᵀv and (B+diag r)y = Uᵀw at the
same right-hand side z. In matrix notation the conclusion is
zᵀw ≥ zᵀv + ∑ rᵢ zᵢ²/‖fᵢ‖². -/
theorem comparison (L : List I) (M : List J) (B : (I → J → R) → I → J → R)
    (hB : PositiveOperator L M B) (f x y : I → J → R) (r z v w : I → R)
    (h : ∀ i ∈ L, 0 < dot M (f i) (f i)) (hr : ∀ i ∈ L, 0 ≤ r i)
    (hx : ∀ i ∈ L, dot M (f i) (x i) = z i)
    (hy : ∀ i ∈ L, dot M (f i) (y i) = z i)
    (hv : ∀ i ∈ L, ∀ j ∈ M, B x i j = v i * f i j)
    (hw : ∀ i ∈ L, ∀ j ∈ M, B y i j + r i * y i j = w i * f i j) :
    dot L v z + markBound L M f r z ≤ dot L w z := by
  have hmin := (minimum L M B hB f x z v hx hv).2 y hy
  have hcost := total_cost L M f y r z h hr hy
  have heq : inner L M y (B y) + addedEnergy L M y r = dot L w z := by
    rw [← dual_pairing L M f y (fun i j => B y i j + r i * y i j) z w hy hw]
    have hs : ∀ a b c : R, a*(b+c*a) = a*b + c*(a*a) := by intros; grind only
    simp only [inner,dot,addedEnergy,hs,total_add,total_mul]
  grind


/- For the three pairings of four tree vertices, aᵢ and gᵢ are products
of the two entries of the path covariance matrices. A disjoint pairing
has a-product equal to s, the fourth sign moment. The remaining pairings
have equal products in each matrix. If none is disjoint, all three agree.
The actual path geometry establishing these cases is external. -/
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem path_minor (a₁ a₂ a₃ g₁ g₂ g₃ s : R)
    (h : (s = a₁ ∧ a₂ = a₃ ∧ g₂ = g₃) ∨ (s = a₂ ∧ a₁ = a₃ ∧ g₁ = g₃) ∨
         (a₁ = a₂ ∧ g₁ = g₂)) :
    a₁*g₁ - a₂*g₂ - s*(g₁-g₂) = (a₁-a₂)*g₃ := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind only

end ForestEnergy
