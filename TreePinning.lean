import Std

/-!
# The scalar quadratic forms of tree pinning

Each m, k and S is evaluated on the current test vector. The scalar
recursion below works for arbitrary nonnegative rational marks and weights,
and arbitrary rational coordinates of the test vector. Its identification
with derivatives of the graph polynomial is a separate argument.
-/

namespace TreePinning

private theorem square (a : Rat) : 0 ≤ a^2 := by
  rw [show a^2 = a*a from by grind]
  rcases (show 0 ≤ a ∨ a ≤ 0 from Rat.le_total) with h | h
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -a := by grind
    have hm := Rat.mul_nonneg hn hn
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hm

/-- Projected data at a root. -/
structure Data where
  t : Rat
  m : Rat
  k : Rat
  S : Rat

structure Good (x : Data) : Prop where
  positive : 0 < x.t
  small : x.t ≤ 1
  sign : 0 ≤ x.S
  bound : 0 ≤ (1-x.t)*x.S - (x.m-x.k)^2

theorem Good.tangent {x : Data} (h : Good x) (u : Rat) :
    0 ≤ x.S - 2*u*(x.m-x.k) + (1-x.t)*u^2 := by
  have ht := h.small
  by_cases hp : 0 < 1-x.t
  · apply Rat.le_of_mul_le_mul_left _ hp
    have hs := Rat.add_nonneg h.bound (square (x.m-x.k-(1-x.t)*u))
    grind only
  · have hz : x.t=1 := by grind only
    have hb := h.bound
    have hs := h.sign
    have hm : x.m-x.k = 0 := by
      have ha := square (x.m-x.k)
      have he : (x.m-x.k)*(x.m-x.k) = 0 := by rw [hz] at hb; grind only
      rcases Rat.mul_eq_zero.mp he with h₁|h₁ <;> exact h₁
    rw [hm,hz]
    grind only

/-- Four quantities contributed by a single branch. -/
structure Branch where
  C : Rat
  v : Rat
  d : Rat
  B : Rat

def Branch.z (a : Branch) : Rat := a.d-a.v

def contribution (x : Data) (w q : Rat) : Branch :=
  ⟨w*q*(1-x.t), w*q*x.m, w*(1+w)*q^2*x.k,
    w*(1+w)*q^2*(x.S+w*q*x.k^2) - (w*q*x.m)^2⟩

theorem branch_mass (x : Data) (w q : Rat) (hq : (1+w*x.t)*q = 1) :
    (contribution x w q).C = w*(1-(1+w)*q*x.t) := by
  unfold contribution
  dsimp only
  grind only

/-- The exact Schur complement identity, with the denominators cleared. -/
theorem branch_identity (x : Data) (w q : Rat) (hq : (1+w*x.t)*q = 1) :
    let a := contribution x w q
    a.C*a.B - a.z^2 =
      w^2*q^3*(1+w)*((1-x.t)*x.S - (x.m-x.k)^2) := by
  simp only [Branch.z, contribution]
  grind only

structure Valid (a : Branch) : Prop where
  mass : 0 ≤ a.C
  schur : 0 ≤ a.C*a.B-a.z^2
  tangent : ∀ l : Rat, 0 ≤ a.B - 2*l*a.z + a.C*l^2

def branch (x : Data) (w : Rat) : Branch :=
  contribution x w (1+w*x.t)⁻¹

/-- An identity valid also for zero branch mass, avoiding division by C. -/
theorem branch_tangent (x : Data) (w q l : Rat) (hq : (1+w*x.t)*q=1) :
    let a := contribution x w q
    let u := w*q*x.k-l
    a.B-2*l*a.z+a.C*l^2 =
      w*q*((x.S-2*u*(x.m-x.k)+(1-x.t)*u^2) +
           w*q*((1-x.t)*x.S-(x.m-x.k)^2)) := by
  simp only [Branch.z, contribution]
  grind only

theorem branch_valid {x : Data} (hx : Good x) {w : Rat} (hw : 0 ≤ w) :
    Valid (branch x w) := by
  have ht := hx.small
  have h₁ : 0 < 1+w*x.t := by
    have := Rat.mul_nonneg hw (Rat.le_of_lt hx.positive)
    grind only
  have hq := Rat.le_of_lt (Rat.inv_pos.mpr h₁)
  have hwq := Rat.mul_nonneg hw hq
  have he := Rat.mul_inv_cancel _ (Rat.ne_of_gt h₁)
  unfold branch
  constructor
  · exact Rat.mul_nonneg hwq (by grind only : 0 ≤ 1-x.t)
  · rw [branch_identity x w _ he]
    apply Rat.mul_nonneg _ hx.bound
    apply Rat.mul_nonneg _ (by grind only : 0 ≤ 1+w)
    exact Rat.mul_nonneg (square w) (Rat.pow_nonneg hq)
  · intro l
    rw [branch_tangent x w _ l he]
    exact Rat.mul_nonneg hwq
      (Rat.add_nonneg (hx.tangent _) (Rat.mul_nonneg hwq hx.bound))

def mass : List Branch → Rat
  | [] => 0
  | a :: as => a.C + mass as

def sumB : List Branch → Rat
  | [] => 0
  | a :: as => a.B + sumB as

def sumV : List Branch → Rat
  | [] => 0
  | a :: as => a.v + sumV as

def sumZ : List Branch → Rat
  | [] => 0
  | a :: as => a.z + sumZ as

theorem mass_nonneg (as : List Branch) (ha : ∀ a ∈ as, Valid a) : 0 ≤ mass as := by
  induction as with
  | nil => exact Rat.le_refl
  | cons a as ih =>
    exact Rat.add_nonneg (ha a (by simp)).mass
      (ih (fun b hb => ha b (by simp [hb])))

theorem tangent_sum (as : List Branch) (ha : ∀ a ∈ as, Valid a) (l : Rat) :
    0 ≤ sumB as - 2*l*sumZ as + mass as*l^2 := by
  induction as with
  | nil => simp only [sumB, sumZ, mass]; grind only
  | cons a as ih =>
    have h := Rat.add_nonneg ((ha a (by simp)).tangent l)
      (ih (fun b hb => ha b (by simp [hb])))
    rw [sumB, sumZ, mass]
    grind only

/-- Cauchy--Schwarz without a strict positivity requirement on the weights. -/
theorem weighted_cauchy (as : List Branch) (ha : ∀ a ∈ as, Valid a)
    (r : Rat) (hr : 0 ≤ r) :
    0 ≤ (r+mass as)*sumB as - (sumZ as)^2 := by
  let g := r+mass as
  have hm := mass_nonneg as ha
  have bound (l : Rat) : 0 ≤ sumB as - 2*l*sumZ as + g*l^2 := by
    have h := Rat.add_nonneg (tangent_sum as ha l) (Rat.mul_nonneg hr (square l))
    unfold g
    grind only
  by_cases hg : 0 < g
  · let l := sumZ as / g
    have hl : l*g = sumZ as := Rat.div_mul_cancel (Rat.ne_of_gt hg)
    have he : g*(sumB as - 2*l*sumZ as + g*l^2) = g*sumB as - (sumZ as)^2 := by grind only
    rw [← he]
    exact Rat.mul_nonneg (Rat.le_of_lt hg) (bound l)
  · have hz : g = 0 := by unfold g at *; grind only
    have he : sumZ as = 0 := by
      by_cases hZ : sumZ as = 0
      · exact hZ
      · have hd := Rat.div_mul_cancel (a:=sumB as + 1) hZ
        have h := bound ((sumB as + 1) / sumZ as)
        rw [hz] at h
        have hb := tangent_sum as ha 0
        grind only
    unfold g at hz
    rw [hz,he]
    grind only

/-- The stronger root inequality is propagated exactly. The right side is
the entire remaining loss, independent of the root test coordinate y. -/
def rootData (g y z U : Rat) : Data :=
  let p := g⁻¹
  ⟨p, y*p, (y+z)*p^2, (y^2+U-(y+z)^2*p)*p^2⟩

theorem root_identity (g y z U : Rat) (hg : 0 < g) :
    let x := rootData g y z U
    (1-x.t)*x.S - (x.m-x.k)^2 = (g⁻¹)^3*((g-1)*U-z^2) := by
  have he := Rat.mul_inv_cancel _ (Rat.ne_of_gt hg)
  simp only [rootData]
  grind only

def combine (r x : Rat) (as : List Branch) : Data :=
  rootData (1+r+mass as) (x+sumV as) (sumZ as) (sumB as)

private theorem inv_small {g : Rat} (hg : 1 ≤ g) : g⁻¹ ≤ 1 := by
  have hp : 0 < g := by grind only
  apply Rat.le_of_mul_le_mul_left _ hp
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hp), Rat.mul_one]
  exact hg

theorem root_sign (as : List Branch) (ha : ∀ a ∈ as, Valid a)
    (r y : Rat) (hr : 0 ≤ r) :
    0 ≤ (rootData (1+r+mass as) y (sumZ as) (sumB as)).S := by
  let g := 1+r+mass as
  have hm := mass_nonneg as ha
  have hg : 0 < g := by unfold g; grind only
  let l := (y+sumZ as)*g⁻¹
  have hb := Rat.add_nonneg (tangent_sum as ha l)
    (Rat.add_nonneg (square (y-l)) (Rat.mul_nonneg hr (square l)))
  have he := Rat.mul_inv_cancel _ (Rat.ne_of_gt hg)
  have hid :
      sumB as-2*l*sumZ as + mass as*l^2 + ((y-l)^2+r*l^2) =
      y^2+sumB as-(y+sumZ as)^2*g⁻¹ := by
    unfold l g at *
    grind only
  rw [hid] at hb
  exact Rat.mul_nonneg hb (square g⁻¹)

theorem combine_good (r x : Rat) (hr : 0 ≤ r)
    (as : List Branch) (ha : ∀ a ∈ as, Valid a) : Good (combine r x as) := by
  have hm := mass_nonneg as ha
  have hg : 1 ≤ 1+r+mass as := by grind only
  have hp : 0 < 1+r+mass as := by grind only
  have hi := Rat.inv_pos.mpr hp
  unfold combine
  refine ⟨hi, inv_small hg, root_sign as ha r (x+sumV as) hr, ?_⟩
  rw [root_identity _ _ _ _ hp]
  apply Rat.mul_nonneg (Rat.pow_nonneg (Rat.le_of_lt hi))
  have := weighted_cauchy as ha r hr
  grind only

/-- At a node the marked coordinate and a test coordinate are arbitrary.
The branches may have any finite cardinality, including zero. -/
inductive Tree where
  | node (r x : Rat) (hr : 0 ≤ r) (children : List ({w : Rat // 0 ≤ w} × Tree))

structure Certified where
  data : Data
  good : Good data

def attach (a : {w : Rat // 0 ≤ w}) (v : Certified) : {b : Branch // Valid b} :=
  ⟨branch v.data a.val, branch_valid v.good a.property⟩

def merge (r x : Rat) (hr : 0 ≤ r) (cs : List {b : Branch // Valid b}) : Certified :=
  ⟨combine r x (cs.map Subtype.val), combine_good r x hr _ (by
    intro a ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact v.property)⟩

def Tree.run : Tree → Certified
  | .node r x hr cs => merge r x hr (cs.map (fun v => attach v.1 v.2.run))
decreasing_by
  have hv := List.sizeOf_lt_of_mem (a := v) (by assumption : v ∈ cs)
  cases v
  simp at hv ⊢
  omega

theorem tree_sign (T : Tree) : 0 ≤ T.run.data.S := T.run.good.sign

end TreePinning
