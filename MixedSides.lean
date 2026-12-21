import TerminalEnergy
import TwoAttachment

/-!
# Compression with component-dependent ratios

The graph construction of the terminal masses and the leading-coefficient
limit are in the paper. We check the replacement keeping all excess on
the edge between the two remaining poles, the unnormalized correction,
and the two successive sign tests.
-/

namespace MixedSides
open Lean.Grind Std TerminalEnergy

variable {R I : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A component touches a,b,c. For the mixed argument the edge left
outside the star must be ab. Its original coefficient is h. -/
theorem star_with_direct_edge (x y h d : R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 ≤ h) (hd : 0 < d)
    (hs : d^2+d*(x*y+x*h+y*h) ≤ x*y*h) :
    ∃ u A B C S : R, 0 < u ∧ u ≤ h ∧ S = 1+A+B+C ∧
      0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A*B = u*S ∧ A*C = x*S ∧ B*C = y*S ∧
      A*B*C = d*S^2 ∧
      u*x+u*y+x*y+d+(h-u)*(x+y) = h*x+h*y+x*y+d := by
  obtain ⟨u,hu,hle,he⟩ :=
    TwoAttachment.choose_weight h x y d hh hx hy hd (by grind only)
  let A := u*x/d
  let B := u*y/d
  let C := x*y/d
  let S := 1+A+B+C
  have ha : d*A = u*x := by
    have h : A*d=u*x := Field.div_mul_cancel (by grind)
    grind only
  have hb : d*B = u*y := by
    have h : B*d=u*y := Field.div_mul_cancel (by grind)
    grind only
  have hc : d*C = x*y := by
    have h : C*d=x*y := Field.div_mul_cancel (by grind)
    grind only
  have pos : ∀ z : R, 0 ≤ d*z → 0 ≤ z := by
    intro z hz
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_pos hd (show 0 < -z by grind)
    grind
  have h0 : 0 ≤ u := by grind
  have h1 := pos A (by rw [ha]; exact OrderedRing.mul_nonneg h0 hx)
  have h2 := pos B (by rw [hb]; exact OrderedRing.mul_nonneg h0 hy)
  have h3 := pos C (by rw [hc]; exact OrderedRing.mul_nonneg hx hy)
  exact ⟨u,A,B,C,S,hu,hle,rfl,h1,h2,h3,
    (TwoAttachment.realization h u x y d A B C S hd he ha hb hc rfl).2⟩

/-- At a vertex in a compressed component, t and 1−t are its two
attachment fractions. The sums can be flattened over all components. -/
def correction (vertices : List I) (t m gap : I → R) :=
  sum vertices (fun i => t i*(1-t i)*m i*gap i)

structure Admissible (vertices : List I) (t m gap : I → R) : Prop where
  ratios : ∀ i ∈ vertices, 0 ≤ t i ∧ t i ≤ 1
  masses : ∀ i ∈ vertices, 0 ≤ m i
  probes : ∀ i ∈ vertices, 0 < t i → t i < 1 → 0 < m i → 0 ≤ gap i

theorem correction_nonneg (vertices : List I) (t m gap : I → R)
    (h : Admissible vertices t m gap) : 0 ≤ correction vertices t m gap := by
  apply sum_nonneg
  intro i hi
  obtain ⟨ht,hu⟩ := h.ratios i hi
  have hm := h.masses i hi
  by_cases good : 0 < t i ∧ t i < 1 ∧ 0 < m i
  · exact OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ht (by grind)) hm)
      (h.probes i hi good.1 good.2.1 good.2.2)
  have zero : t i = 0 ∨ t i = 1 ∨ m i = 0 := by grind
  rcases zero with h0|h0|h0 <;> rw [h0] <;> grind

/-- The derivative in the original two-terminal test equals the
derivative after compression plus the sum of probe corrections.
Here h i = −Tᵢᵢ, base contains the unchanged terms, and A is the
discrete mass used in both normalizations. -/
theorem identity (vertices : List I) (m t h gap : I → R) (A base : R)
    (hg : ∀ i ∈ vertices, gap i = A^2*h i) :
    A^2*(base + sum vertices (fun i => t i*m i*h i)) =
    A^2*(base + sum vertices (fun i => (t i)^2*m i*h i)) +
      correction vertices t m gap := by
  have eq : A^2 * sum vertices (fun i => t i*m i*h i) =
      A^2 * sum vertices (fun i => (t i)^2*m i*h i) +
      correction vertices t m gap := by
    unfold correction
    rw [← sum_mul, ← sum_mul, ← sum_add]
    apply sum_congr
    intro i hi
    rw [hg i hi]
    grind only
  grind only

theorem compensation (vertices : List I) (m t h gap : I → R) (A B n u base : R)
    (hg : ∀ i ∈ vertices, gap i = A^2*h i)
    (matchGap : A*B-n*u = A^2*(base + sum vertices (fun i => t i*m i*h i)))
    (compressed : 0 ≤ base + sum vertices (fun i => (t i)^2*m i*h i)) :
    correction vertices t m gap ≤ A*B-n*u := by
  rw [matchGap, identity _ _ _ _ _ _ _ hg]
  have := OrderedRing.mul_nonneg (show 0 ≤ A^2 from OrderedRing.sq_nonneg) compressed
  grind

/-- At the second compression, a negative derivative would yield a
finite scale whose difference is negative. This is the polynomial
leading-term implication established in the paper. -/
theorem two_stages {J S : Type} (vertices : List I) (m t h gap : I → R)
    (A B n u base : R) (next : S → List J) (m' t' gap' : S → J → R)
    (value : S → R) (adm : Admissible vertices t m gap)
    (hg : ∀ i ∈ vertices, gap i = A^2*h i)
    (matchGap : A*B-n*u = A^2*(base + sum vertices (fun i => t i*m i*h i)))
    (adm' : ∀ s, Admissible (next s) (t' s) (m' s) (gap' s))
    (bound : ∀ s, correction (next s) (t' s) (m' s) (gap' s) ≤ value s)
    (leading : base + sum vertices (fun i => (t i)^2*m i*h i) < 0 →
      ∃ s, value s < 0) : n*u ≤ A*B := by
  have hc : 0 ≤ base + sum vertices (fun i => (t i)^2*m i*h i) := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨s,hs⟩ := leading (by grind)
    have := correction_nonneg _ _ _ _ (adm' s)
    have := bound s
    grind
  have := compensation vertices m t h gap A B n u base hg matchGap hc
  have := correction_nonneg _ _ _ _ adm
  grind

/-- Counting star centres and their auxiliary terminals. -/
theorem reduced_size (components : List I) (original replacement : I → Nat)
    (h : ∀ i ∈ components, 2 ≤ original i)
    (k : ∀ i ∈ components, replacement i ≤ 2) :
    (components.map replacement).sum ≤ (components.map original).sum := by
  induction components with
  | nil => simp
  | cons i rest ih =>
    have hi := h i (by simp)
    have ki := k i (by simp)
    have rel := ih (fun j hj => h j (by simp [hj])) (fun j hj => k j (by simp [hj]))
    simp only [List.map_cons,List.sum_cons]
    omega

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- The four choices are neither, left only, right only and both.
The first entries are masses with the second mark deleted and the
r-values are the corresponding logarithmic derivatives of those masses.
Here F(λ,0)=c₀+λ(cL+cR)+λ² c₂ with the two edge weights absorbed. -/
theorem joint_identity (c₀ cL cR c₂ r₀ rL rR r₂ : R) :
    (cL+cR+2*c₂)*(c₀*r₀+cL*rL+cR*rR+c₂*r₂) -
      (c₀+cL+cR+c₂)*(cL*rL+cR*rR+2*c₂*r₂) =
    c₀*cL*(r₀-rL)+c₀*cR*(r₀-rR)+2*c₀*c₂*(r₀-r₂) +
      cL*c₂*(rL-r₂)+cR*c₂*(rR-r₂) := by
  grind only

/-- Simultaneous rescaling of two probes is certified by the four
deletion and contraction tests. No ordering of rL and rR is needed. -/
theorem joint_sign (c₀ cL cR c₂ r₀ rL rR r₂ : R)
    (h₀ : 0 ≤ c₀) (hL : 0 ≤ cL) (hR : 0 ≤ cR) (h₂ : 0 ≤ c₂)
    (delL : rL ≤ r₀) (delR : rR ≤ r₀)
    (conL : r₂ ≤ rL) (conR : r₂ ≤ rR) :
    0 ≤ (cL+cR+2*c₂)*(c₀*r₀+cL*rL+cR*rR+c₂*r₂) -
      (c₀+cL+cR+c₂)*(cL*rL+cR*rR+2*c₂*r₂) := by
  rw [joint_identity]
  have a := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h₀ hL)
    (show 0 ≤ r₀-rL by grind)
  have b := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h₀ hR)
    (show 0 ≤ r₀-rR by grind)
  have c := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg h₀ h₂)
    (show 0 ≤ r₀-r₂ by grind)
  have d := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hL h₂)
    (show 0 ≤ rL-r₂ by grind)
  have e := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hR h₂)
    (show 0 ≤ rR-r₂ by grind)
  grind

end MixedSides
