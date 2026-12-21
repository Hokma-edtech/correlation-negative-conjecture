import ShiftIdentity

/-!
# Bounds on the shifted forest sums

The list entries are the two attachment totals on each exterior tree.
All coefficients of the shifted first row and of the second row are
nonnegative. At least one exterior forest must have positive weight.
-/
namespace ShiftWeights
open Lean.Grind Std ShiftIdentity

variable {K : Type} [CommRing K] [LE K] [LT K]
  [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

private theorem add_nn {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x+y := by
  grind

local macro "nn" : tactic =>
  `(tactic| (repeat' first
             | assumption
             | apply add_nn
             | apply OrderedRing.mul_nonneg
             | exact OrderedRing.ofNat_nonneg _))

/-- Bounds on one exterior partition, before the shift. -/
theorem initial (z : K) (l : List (Part K)) (hz : 0 ≤ z)
    (hp : ∀ i ∈ l, 0 ≤ i.y ∧ 0 ≤ i.m) :
    1 ≤ T l ∧ 0 ≤ D l ∧ D l ≤ total l*T l ∧
    0 ≤ A 1 z l ∧ A 1 z l + D l ≤ (1+total l+z)*T l := by
  induction l with
  | nil => simp only [T,D,total,A]; grind
  | cons i l ih =>
    obtain ⟨hy,hm⟩ := hp i List.mem_cons_self
    obtain ⟨ht,hd,hdt,ha,had⟩ :=
      ih (fun j hj => hp j (List.mem_cons_of_mem i hj))
    have ht0 : 0 ≤ T l := by grind
    have hv : 0 ≤ 1+i.m+i.y := by nn
    simp only [T,D,total,A]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : 0 ≤ (i.m+i.y)*T l := by nn
      grind
    · nn
    · have he : 0 ≤ total l*T l-D l := by grind
      have : 0 ≤ (1+i.m+i.y)*(total l*T l-D l)+i.y*(i.m+i.y)*T l := by nn
      grind
    · have : 0 ≤ (1+i.m+i.y)*A 1 z l+i.m*i.y*T l := by nn
      grind
    · have he : 0 ≤ (1+total l+z)*T l-(A 1 z l+D l) := by grind
      have : 0 ≤ (1+i.m+i.y)*((1+total l+z)*T l-(A 1 z l+D l))+
        i.y*i.y*T l := by nn
      grind

/-- The two-centre sum dominates the merged star. Its derivative in
the first row is bounded by the sum times the total added activity. -/
theorem shifted_partition (s h : K) (l : List (Part K)) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hp : ∀ i ∈ l, 0 ≤ i.y ∧ s*i.y ≤ i.m) :
    T l ≤ A (1+s) h l ∧ 0 ≤ B (1+s) h l ∧
    B (1+s) h l ≤ total l*A (1+s) h l := by
  induction l with
  | nil => simp only [T,A,B,total]; grind
  | cons i l ih =>
    obtain ⟨hy,hm⟩ := hp i List.mem_cons_self
    have ht : ∀ j ∈ l, 0 ≤ j.y ∧ s*j.y ≤ j.m :=
      fun j hj => hp j (List.mem_cons_of_mem i hj)
    obtain ⟨ha,hb,hba⟩ := ih ht
    obtain ⟨ht1,hd,hdt,_,_⟩ := initial h l hh (by
      intro j hj
      obtain ⟨h1,h2⟩ := ht j hj
      have := OrderedRing.mul_nonneg hs h1
      exact ⟨h1, by grind⟩)
    have ht0 : 0 ≤ T l := by grind
    have ha0 : 0 ≤ A (1+s) h l := by grind
    have hgap : 0 ≤ A (1+s) h l-T l := by grind
    have hx : 0 ≤ i.m+(1-(1+s))*i.y := by grind
    have hi : 0 ≤ i.m := by have := OrderedRing.mul_nonneg hs hy; grind
    have hv : 0 ≤ 1+i.m+i.y := by nn
    have hw : 0 ≤ (1+s)*i.y := by nn
    simp only [T,A,B,total]
    refine ⟨?_, ?_, ?_⟩
    · have : 0 ≤ (1+i.m+i.y)*(A (1+s) h l-T l)+
        (i.m+(1-(1+s))*i.y)*((1+s)*i.y)*T l := by nn
      grind
    · nn
    · have he : 0 ≤ total l*T l-D l := by grind
      have hf : 0 ≤ total l*A (1+s) h l-B (1+s) h l := by grind
      have : 0 ≤ (1+i.m+i.y)*(total l*A (1+s) h l-B (1+s) h l)+
          (i.m+(1-(1+s))*i.y)*((1+s)*i.y)*(total l*T l-D l)+
          i.y*((i.m+(1-(1+s))*i.y)*A (1+s) h l+
            ((1+s)*i.y)*(A (1+s) h l-T l)+
            (i.m+(1-(1+s))*i.y)*((1+s)*i.y)*T l) := by nn
      grind

private theorem summed (s z h y : K) (L : List (K × List (Part K)))
    (hs : 0 ≤ s) (hz : 0 ≤ z) (hh : 0 ≤ h)
    (hp : ∀ a ∈ L, 0 ≤ a.1 ∧ total a.2 = y ∧
      ∀ i ∈ a.2, 0 ≤ i.y ∧ s*i.y ≤ i.m) :
    0 ≤ mass (A 1 z) L ∧ 0 ≤ mass T L ∧ 0 ≤ mass D L ∧
    mass (A 1 z) L+mass D L ≤ (1+y+z)*mass T L ∧
    mass T L ≤ mass (A (1+s) h) L ∧ 0 ≤ mass (B (1+s) h) L ∧
    mass (B (1+s) h) L ≤ y*mass (A (1+s) h) L ∧
    ((∃ a ∈ L, 0 < a.1) → 0 < mass T L) := by
  induction L with
  | nil => simp only [mass,List.not_mem_nil]; grind
  | cons a L ih =>
    obtain ⟨w,l⟩ := a
    obtain ⟨hw,hy,hp'⟩ := hp (w,l) List.mem_cons_self
    change 0 ≤ w at hw
    change total l = y at hy
    obtain ⟨ht1,hd,_,hm,hmd⟩ := initial z l hz (by
      intro j hj
      obtain ⟨h1,h2⟩ := hp' j hj
      have := OrderedRing.mul_nonneg hs h1
      exact ⟨h1, by grind⟩)
    obtain ⟨htv,hq,hqv⟩ := shifted_partition s h l hs hh hp'
    rw [hy] at hmd hqv
    obtain ⟨hM,hU,hD,hMD,hUV,hQ,hQV,hpos⟩ :=
      ih (fun j hj => hp j (List.mem_cons_of_mem (w,l) hj))
    have ht : 0 ≤ T l := by grind
    simp only [mass]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · nn
    · nn
    · nn
    · have := OrderedRing.mul_nonneg hw
        (show 0 ≤ (1+y+z)*T l-(A 1 z l+D l) by grind)
      grind
    · have := OrderedRing.mul_nonneg hw
        (show 0 ≤ A (1+s) h l-T l by grind)
      grind
    · nn
    · have := OrderedRing.mul_nonneg hw
        (show 0 ≤ y*A (1+s) h l-B (1+s) h l by grind)
      grind
    · rintro ⟨a,ha,ha'⟩
      rcases List.mem_cons.mp ha with he | hin
      · subst a
        have := OrderedRing.mul_pos (show 0 < w from ha') (show 0 < T l by grind)
        grind
      · have := hpos ⟨a,hin,ha'⟩
        have := OrderedRing.mul_nonneg hw ht
        grind

/-- Weighted forest bounds used by the determinant comparison.
The positive witness can be the empty exterior forest. -/
theorem bounds (s z h y : K) (L : List (K × List (ShiftIdentity.Part K)))
    (hs : 0 ≤ s) (hz : 0 ≤ z) (hh : 0 ≤ h)
    (hp : ∀ a ∈ L, 0 ≤ a.1 ∧ ShiftIdentity.total a.2 = y ∧
      ∀ i ∈ a.2, 0 ≤ i.y ∧ s*i.y ≤ i.m)
    (hw : ∃ a ∈ L, 0 < a.1) :
    let M := mass (A 1 z) L
    let U := mass T L
    let d := mass D L
    let V := mass (A (1+s) h) L
    let Q := mass (B (1+s) h) L
    0 ≤ M ∧ 0 < U ∧ 0 ≤ d ∧ M+d ≤ (1+y+z)*U ∧
      0 < V ∧ 0 ≤ Q ∧ Q ≤ y*V := by
  obtain ⟨hM,_,hd,hMd,hUV,hQ,hQV,hpos⟩ := summed s z h y L hs hz hh hp
  have hU := hpos hw
  have hV : 0 < mass (A (1+s) h) L := by grind
  exact ⟨hM,hU,hd,hMd,hV,hQ,hQV⟩

end ShiftWeights
