import IntegerCriterion

/-!
# The six faces of a minimal failure

The background graph and both marks may change when selecting a smaller
failure. Contraction is a partial operation: contracting a loop contributes
zero. The proof works directly with the forest evaluator.
-/

namespace ForestMixture
open ForestReduction
namespace Faces
variable {V : Type} [DecidableEq V]

/-- Two labellings determine the same partition. -/
def Same (c d : V → V) := ∀ x y, c x = c y ↔ d x = d y

def Invariant (F : (V → V) → Nat) := ∀ c d, Same c d → F c = F d

def cut (g : Edge V) (F : (V → V) → Nat) (c : V → V) :=
  if c g.a = c g.b then 0 else F (merge c g)

theorem merge_eq (c : V → V) (g : Edge V) (x y : V) :
    merge c g x = merge c g y ↔ c x = c y ∨
      (c x = c g.a ∧ c y = c g.b) ∨ (c x = c g.b ∧ c y = c g.a) := by
  unfold merge
  split <;> split <;> grind

theorem merge_same (c d : V → V) (h : Same c d) (g : Edge V) :
    Same (merge c g) (merge d g) := by
  intro x y
  unfold Same at h
  simp only [merge_eq,h]

theorem cut_invariant (g : Edge V) {F : (V → V) → Nat} (hF : Invariant F) :
    Invariant (cut g F) := by
  intro c d h
  unfold cut
  by_cases hc : c g.a = c g.b
  · simp only [ite_eq_left hc, ite_eq_left ((h _ _).mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt (h _ _).mpr hc)]
    exact hF _ _ (merge_same c d h g)

private theorem swap_aux (c d : V → V) (g h : Edge V)
    (hle : ∀ x y, c x = c y → d x = d y)
    (hg : d g.a = d g.b) (hh : d h.a = d h.b)
    (x y : V) (hx : merge (merge c g) h x = merge (merge c g) h y) :
    d x = d y := by
  have lift : ∀ a b, merge c g a = merge c g b → d a = d b := by
    intro a b
    rw [merge_eq]
    rintro (u|⟨u,v⟩|⟨u,v⟩)
    · exact hle _ _ u
    · exact (hle _ _ u).trans (hg.trans (hle _ _ v).symm)
    · exact (hle _ _ u).trans (hg.symm.trans (hle _ _ v).symm)
  rw [merge_eq] at hx
  rcases hx with u|⟨u,v⟩|⟨u,v⟩
  · exact lift _ _ u
  · exact (lift _ _ u).trans (hh.trans (lift _ _ v).symm)
  · exact (lift _ _ u).trans (hh.symm.trans (lift _ _ v).symm)

private theorem swap_le (c : V → V) (g h : Edge V) (x y : V) :
    merge (merge c g) h x = merge (merge c g) h y →
      merge (merge c h) g x = merge (merge c h) g y := by
  apply swap_aux
  · intro u v h
    exact (merge_eq ..).mpr (Or.inl ((merge_eq ..).mpr (Or.inl h)))
  · exact (merge_eq ..).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  · exact (merge_eq ..).mpr (Or.inl (by simp [merge]))

theorem cut_comm (e g : Edge V) {F : (V → V) → Nat} (hF : Invariant F) (c : V → V) :
    cut e (cut g F) c = cut g (cut e F) c := by
  have hc : Same (merge (merge c e) g) (merge (merge c g) e) :=
    fun x y => ⟨swap_le c e g x y, swap_le c g e x y⟩
  have h := hF _ _ hc
  unfold cut
  simp only [merge_eq]
  split <;> split <;> try split <;> try split
  all_goals grind

/-- Background partition function for initial labels c. -/
def W : List (Edge V) → (V → V) → Nat
  | [], _ => 1
  | g :: L, c => W L c + g.w * cut g (W L) c

theorem W_invariant (L : List (Edge V)) : Invariant (W L) := by
  induction L with
  | nil => intro c d _; rfl
  | cons g L ih =>
    intro c d h
    rw [W,W,ih c d h, cut_invariant g ih c d h]

theorem W_pos (L : List (Edge V)) (c : V → V) : 0 < W L c := by
  induction L with
  | nil => exact Nat.zero_lt_one
  | cons g L ih => rw [W]; omega

theorem cut_step (e g : Edge V) (F : (V → V) → Nat) (hF : Invariant F) (c : V → V) :
    cut e (fun d => F d + g.w * cut g F d) c =
      cut e F c + g.w * cut g (cut e F) c := by
  rw [← cut_comm e g hF]
  unfold cut
  split <;> simp_all

private theorem terminal_eq (e f : Edge V) (c : V → V) :
    terminal e f c =
    let s : State V := ⟨c,[],1⟩
    ⟨1, if apart e s then 1 else 0, if apart f s then 1 else 0,
      if joint e f s then 1 else 0⟩ := rfl

private theorem first_counts (e f : Edge V) (c : V → V) :
    terminal e f c =
      ⟨W [] c, cut e (W []) c, cut f (W []) c, cut e (cut f (W [])) c⟩ := by
  simp only [terminal_eq, cut, W, apart, joint, crossed,merge_eq, Bool.and_eq_true,
      Bool.not_eq_true', bne_iff_ne]
  grind

theorem evaluated (e f : Edge V) (L : List (Edge V)) (c : V → V) :
    evaluate e f (L.map ordinary) c =
      ⟨W L c, cut e (W L) c, cut f (W L) c, cut e (cut f (W L)) c⟩ := by
  induction L generalizing c with
  | nil => exact first_counts e f c
  | cons g L ih =>
    have h : W (g::L) = fun d => W L d + g.w * cut g (W L) d := rfl
    have hh : cut f (W (g::L)) = fun d =>
        cut f (W L) d + g.w * cut g (cut f (W L)) d :=
      funext (cut_step f g _ (W_invariant L))
    rw [List.map_cons, evaluate, ih, ih, hh, h,
      cut_step e g _ (W_invariant L),
      cut_step e g _ (cut_invariant f (W_invariant L))]
    by_cases hc : c g.a = c g.b <;>
      simp only [ordinary,Step.edge, hc, ite_true, ite_false, Masses.mix,Masses.zero,
        Nat.one_mul, Nat.mul_zero,Nat.add_zero,cut]
    all_goals rfl


def pair (F : (V → V) → Nat) (e f : Edge V) (c : V → V) : Masses :=
  ⟨F c, cut e F c, cut f F c, cut e (cut f F) c⟩

theorem contract_pair (F : (V → V) → Nat) (hF : Invariant F)
    (e f g : Edge V) (c : V → V) :
    pair (cut g F) e f c =
    if c g.a = c g.b then Masses.zero else pair F e f (merge c g) := by
  unfold pair
  have hfg : cut f (cut g F) = cut g (cut f F) := funext (cut_comm f g hF)
  rw [hfg,cut_comm e g hF,cut_comm e g (cut_invariant f hF)]
  by_cases hg : c g.a = c g.b
  · simp only [cut,ite_eq_left hg,Masses.zero]
  · simp only [cut,ite_eq_right hg]

/-- Nonnegative signs after deleting either mark and after forcing either mark. -/
def Sides (X Y : Masses) : Prop :=
  X.n*Y.A ≤ X.A*Y.n ∧ X.n*Y.B ≤ X.B*Y.n ∧
  X.A*Y.u ≤ X.u*Y.A ∧ X.B*Y.u ≤ X.u*Y.B

/-- All four side tests are strict. -/
def Strict (X Y : Masses) : Prop :=
  X.n*Y.A < X.A*Y.n ∧ X.n*Y.B < X.B*Y.n ∧
  X.A*Y.u < X.u*Y.A ∧ X.B*Y.u < X.u*Y.B

def Good (F : (V → V) → Nat) := ∀ (e f : Edge V) (d : V → V), 0 ≤ (pair F e f d).delta

theorem Good.cut (F : (V → V) → Nat) (hF : Invariant F)
    (h : Good F) (g : Edge V) : Good (cut g F) := by
  intro e f c
  rw [contract_pair F hF]
  split
  · decide
  · exact h _ _ _

theorem Sides_of_good (F : (V → V) → Nat) (hF : Invariant F) (h : Good F)
    (e f g : Edge V) (c : V → V) :
    Sides (pair F e f c) (pair (cut g F) e f c) := by
  have eg := (Masses.delta_nonneg _).mp (h e g c)
  have fg := (Masses.delta_nonneg _).mp (h f g c)
  have eg' := (Masses.delta_nonneg _).mp (h.cut F hF f e g c)
  have fg' := (Masses.delta_nonneg _).mp (h.cut F hF e f g c)
  simp only [pair] at eg fg eg' fg'
  rw [cut_comm e g (cut_invariant f hF)] at eg'
  rw [cut_comm f e hF,cut_comm f g (cut_invariant e hF),
      show cut f (cut e F) = cut e (cut f F) from funext (cut_comm f e hF)] at fg'
  unfold Sides pair
  simp only
  rw [show cut f (cut g F) = cut g (cut f F) from funext (cut_comm f g hF),
      cut_comm e g hF,cut_comm e g (cut_invariant f hF)]
  rw [cut_comm e g hF] at eg
  rw [cut_comm f g hF] at fg
  exact ⟨by simpa only [Nat.mul_comm] using eg, by simpa only [Nat.mul_comm] using fg,
    by simpa only [Nat.mul_comm] using fg', by simpa only [Nat.mul_comm] using eg'⟩

/-- Strict positivity in both deletion faces is forced even for abstract
tables with positive total masses, all face signs and negative middle term. -/
theorem strict_delete {X Y : Masses} (h : Sides X Y) (ha : 0 ≤ X.delta)
    (hc : 0 ≤ Y.delta) (hb : X.middle Y < 0) (hn : 0 < X.n) (hn' : 0 < Y.n) :
    X.n*Y.A < X.A*Y.n ∧ X.n*Y.B < X.B*Y.n := by
  have h1 := Int.mul_nonneg ha (Int.sq_nonneg (Y.n : Int))
  have h2 := Int.mul_nonneg hc (Int.sq_nonneg (X.n : Int))
  have h3 := Int.mul_neg_of_neg_of_pos hb (Int.mul_pos (show (0 : Int) < X.n by omega)
    (show (0 : Int) < Y.n by omega))
  have pos : 0 < ((X.A : Int)*Y.n - X.n*Y.A)*((X.B : Int)*Y.n - X.n*Y.B) := by
    have id : ((X.A : Int)*Y.n - X.n*Y.A)*((X.B : Int)*Y.n - X.n*Y.B) =
        X.delta*(Y.n : Int)^2+Y.delta*(X.n : Int)^2-X.middle Y*((X.n : Int)*Y.n) := by
      unfold Masses.delta Masses.middle
      grind only
    rw [id]
    omega
  obtain ⟨l,r,_⟩ := h
  constructor
  · apply Nat.lt_of_le_of_ne l
    intro eq
    have eq' : (X.A : Int)*Y.n - X.n*Y.A = 0 := by
      rw [← Int.natCast_mul, ← Int.natCast_mul, eq, Int.sub_self]
    rw [eq', Int.zero_mul] at pos
    omega
  · apply Nat.lt_of_le_of_ne r
    intro eq
    have eq' : (X.B : Int)*Y.n - X.n*Y.B = 0 := by
      rw [← Int.natCast_mul, ← Int.natCast_mul, eq, Int.sub_self]
    rw [eq', Int.mul_zero] at pos
    omega

theorem strict_contract {X Y : Masses} (h : Sides X Y) (ha : 0 ≤ X.delta)
    (hc : 0 ≤ Y.delta) (hb : X.middle Y < 0) (hn : 0 < X.n) (hn' : 0 < Y.n)
    (hA : 0 < Y.A) (hB : 0 < Y.B) : Strict X Y := by
  obtain ⟨l,r⟩ := strict_delete h ha hc hb hn hn'
  obtain ⟨_,_,s,t⟩ := h
  refine ⟨l,r,?_⟩
  by_cases hu : 0 < Y.u
  · have hx : 0 < X.u := by
      have hp := Nat.lt_of_lt_of_le (Nat.mul_pos
        (Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) l)) hu) s
      exact Nat.pos_of_mul_pos_right hp
    let X' : Masses := ⟨X.u,X.A,X.B,X.n⟩
    let Y' : Masses := ⟨Y.u,Y.A,Y.B,Y.n⟩
    have h' : Sides Y' X' :=
      ⟨by simpa [X',Y',Nat.mul_comm] using s,by simpa [X',Y',Nat.mul_comm] using t,
       by simpa [X',Y',Nat.mul_comm] using (Nat.le_of_lt l),by simpa [X',Y',Nat.mul_comm] using (Nat.le_of_lt r)⟩
    have ca : Y'.delta = Y.delta := by simp [Masses.delta,Y',Int.mul_comm]
    have cb : X'.delta = X.delta := by simp [Masses.delta,X',Int.mul_comm]
    have cc : Y'.middle X' = X.middle Y := by
      simp only [Masses.middle,X',Y']
      grind only
    have good := strict_delete h' (ca.symm ▸ hc) (cb.symm ▸ ha) (cc.symm ▸ hb) hu hx
    simpa [X',Y',Nat.mul_comm] using good
  · have hy : Y.u = 0 := by omega
    have hx : 0 < X.u := by
      apply Classical.byContradiction
      intro hnot
      have hz : X.u = 0 := by omega
      simp only [Masses.middle, hz,hy, Int.natCast_zero, Int.mul_zero, Int.sub_zero] at hb
      exact (Int.not_lt.mpr (Int.add_nonneg
        (Int.mul_nonneg (Int.natCast_nonneg X.A) (Int.natCast_nonneg Y.B))
        (Int.mul_nonneg (Int.natCast_nonneg Y.A) (Int.natCast_nonneg X.B)))) hb
    rw [hy, Nat.mul_zero, Nat.mul_zero]
    exact ⟨Nat.mul_pos hx hA, Nat.mul_pos hx hB⟩

/-- A vanishing conditional single mass forces the two probe edges to be
parallel, hence a zero middle coefficient. -/
private theorem parallel {F : (V → V) → Nat} (hF : Invariant F)
    (hp : ∀ c, 0 < F c) (e g : Edge V) (c : V → V)
    (_hg : c g.a ≠ c g.b) (he : 0 < cut e F c)
    (hz : cut e F (merge c g) = 0) :
    cut e F c = F (merge c g) ∧
    ∀ f, cut e (cut f F) c = cut f F (merge c g) := by
  have eok : c e.a ≠ c e.b := by
    intro bad
    rw [cut,ite_eq_left bad] at he
    omega
  have same : merge c g e.a = merge c g e.b := by
    by_cases h : merge c g e.a = merge c g e.b
    · exact h
    · rw [cut,ite_eq_right h] at hz
      exact False.elim ((Nat.ne_of_gt (hp _)) hz)
  have hc : Same (merge c e) (merge c g) := by
    rw [merge_eq] at same
    intro x y
    rw [merge_eq,merge_eq]
    grind
  rw [cut,ite_eq_right eok]
  refine ⟨hF _ _ hc,?_⟩
  intro f
  rw [cut,ite_eq_right eok]
  exact cut_invariant f hF _ _ hc

theorem strict_faces (L : List (Edge V)) (e f g : Edge V) (c : V → V)
    (good : Good (W L)) (hg : c g.a ≠ c g.b)
    (bad : (pair (W L) e f c).middle (pair (W L) e f (merge c g)) < 0) :
    Strict (pair (W L) e f c) (pair (W L) e f (merge c g)) := by
  have hF := W_invariant L
  have side := Sides_of_good _ hF good e f g c
  rw [contract_pair _ hF,ite_eq_right hg] at side
  have ha := good e f c
  have hc := good e f (merge c g)
  have hn := W_pos L c
  have hn' := W_pos L (merge c g)
  obtain ⟨l,r⟩ := strict_delete side ha hc bad hn hn'
  apply strict_contract side ha hc bad hn hn'
  · change 0 < cut e (W L) (merge c g)
    refine Nat.pos_of_ne_zero (fun hz => ?_)
    have he := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) l)
    obtain ⟨eq1,eq2⟩ := parallel hF (W_pos L) e g c hg he hz
    have hy : cut e (cut f (W L)) (merge c g) = 0 := by
      unfold cut at hz ⊢
      split at hz
      · rename_i hh
        rw [ite_eq_left hh]
      · exact False.elim ((Nat.ne_of_gt (W_pos L _)) hz)
    simp only [Masses.middle,pair,eq1,eq2 f,hz,hy] at bad
    grind
  · change 0 < cut f (W L) (merge c g)
    refine Nat.pos_of_ne_zero (fun hz => ?_)
    have hf := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) r)
    obtain ⟨eq1,eq2⟩ := parallel hF (W_pos L) f g c hg hf hz
    have hy : cut f (cut e (W L)) (merge c g) = 0 := by
      unfold cut at hz ⊢
      split at hz
      · rename_i hh
        rw [ite_eq_left hh]
      · exact False.elim ((Nat.ne_of_gt (W_pos L _)) hz)
    simp only [Masses.middle,pair,cut_comm e f hF,eq1,eq2 e,hz,hy] at bad
    grind

theorem step (L : List (Edge V)) (e f g : Edge V) (c : V → V)
    (good : Good (W L)) (bad : (pair (W (g::L)) e f c).delta < 0) :
    c g.a ≠ c g.b ∧ 0 < g.w ∧
    let X := pair (W L) e f c
    let Y := pair (W L) e f (merge c g)
    Obstruction X Y ∧ Strict X Y ∧ (X.mix Y 1 g.w).delta < 0 := by
  let X := pair (W L) e f c
  let Y := pair (W L) e f (merge c g)
  have hx := good e f c
  have hy := good e f (merge c g)
  have hcg : (X.mix (if c g.a = c g.b then Masses.zero else Y) 1 g.w).delta < 0 := by
    have b : (evaluate e f ((g::L).map ordinary) c).delta < 0 := by
      rw [evaluated]
      exact bad
    rw [List.map_cons,evaluate,evaluated,evaluated] at b
    exact b
  have hg : c g.a ≠ c g.b := by
    intro loop
    rw [ite_eq_left loop] at hcg
    exact (Int.not_lt.mpr ((Masses.mix_iff X Masses.zero).mpr
      ⟨hx,by decide,Or.inl (by simp [Masses.middle,Masses.zero])⟩ 1 g.w)) hcg
  rw [ite_eq_right hg] at hcg
  have hw : 0 < g.w := by
    refine Nat.pos_of_ne_zero (fun hz => ?_)
    rw [hz,Masses.expand] at hcg
    have z : X.delta < 0 := by simpa [form] using hcg
    exact (Int.not_lt.mpr hx) z
  have no : ¬ X.Mixed Y := fun hm =>
    (Int.not_lt.mpr ((Masses.mix_iff X Y).mpr ⟨hx,hy,hm⟩ 1 g.w)) hcg
  have hm : X.middle Y < 0 := Int.not_le.mp (fun h => no (Or.inl h))
  exact ⟨hg,hw,⟨hx,hy,hm, Int.not_le.mp (fun h => no (Or.inr h))⟩,
    strict_faces L e f g c good hg hm, hcg⟩

theorem base : Good (W ([] : List (Edge V))) := by
  intro e f c
  have he : terminal e f c = pair (W []) e f c := first_counts _ _ _
  rw [← he,Masses.delta_nonneg]
  rw [terminal_eq]
  simp only [joint,Bool.and_eq_true]
  grind

theorem minimal (L : List (Edge V)) (bad : ¬Good (W L)) :
    ∃ (H : List (Edge V)) (e f g : Edge V) (c : V → V),
      H.length < L.length ∧ c g.a ≠ c g.b ∧ 0 < g.w ∧
      let X := pair (W H) e f c
      let Y := pair (W H) e f (merge c g)
      Obstruction X Y ∧ Strict X Y ∧ (X.mix Y 1 g.w).delta < 0 := by
  induction L with
  | nil => exact False.elim (bad base)
  | cons g L ih =>
    by_cases h : Good (W L)
    · unfold Good at bad
      simp only [Classical.not_forall] at bad
      obtain ⟨e,f,c,b⟩ := bad
      exact ⟨L,e,f,g,c,Nat.lt_succ_self _,step L e f g c h (Int.not_le.mp b)⟩
    · obtain ⟨H,e,f,t,c,hs,rest⟩ := ih h
      exact ⟨H,e,f,t,c,Nat.lt_succ_of_lt hs,rest⟩

theorem pair_eq (e f : Edge V) (L : List (Edge V)) (c : V → V) :
    pair (W L) e f c = counts (relabel c e) (relabel c f) (L.reverse.map (relabel c)) := by
  rw [← evaluate_ordinary_relabel,evaluated]
  rfl

end Faces

open Faces
variable {V : Type} [DecidableEq V]

/-- A failed integer-weight instance yields two genuine graph tables
on a smaller background. The four other faces of the table are strict.
The same conclusion includes an integer witness weight for the failure. -/
theorem six_face_obstruction (e f : Edge V) (G : List (Edge V))
    (he : 0 < e.w) (hf : 0 < f.w) (bad : ¬ Negative e f G) :
    ∃ (H : List (Edge V)) (u v g : Edge V),
      H.length < G.length ∧ g.a ≠ g.b ∧ 0 < g.w ∧
      let X := counts u v H
      let Y := contracted u v g H
      Obstruction X Y ∧ Strict X Y ∧ (X.mix Y 1 g.w).delta < 0 := by
  have hbad : ¬Good (W G.reverse) := by
    intro h
    apply bad
    rw [negative_iff_evaluate _ _ _ he hf, evaluated]
    exact h e f id
  obtain ⟨H,u,v,g,c,hs,hg,hw,hobs⟩ := minimal G.reverse hbad
  refine ⟨H.reverse.map (relabel c),relabel c u,relabel c v,relabel c g,
    by simpa using hs,hg,hw,?_⟩
  simp only [pair_eq] at hobs
  unfold contracted
  simp only [List.map_map]
  exact hobs

namespace Faces

/-- Tables obtained by interchanging the role of the third edge and
the second mark, or of the third edge and the first mark. -/
def eg₀ (X Y : Masses) : Masses := ⟨X.n,X.A,Y.n,Y.A⟩
def eg₁ (X Y : Masses) : Masses := ⟨X.B,X.u,Y.B,Y.u⟩
def fg₀ (X Y : Masses) : Masses := ⟨X.n,X.B,Y.n,Y.B⟩
def fg₁ (X Y : Masses) : Masses := ⟨X.A,X.u,Y.A,Y.u⟩

private theorem rectangle {n N a A B u : Nat} (hx : n*A < a*N)
    (hy : u*N ≤ A*B) (hb : 0 < B) : n*u < a*B := by
  apply Nat.lt_of_mul_lt_mul_right (a := N)
  calc
    n*u*N = n*(u*N) := Nat.mul_assoc ..
    _ ≤ n*(A*B) := Nat.mul_le_mul_left _ hy
    _ = n*A*B := (Nat.mul_assoc ..).symm
    _ < a*N*B := Nat.mul_lt_mul_of_pos_right hx hb
    _ = a*B*N := by rw [Nat.mul_assoc, Nat.mul_comm N B, ← Nat.mul_assoc]

/-- Under the strict side tests, each of the other two middle coefficients
exceeds the negative of the original middle coefficient. -/
theorem strict_middles {X Y : Masses} (strict : Strict X Y) (hc : 0 ≤ Y.delta) :
    -(X.middle Y) < (eg₀ X Y).middle (eg₁ X Y) ∧
    -(X.middle Y) < (fg₀ X Y).middle (fg₁ X Y) := by
  obtain ⟨e,f,e',f'⟩ := strict
  have ha := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) e')
  have hb := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) f')
  rw [Masses.delta_nonneg] at hc
  have h1 := rectangle e hc hb
  rw [Nat.mul_comm Y.A Y.B] at hc
  have h2 := rectangle f hc ha
  rw [← Int.ofNat_lt, Int.natCast_mul, Int.natCast_mul] at h1 h2
  simp only [eg₀,eg₁,fg₀,fg₁,Masses.middle]
  grind only

end Faces

/-- It suffices to control the discriminant for smaller ordinary graph pairs
with the four strict side signs. All edge weights remain integral. -/
theorem negative_of_strict_tests (e f : Edge V) (G : List (Edge V))
    (test : ∀ (H : List (Edge V)) (u v g : Edge V),
      H.length < G.length → g.a ≠ g.b → 0 < g.w →
      let X := counts u v H
      let Y := contracted u v g H
      0 ≤ X.delta → 0 ≤ Y.delta → Strict X Y → X.middle Y < 0 →
      X.middle Y * X.middle Y ≤ 4*X.delta*Y.delta) :
    Negative e f G := by
  by_cases h : e.w = 0 ∨ f.w = 0
  · unfold Negative
    change mass (extensions e f (forests G)) _ * total (extensions e f (forests G)) ≤
      mass (extensions e f (forests G)) _ * mass (extensions e f (forests G)) _
    rw [(deletion_counts e f (forests G)).2.2.2]
    rcases h with h | h <;> simp [h]
  apply Classical.byContradiction
  intro bad
  obtain ⟨H,u,v,g,hs,hg,hw,⟨ha,hc,hb,hdisc⟩,strict,_⟩ :=
    six_face_obstruction e f G (by omega) (by omega) bad
  exact (Int.not_le.mpr hdisc) (test H u v g hs hg hw ha hc strict hb)

end ForestMixture
