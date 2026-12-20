import ForestReduction

/-!
# A discriminant criterion for edge mixtures of weighted forests

`all_nonnegative_iff_mixed` is an exact reduction of the universal
four-terminal inequality on the homogeneous edge model. Neither endpoint
inequality is assumed in the global discriminant condition.
`negative_of_mixed` recovers the statement for ordinary graphs in
`ForestReduction` from this one condition. This file proves the reduction,
leaving the graph-specific discriminant inequality open.
-/

namespace ForestMixture

open ForestReduction

/-- A nonnegative mixed coefficient is sufficient. Only a negative
coefficient needs a bound on its magnitude. -/
def Disc (a b c : Int) : Prop := 0 ≤ b ∨ b*b ≤ 4*a*c

def form (a b c p q : Int) := a*p*p + b*p*q + c*q*q

private theorem form_nonneg {a b c : Int} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd : Disc a b c) (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ form a b c p q := by
  unfold form
  rcases hd with hb | hb
  · exact Int.add_nonneg
      (Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg ha hp) hp)
        (Int.mul_nonneg (Int.mul_nonneg hb hp) hq))
      (Int.mul_nonneg (Int.mul_nonneg hc hq) hq)
  · by_cases hz : a = 0
    · subst a
      have hz' := Int.sq_nonneg b
      simp [Int.pow_succ] at hb hz'
      have hb' : b = 0 := by
        have hm : b*b = 0 := by omega
        exact (Int.mul_eq_zero.mp hm).elim id id
      subst b
      simpa using Int.mul_nonneg (Int.mul_nonneg hc hq) hq
    · have hpos : 0 < 4*a := by omega
      apply Int.le_of_mul_le_mul_left _ hpos
      have h₁ := Int.sq_nonneg (2*a*p + b*q)
      have h₂ := Int.mul_nonneg (show 0 ≤ 4*a*c - b*b by omega) (Int.sq_nonneg q)
      calc
        4*a*0 = 0 := by simp
        _ ≤ (2*a*p + b*q)^2 + (4*a*c-b*b)*q^2 := Int.add_nonneg h₁ h₂
        _ = 4*a*(a*p*p + b*p*q + c*q*q) := by grind

private theorem disc_of_form {a b c : Int}
    (h : ∀ p q : Int, 0 ≤ p → 0 ≤ q → 0 ≤ form a b c p q) :
    0 ≤ a ∧ 0 ≤ c ∧ Disc a b c := by
  have ha : 0 ≤ a := by simpa [form] using h 1 0 (by decide) (by decide)
  have hc : 0 ≤ c := by simpa [form] using h 0 1 (by decide) (by decide)
  refine ⟨ha,hc,?_⟩
  by_cases hb : 0 ≤ b
  · exact Or.inl hb
  right
  by_cases hz : a = 0
  · subst a
    have hh := h (c+1) 1 (by omega) (by decide)
    simp [form] at hh
    have hh' := Int.mul_le_mul_of_nonneg_right (show b ≤ -1 by omega)
      (show 0 ≤ c+1 by omega)
    omega
  · have hh := h (-b) (2*a) (by omega) (by omega)
    have hf : form a b c (-b) (2*a) = a*(4*a*c - b*b) := by unfold form; grind
    rw [hf] at hh
    have hm : a*0 ≤ a*(4*a*c - b*b) := by simpa using hh
    have hu := Int.le_of_mul_le_mul_left hm (by omega)
    omega

/-- Nonnegative integer pairs suffice to test the whole positive quadrant.
The witness for the converse has integral coordinates. -/
theorem form_iff (a b c : Int) :
    (∀ p q : Nat, 0 ≤ form a b c p q) ↔ 0 ≤ a ∧ 0 ≤ c ∧ Disc a b c := by
  constructor
  · intro h
    apply disc_of_form
    intro p q hp hq
    simpa only [Int.toNat_of_nonneg hp, Int.toNat_of_nonneg hq] using h p.toNat q.toNat
  · rintro ⟨ha,hc,hd⟩ p q
    exact form_nonneg ha hc hd _ _ (Int.natCast_nonneg p) (Int.natCast_nonneg q)

/-- The total mass and the masses admitting each marked edge or both. -/
structure Masses where
  n : Nat
  A : Nat
  B : Nat
  u : Nat
  deriving DecidableEq

namespace Masses

def zero : Masses := ⟨0,0,0,0⟩

def mix (X Y : Masses) (p q : Nat) : Masses :=
  ⟨p*X.n + q*Y.n, p*X.A + q*Y.A, p*X.B + q*Y.B, p*X.u + q*Y.u⟩

def delta (X : Masses) : Int := (X.A : Int)*X.B - (X.n : Int)*X.u

def middle (X Y : Masses) : Int :=
  (X.A : Int)*Y.B + (Y.A : Int)*X.B - (X.n : Int)*Y.u - (Y.n : Int)*X.u

def Mixed (X Y : Masses) : Prop := Disc X.delta (X.middle Y) Y.delta

theorem expand (X Y : Masses) (p q : Nat) :
    (X.mix Y p q).delta = form X.delta (X.middle Y) Y.delta p q := by
  unfold mix delta middle form
  simp only [Int.natCast_add, Int.natCast_mul]
  grind

theorem delta_nonneg (X : Masses) : 0 ≤ X.delta ↔ X.u * X.n ≤ X.A * X.B := by
  unfold delta
  rw [Nat.mul_comm X.u, ← Int.ofNat_le, Int.natCast_mul, Int.natCast_mul]
  omega

theorem mix_iff (X Y : Masses) :
    (∀ p q : Nat, 0 ≤ (X.mix Y p q).delta) ↔
    0 ≤ X.delta ∧ 0 ≤ Y.delta ∧ X.Mixed Y := by
  simp only [expand]
  exact form_iff _ _ _

theorem nonnegative (X Y : Masses) (hX : 0 ≤ X.delta) (hY : 0 ≤ Y.delta)
    (hXY : X.Mixed Y) (t : Nat) :
    (X.n + t*Y.n)*(X.u + t*Y.u) ≤ (X.A + t*Y.A)*(X.B + t*Y.B) := by
  have h := (delta_nonneg _).mp ((mix_iff X Y).mpr ⟨hX,hY,hXY⟩ 1 t)
  rw [Nat.mul_comm]
  simpa [mix] using h

end Masses

section Graph

variable {V : Type} [DecidableEq V]

/-- An edge contributes `p` when skipped, `q` when taken. For `p > 0` this is
the activity `q/p` with the denominator cleared. The choice `p = 0, q = 1`
forces a merger. A forced cycle has zero mass. -/
structure Step (V : Type) where
  a : V
  b : V
  p : Nat
  q : Nat

def Step.edge (g : Step V) : Edge V := ⟨g.a,g.b,g.q⟩
def ordinary (g : Edge V) : Step V := ⟨g.a,g.b,1,g.w⟩

private def bit (b : Bool) : Nat := if b then 1 else 0

def terminal (e f : Edge V) (c : V → V) : Masses :=
  let s : State V := ⟨c,[],1⟩
  ⟨1, bit (apart e s), bit (apart f s), bit (joint e f s)⟩

private theorem terminal_nonnegative (e f : Edge V) (c : V → V) :
    0 ≤ (terminal e f c).delta := by
  rw [Masses.delta_nonneg]
  simp only [terminal, joint]
  cases apart e (⟨c,[],1⟩ : State V) <;>
    cases apart f (⟨c,[],1⟩ : State V) <;>
    cases crossed e f (⟨c,[],1⟩ : State V) <;> decide

/-- The initial component labels allow arbitrary prior vertex identifications.
The list is in processing order. The graph semantics for ordinary weights
are established by `evaluate_ordinary` below. -/
def evaluate (e f : Edge V) : List (Step V) → (V → V) → Masses
  | [], c => terminal e f c
  | g :: H, c =>
    let X := evaluate e f H c
    let Y := if c g.a = c g.b then Masses.zero else evaluate e f H (merge c g.edge)
    X.mix Y g.p g.q

/-- The only remaining local bound, with no endpoint hypotheses. -/
def MixedCriterion (e f : Edge V) : Prop :=
  ∀ (H : List (Step V)) (c : V → V) (g : Edge V), c g.a ≠ c g.b →
    (evaluate e f H c).Mixed (evaluate e f H (merge c g))

/-- Neither condition in this equivalence assumes the endpoint inequalities.
In the reverse direction they follow by induction, including degenerate
states such as a forced cycle. -/
theorem all_nonnegative_iff_mixed (e f : Edge V) :
    (∀ (H : List (Step V)) (c : V → V), 0 ≤ (evaluate e f H c).delta) ↔
    MixedCriterion e f := by
  constructor
  · intro h H c g hg
    apply And.right (a := 0 ≤ (evaluate e f H (merge c g)).delta)
    apply And.right (a := 0 ≤ (evaluate e f H c).delta)
    apply (Masses.mix_iff _ _).mp
    intro p q
    have h' := h (⟨g.a,g.b,p,q⟩ :: H) c
    simp only [evaluate, Step.edge, ite_eq_right hg] at h'
    exact h'
  · intro h H
    induction H with
    | nil => exact terminal_nonnegative e f
    | cons g H ih =>
      intro c
      simp only [evaluate]
      split
      · exact (Masses.mix_iff _ _).mpr
          ⟨ih c, by decide, Or.inl (by simp [Masses.middle,Masses.zero])⟩ g.p g.q
      · rename_i hg
        exact (Masses.mix_iff _ _).mpr
          ⟨ih c, ih (merge c g.edge), h H c g.edge hg⟩ g.p g.q

/-- The unnormalized sum over weighted incoming states. -/
private def aggregate (φ : (V → V) → Masses) : List (State V) → Masses
  | [] => Masses.zero
  | s :: K => (φ s.c).mix (aggregate φ K) s.w 1

def readMasses (e f : Edge V) (K : List (State V)) : Masses :=
  ⟨total K, mass K (apart e), mass K (apart f), mass K (joint e f)⟩

private theorem aggregate_terminal (e f : Edge V) (K : List (State V)) :
    aggregate (terminal e f) K = readMasses e f K := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    simp only [aggregate, ih, terminal, readMasses, total, mass, Masses.mix, bit,
      List.map_cons, List.sum_cons, Nat.one_mul, Nat.mul_one, ite_true]
    simp [joint, apart, crossed]
    refine ⟨?_, ?_, ?_⟩ <;> split <;> simp

private theorem aggregate_branch (e f g : Edge V) (H : List (Step V))
    (K : List (State V)) :
    aggregate (evaluate e f H) (K.flatMap (branch g)) =
    aggregate (evaluate e f (ordinary g :: H)) K := by
  induction K with
  | nil => rfl
  | cons s K ih =>
    by_cases h : s.c g.a = s.c g.b
    · simp [branch, h, aggregate, skip, evaluate, ordinary, ih, Masses.mix, Masses.zero]
    · cases g
      simp [branch, h, aggregate, skip, take, evaluate, ordinary, Step.edge, ih,
        Masses.mix, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.mul_comm,
        Nat.mul_left_comm]

private theorem evaluate_prefix (e f : Edge V) (G : List (Edge V)) (H : List (Step V)) :
    aggregate (evaluate e f H) (forests G) =
      evaluate e f (G.reverse.map ordinary ++ H) id := by
  induction G generalizing H with
  | nil => simp [forests, aggregate, Masses.mix, Masses.zero]
  | cons g G ih =>
    rw [forests, aggregate_branch, ih]
    simp

/-- The edge model agrees with enumerating all acyclic subsets. -/
theorem evaluate_ordinary (e f : Edge V) (G : List (Edge V)) :
    evaluate e f (G.reverse.map ordinary) id = readMasses e f (forests G) := by
  have h := evaluate_prefix e f G []
  simpa only [List.append_nil, show evaluate e f [] = terminal e f by rfl,
    aggregate_terminal] using h.symm

theorem negative_iff_evaluate (e f : Edge V) (G : List (Edge V))
    (he : 0 < e.w) (hf : 0 < f.w) :
    Negative e f G ↔ 0 ≤ (evaluate e f (G.reverse.map ordinary) id).delta := by
  rw [negative_iff_fourTerminal e f G he hf, evaluate_ordinary, Masses.delta_nonneg]
  change mass (forests G) (joint e f) * total (forests G) ≤
      mass (forests G) (apart e) * mass (forests G) (apart f) ↔ _
  rfl

/-- A proof of the local inequality would close every graph on this vertex
type for the chosen marked edges. -/
theorem negative_of_mixed (e f : Edge V) (G : List (Edge V))
    (he : 0 < e.w) (hf : 0 < f.w) (h : MixedCriterion e f) : Negative e f G := by
  exact (negative_iff_evaluate e f G he hf).mpr
    ((all_nonnegative_iff_mixed e f).mpr h _ _)


/-- The restricted condition only examines pairs of minors with nonnegative
endpoint differences and a strictly negative mixed coefficient. -/
def CriticalCriterion (e f : Edge V) : Prop :=
  ∀ (H : List (Step V)) (c : V → V) (g : Edge V), c g.a ≠ c g.b →
    let X := evaluate e f H c
    let Y := evaluate e f H (merge c g)
    0 ≤ X.delta → 0 ≤ Y.delta → X.middle Y < 0 →
    X.middle Y * X.middle Y ≤ 4*X.delta*Y.delta

theorem all_nonnegative_iff_critical (e f : Edge V) :
    (∀ (H : List (Step V)) (c : V → V), 0 ≤ (evaluate e f H c).delta) ↔
    CriticalCriterion e f := by
  constructor
  · intro h H c g hg
    intro X Y _ _ hm
    exact ((all_nonnegative_iff_mixed e f).mp h H c g hg).resolve_left (Int.not_le.mpr hm)
  · intro h H
    induction H with
    | nil => exact terminal_nonnegative e f
    | cons g H ih =>
      intro c
      simp only [evaluate]
      split
      · exact (Masses.mix_iff _ _).mpr
          ⟨ih c, by decide, Or.inl (by simp [Masses.middle,Masses.zero])⟩ g.p g.q
      · rename_i hg
        apply (Masses.mix_iff _ _).mpr _ g.p g.q
        refine ⟨ih c, ih (merge c g.edge), ?_⟩
        by_cases hm : 0 ≤ (evaluate e f H c).middle (evaluate e f H (merge c g.edge))
        · exact Or.inl hm
        exact Or.inr (h H c g.edge hg (ih c) (ih _) (Int.not_le.mp hm))

/-- The exact remaining hypothesis implies the graph inequality directly. -/
theorem negative_of_critical (e f : Edge V) (G : List (Edge V))
    (he : 0 < e.w) (hf : 0 < f.w) (h : CriticalCriterion e f) : Negative e f G :=
  (negative_iff_evaluate e f G he hf).mpr
    ((all_nonnegative_iff_critical e f).mpr h _ _)

/-- A failed instance in the ordinary enumeration yields a failing
discriminant on a smaller list, with both endpoint signs already valid.
No integrality relaxation is needed to extract the obstruction. -/
theorem shorter_obstruction (e f : Edge V) (G : List (Edge V))
    (he : 0 < e.w) (hf : 0 < f.w) (bad : ¬ Negative e f G) :
    ∃ (H : List (Edge V)) (c : V → V) (g : Edge V),
      H.length < G.length ∧ c g.a ≠ c g.b ∧
      let X := evaluate e f (H.map ordinary) c
      let Y := evaluate e f (H.map ordinary) (merge c g)
      0 ≤ X.delta ∧ 0 ≤ Y.delta ∧ X.middle Y < 0 ∧
        4*X.delta*Y.delta < X.middle Y * X.middle Y := by
  have hbad : (evaluate e f (G.reverse.map ordinary) id).delta < 0 :=
    Int.not_le.mp (fun h => bad ((negative_iff_evaluate e f G he hf).mpr h))
  suffices aux : ∀ (L : List (Edge V)) (d : V → V),
      (evaluate e f (L.map ordinary) d).delta < 0 →
      ∃ (H : List (Edge V)) (c : V → V) (g : Edge V),
        H.length < L.length ∧ c g.a ≠ c g.b ∧
        let X := evaluate e f (H.map ordinary) c
        let Y := evaluate e f (H.map ordinary) (merge c g)
        0 ≤ X.delta ∧ 0 ≤ Y.delta ∧ X.middle Y < 0 ∧
          4*X.delta*Y.delta < X.middle Y * X.middle Y by
    simpa only [List.length_reverse] using aux G.reverse id hbad
  intro L
  induction L with
  | nil =>
    intro d b
    exact False.elim ((Int.not_lt.mpr (terminal_nonnegative e f d)) b)
  | cons g L ih =>
    intro d b
    have lift : ∀ d', (evaluate e f (L.map ordinary) d').delta < 0 →
        ∃ (H : List (Edge V)) (c : V → V) (t : Edge V),
          H.length < (g :: L).length ∧ c t.a ≠ c t.b ∧
          let X := evaluate e f (H.map ordinary) c
          let Y := evaluate e f (H.map ordinary) (merge c t)
          0 ≤ X.delta ∧ 0 ≤ Y.delta ∧ X.middle Y < 0 ∧
            4*X.delta*Y.delta < X.middle Y * X.middle Y := by
      intro d' hd'
      obtain ⟨H,c,t,hlen,hrest⟩ := ih d' hd'
      exact ⟨H,c,t,Nat.lt_succ_of_lt hlen,hrest⟩
    let X := evaluate e f (L.map ordinary) d
    let Y := evaluate e f (L.map ordinary) (merge d g)
    by_cases hx : 0 ≤ X.delta
    · by_cases hy : 0 ≤ Y.delta
      · simp only [List.map_cons, evaluate, ordinary, Step.edge] at b
        split at b
        · exact False.elim ((Int.not_lt.mpr ((Masses.mix_iff X Masses.zero).mpr
            ⟨hx,by decide,Or.inl (by simp [Masses.middle,Masses.zero])⟩ 1 g.w)) b)
        · rename_i hg
          have no : ¬ X.Mixed Y := fun hm =>
            (Int.not_lt.mpr ((Masses.mix_iff X Y).mpr ⟨hx,hy,hm⟩ 1 g.w)) b
          exact ⟨L,d,g,Nat.lt_succ_self L.length,hg,hx,hy,
            Int.not_le.mp (fun h => no (Or.inl h)),
            Int.not_le.mp (fun h => no (Or.inr h))⟩
      · exact lift (merge d g) (Int.not_le.mp hy)
    · exact lift d (Int.not_le.mp hx)

end Graph

/-- An abstract table consistent with all six strict conditional signs.
No claim of graph realizability is made. The obstruction is genuine at the
level of masses, even for a unit activity. -/
theorem conditional_signs_are_insufficient :
    let X : Masses := ⟨28,12,12,5⟩
    let Y : Masses := ⟨15,4,4,1⟩
    0 < X.delta ∧ 0 < Y.delta ∧ X.n*Y.A < X.A*Y.n ∧ X.n*Y.B < X.B*Y.n ∧
      X.A*Y.u < X.u*Y.A ∧ X.B*Y.u < X.u*Y.B ∧
      X.middle Y = -7 ∧ 4*X.delta*Y.delta = 16 ∧
      ¬ X.Mixed Y ∧ (X.mix Y 1 1).delta = -2 := by unfold Masses.Mixed Disc; decide

end ForestMixture
