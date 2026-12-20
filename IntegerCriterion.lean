import Mixture

/-!
# A sufficient criterion using only strictly smaller integer graphs

This corollary replaces arbitrary initial component labels by ordinary
graphs with relabelled endpoints. The two minor tables are obtained from
the original forest enumeration in ForestReduction. The hypothesis needed
for the graph inequality involves only strict discriminant obstructions.
-/

namespace ForestMixture

open ForestReduction

variable {V : Type} [DecidableEq V]

def relabel (r : V → V) (g : Edge V) : Edge V := ⟨r g.a, r g.b, g.w⟩
def relabelStep (r : V → V) (g : Step V) : Step V := ⟨r g.a, r g.b, g.p, g.q⟩

/-- Processing the labels through r amounts to identifying the corresponding
vertices throughout the graph. No injectivity assumption is required. -/
theorem evaluate_relabel (e f : Edge V) (H : List (Step V)) (r d : V → V) :
    evaluate e f H (d ∘ r) =
      evaluate (relabel r e) (relabel r f) (H.map (relabelStep r)) d := by
  induction H generalizing d with
  | nil => rfl
  | cons g H ih =>
    have h : merge (d ∘ r) g.edge = (merge d (relabelStep r g).edge) ∘ r := rfl
    rw [List.map_cons, evaluate, evaluate, ih d, h, ih]
    rfl

def counts (e f : Edge V) (G : List (Edge V)) : Masses :=
  readMasses e f (forests G)

def contracted (e f g : Edge V) (G : List (Edge V)) : Masses :=
  let d := merge id g
  counts (relabel d e) (relabel d f) (G.map (relabel d))

theorem evaluate_ordinary_relabel (e f : Edge V) (H : List (Edge V)) (r : V → V) :
    evaluate e f (H.map ordinary) r =
      counts (relabel r e) (relabel r f) (H.reverse.map (relabel r)) := by
  rw [show evaluate e f (H.map ordinary) r =
        evaluate (relabel r e) (relabel r f) ((H.map ordinary).map (relabelStep r)) id
        from evaluate_relabel e f (H.map ordinary) r id]
  unfold counts
  rw [← evaluate_ordinary]
  simp only [List.map_reverse, List.reverse_reverse, List.map_map]
  rfl

def Obstruction (X Y : Masses) : Prop :=
  0 ≤ X.delta ∧ 0 ≤ Y.delta ∧ X.middle Y < 0 ∧
    4*X.delta*Y.delta < X.middle Y * X.middle Y

/-- A failing graph produces a smaller uncontracted graph H. In the second
table only the endpoints of g are identified. Both endpoint signs hold. -/
theorem integer_obstruction (e f : Edge V) (G : List (Edge V))
    (he : 0 < e.w) (hf : 0 < f.w) (bad : ¬ Negative e f G) :
    ∃ (H : List (Edge V)) (u v g : Edge V),
      H.length < G.length ∧ u.w = e.w ∧ v.w = f.w ∧ g.a ≠ g.b ∧
      Obstruction (counts u v H) (contracted u v g H) := by
  obtain ⟨H,c,g,hlen,hne,hobs⟩ := shorter_obstruction e f G he hf bad
  let d := merge id (relabel c g)
  refine ⟨H.reverse.map (relabel c), relabel c e, relabel c f, relabel c g,
    by simpa using hlen, rfl, rfl, hne, ?_⟩
  change Obstruction (evaluate e f (H.map ordinary) c)
      (evaluate e f (H.map ordinary) (merge c g)) at hobs
  rw [evaluate_ordinary_relabel, evaluate_ordinary_relabel] at hobs
  unfold contracted
  simp only [List.map_map]
  exact hobs

/-- It suffices to prove the critical inequality for ordinary graphs with
fewer background edges than G. Endpoints of the two marked edges may have
been identified along the way. -/
theorem negative_of_smaller_integer_tests (e f : Edge V) (G : List (Edge V))
    (test : ∀ (H : List (Edge V)) (u v g : Edge V),
      H.length < G.length → u.w = e.w → v.w = f.w → g.a ≠ g.b →
      let X := counts u v H
      let Y := contracted u v g H
      0 ≤ X.delta → 0 ≤ Y.delta → X.middle Y < 0 →
      X.middle Y * X.middle Y ≤ 4*X.delta*Y.delta) :
    Negative e f G := by
  by_cases he : 0 < e.w
  · by_cases hf : 0 < f.w
    · apply Classical.byContradiction
      intro bad
      obtain ⟨H,u,v,g,hs,hu,hv,hg,hx,hy,hm,hb⟩ := integer_obstruction e f G he hf bad
      exact (Int.not_le.mpr hb) (test H u v g hs hu hv hg hx hy hm)
    · have hf' : f.w = 0 := by omega
      unfold Negative
      change mass (extensions e f (forests G)) _ * total (extensions e f (forests G)) ≤
        mass (extensions e f (forests G)) _ * mass (extensions e f (forests G)) _
      rw [(deletion_counts e f (forests G)).2.2.2]
      simp [hf']
  · have he' : e.w = 0 := by omega
    unfold Negative
    change mass (extensions e f (forests G)) _ * total (extensions e f (forests G)) ≤
      mass (extensions e f (forests G)) _ * mass (extensions e f (forests G)) _
    rw [(deletion_counts e f (forests G)).2.2.2]
    simp [he']

end ForestMixture
