import Direction

/-!
# Differentiating at an arbitrary vertex of a graph with a feedback vertex

The four-factor trace is derived from cyclicity and the traced Clifford
relation. The resolvent construction on the exterior algebra and its
identification with the optional-mark matrix are on paper. The last
theorems work with the finite arrays of that construction, given their
linear equations and the matching with the graph counts.
-/

namespace ForestClifford

open Lean.Grind Std ForestEnergy ForestReduction ForestDirection
attribute [local instance] Ring.intCast

variable {R V I J : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Normalized trace of four Clifford generators. The second input
follows by anticommuting the first two factors and taking the trace. -/
theorem four_trace (g : V → V → R) (t : V → V → V → V → R)
    (cyc : ∀ a b c d, t a b c d = t b c d a)
    (swap : ∀ a b c d, t a b c d + t b a c d = 2*g a b*g c d)
    (a b c d : V) :
    t a b c d = g a b*g c d - g a c*g d b + g a d*g b c := by
  have h₁ := swap a b c d
  have h₂ := swap a c d b
  have h₃ := swap a d b c
  have h₄ := cyc b a c d
  have h₅ := cyc c a d b
  have h₆ := cyc d a b c
  grind

/-- The numerator for the interior block. S and T represent the
two families of Gram vectors, for the unmarked and marked graphs. -/
theorem entry (g : V → V → R) (t : V → V → V → V → R)
    (cyc : ∀ a b c d, t a b c d = t b c d a)
    (swap : ∀ a b c d, t a b c d + t b a c d = 2*g a b*g c d)
    (Sᵢ Sⱼ Tᵢ Tⱼ : V) (C α F vᵢ vⱼ Zᵢⱼ Zⱼᵢ : R)
    (h₁ : g Sⱼ Sᵢ = α-C) (h₂ : g Tᵢ Tⱼ = F)
    (h₃ : g Sⱼ Tᵢ = Zᵢⱼ) (h₄ : g Tⱼ Sᵢ = Zⱼᵢ)
    (h₅ : g Sⱼ Tⱼ = vⱼ) (h₆ : g Sᵢ Tᵢ = vᵢ) :
    C*F + t Sⱼ Sᵢ Tᵢ Tⱼ = α*F - Zᵢⱼ*Zⱼᵢ + vᵢ*vⱼ := by
  rw [four_trace g t cyc swap, h₁, h₂, h₃, h₄, h₅, h₆]
  grind only

/-- The array index J ranges over pairs of block coordinates.
Here B is the base precision acting by left multiplication, f is
the flattened b-column and ξ,η solve the two resolvent equations.
The unnormalized trace simply multiplies every term by the block size. -/
theorem strong_pin (L : List I) (M : List J) (B : (I → J → R) → I → J → R)
    (hB : PositiveOperator L M B)
    (f ξ η : I → J → R) (r c x y : I → R)
    (hr : ∀ i ∈ L, 0 ≤ r i) (he : ∀ i ∈ L, x i-y i = r i*c i)
    (hx : ∀ i ∈ L, ∀ j ∈ M, B ξ i j + r i*ξ i j = x i*f i j)
    (hy : ∀ i ∈ L, ∀ j ∈ M, B η i j = y i*f i j) :
    dot L x (U M f ξ) ≤ dot L y (U M f η) + cost L M f r c :=
  direct_comparison L M B hB f ξ η r c x y _ hr he hx hy (by grind)

/-- At equal test vectors, the mark cost vanishes. The graph matching
uses the actual integer residual evaluated on the two tested vertices.
The scale absorbs both trace and probability normalizations. -/
theorem negative_of_resolvent [DecidableEq V]
    (G : List (Edge V)) (e f : Edge V) (he : 0 < e.w) (hf : 0 < f.w)
    (hi : 0 < ForestPinned.v G f e.a) (hj : 0 < ForestPinned.v G f e.b)
    (L : List I) (M : List J) (B : (I → J → R) → I → J → R)
    (hB : PositiveOperator L M B)
    (v ξ η : I → J → R) (r x : I → R) (hr : ∀ i ∈ L, 0 ≤ r i)
    (hx : ∀ i ∈ L, ∀ j ∈ M, B ξ i j + r i*ξ i j = x i*v i j)
    (hy : ∀ i ∈ L, ∀ j ∈ M, B η i j = x i*v i j)
    (scale : R) (hs : 0 < scale)
    (matching : scale * (Int.cast (test G f e.a e.b) : R) =
      dot L x (U M v η) - dot L x (U M v ξ)) :
    Negative e f G := by
  have h := strong_pin L M B hB v ξ η r (fun _ => 0) x x hr
    (by intros; grind) hx hy
  have hz : cost L M v r (fun _ => 0) = 0 := by
    clear h matching hs he hf hi hj hr hx hy hB
    induction L with
    | nil => rfl
    | cons i L ih =>
      simp only [cost,ForestEnergy.total,List.map_cons,List.sum_cons] at *
      grind only
  rw [hz] at h
  apply (negative_iff_test G e f he hf hi hj).mpr
  apply Classical.byContradiction
  intro hn
  have hneg := OrderedRing.neg_intCast_of_neg (R := R) (test G f e.a e.b) (by omega)
  have := OrderedRing.mul_lt_mul_of_pos_left hneg hs
  grind

end ForestClifford
