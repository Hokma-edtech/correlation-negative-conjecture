import Pinned
import CactusEnergy
import SchurLift
import Phase

/-!
# One direction for the graph inequality

The first equivalence uses the actual enumerated graph masses. The last
theorem consumes finite resolvent and phase data for this single direction.
The construction of these data from a cactus is a paper argument.
-/

namespace ForestDirection
open ForestReduction ForestPinned

variable {V : Type} [DecidableEq V]

/-- The integral quadratic form on (vⱼ, −vᵢ). -/
def test (G : List (Edge V)) (f : Edge V) (i j : V) : Int :=
  E G f i i * (v G f j : Int)^2 -
  2 * E G f i j * (v G f i : Int) * (v G f j : Int) +
  E G f j j * (v G f i : Int)^2

theorem identity (G : List (Edge V)) (f : Edge V) (i j : V) :
    test G f i j = (2 * (Z G : Int) * v G f i * v G f j) * c G f i j := by
  unfold test
  rw [E_diagonal, E_diagonal]
  unfold E
  grind only

theorem negative_iff_test (G : List (Edge V)) (e f : Edge V)
    (he : 0 < e.w) (hf : 0 < f.w)
    (hi : 0 < v G f e.a) (hj : 0 < v G f e.b) :
    Negative e f G ↔ 0 ≤ test G f e.a e.b := by
  rw [negative_iff_connection G e f he hf, identity]
  have hz := Z_pos G
  have h : 0 < 2 * (Z G : Int) * v G f e.a * v G f e.b :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  exact ⟨fun p => Int.mul_nonneg (by omega) p,
    fun p => Int.le_of_mul_le_mul_left (by rwa [Int.mul_zero]) h⟩

open Lean.Grind Std ForestEnergy CactusEnergy
attribute [local instance] Ring.intCast
variable {R Ω I J S : Type} [Field R]
  [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The array index J includes real and imaginary components.
The four numbers give the positive eigenvalues and the absolute values
of the negative ones, padded by zeros. -/
structure Sample (R I J : Type) where
  B : (I → J → R) → I → J → R
  f : I → J → R
  ξ : I → J → R
  η : I → J → R
  l₁ : R
  l₂ : R
  m₁ : R
  m₂ : R

def Sample.gap (s : Sample R I J) :=
  2*(s.l₁^2+s.l₂^2+s.m₁^2+s.m₂^2)-(s.l₁+s.l₂-s.m₁-s.m₂)^2

def Sample.value (s : Sample R I J) (L : List I) (M : List J)
    (r x y : I → R) (t : R) :=
  dot L y (U M s.f s.η) + s.gap + cost L M s.f r (fun _ => -t) -
    dot L x (U M s.f s.ξ)

structure Valid (s : Sample R I J) (L : List I) (M : List J)
    (r x y : I → R) : Prop where
  positive : PositiveOperator L M s.B
  left : ∀ i ∈ L, ∀ j ∈ M, s.B s.ξ i j + r i*s.ξ i j = x i*s.f i j
  right : ∀ i ∈ L, ∀ j ∈ M, s.B s.η i j = y i*s.f i j
  signs : 0 ≤ s.l₁ ∧ 0 ≤ s.l₂ ∧ 0 ≤ s.m₁ ∧ 0 ≤ s.m₂

theorem sample_nonneg (s : Sample R I J) (L : List I) (M : List J)
    (r x y : I → R) (t : R) (hr : ∀ i ∈ L, 0 ≤ r i)
    (hy : ∀ i ∈ L, y i = x i + t*r i) (hv : Valid s L M r x y) :
    0 ≤ s.value L M r x y t := by
  obtain ⟨ha,hb,hc,hd⟩ := hv.signs
  have hp := ForestPhase.trace_bound _ _ _ _ ha hb hc hd
  have hx : ∀ i ∈ L, x i - y i = r i * (-t) := by
    intro i hi
    rw [hy i hi]
    grind only
  have h := direct_comparison L M s.B hv.positive s.f s.ξ s.η r
    (fun _ => -t) x y (dot L y (U M s.f s.η)) hr hx hv.left hv.right (by grind)
  unfold Sample.value Sample.gap
  grind

/-- The matching identity is the root expansion and the disjoint-path
formula, with the correction expressed in orthonormal coordinates.
Neither the sign of the correction nor any directional inequality is assumed. -/
theorem negative_of_expansion [DecidableEq S]
    (G : List (Edge V)) (e f : Edge V) (he : 0 < e.w) (hf : 0 < f.w)
    (hi : 0 < v G f e.a) (hj : 0 < v G f e.b)
    (L : List I) (M : List J) (r x y : I → R) (t : R)
    (hr : ∀ i ∈ L, 0 ≤ r i) (hy : ∀ i ∈ L, y i = x i + t*r i)
    (W : List Ω) (w : Ω → R) (hw : ∀ ε ∈ W, 0 ≤ w ε)
    (samples : Ω → Sample R I J) (hv : ∀ ε ∈ W, Valid (samples ε) L M r x y)
    (T : List S) (χ : S → Ω → R) (hs : T.Nodup)
    (ho : Orthonormal W w T χ) (a b u d : S → R)
    (scale z r₀ : R) (hscale : 0 < scale) (hr₀ : 0 ≤ r₀)
    (matching : scale * (Int.cast (test G f e.a e.b) : R) =
      average W w (fun ε => (samples ε).value L M r x y t) +
      correction W w T χ a b u d + z^2 + r₀*t^2) :
    Negative e f G := by
  have h1 : 0 ≤ average W w (fun ε => (samples ε).value L M r x y t) := by
    apply total_nonneg
    intro ε hε
    exact OrderedRing.mul_nonneg (hw ε hε)
      (sample_nonneg _ L M r x y t hr hy (hv ε hε))
  have h2 := correction_nonneg W w T χ hs ho a b u d
  have h3 : 0 ≤ z^2 := OrderedRing.sq_nonneg
  have h4 : 0 ≤ r₀*t^2 := OrderedRing.mul_nonneg hr₀ OrderedRing.sq_nonneg
  apply (negative_iff_test G e f he hf hi hj).mpr
  apply Classical.byContradiction
  intro hbad
  have ht := OrderedRing.neg_intCast_of_neg (R := R) (test G f e.a e.b) (by omega)
  have hn := OrderedRing.mul_lt_mul_of_pos_left ht hscale
  grind

end ForestDirection
