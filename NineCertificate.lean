import NineBinaryData

/-!
Numerical bounds and final implications for the nine-vertex certificate.
The Laurent row norms, the interpolation and the decomposition of the
determinant into the specified groups are obtained outside Lean.
-/
namespace NineCertificate
open Lean.Grind Std

def rowBound : Nat :=
  16104 * 13356^3 * 4932^3 * 9204^3 * 2415^3 * 6096

def modulus : Nat :=
  1000000007 * 1000000009 * 1000000021 * 1000000033 *
    1000000087 * 1000000093 * 1000000097

theorem bounds : rowBound < 2^190 ∧ 2^191 < modulus := by decide +kernel

/-- At most one admissible coefficient in a fixed residue class. -/
theorem unique (a b q : Int)
    (ha : -(2^190) < a ∧ a < 2^190) (hb : -(2^190) < b ∧ b < 2^190)
    (he : a - b = q * (modulus : Int)) : a = b := by
  unfold modulus at he
  omega

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]

/-- The common monomial multiplying a binary form may vary by group.
The two arguments may be exchanged or chosen from different pairs. -/
structure Block (R : Type) where
  c : List Int
  factor : R
  x : R
  y : R

def valid (g : Block R) : Prop :=
  g.c ∈ NineBinaryData.groups ∧ 0 ≤ g.factor ∧ 0 ≤ g.x ∧ 0 ≤ g.y

def contribution (g : Block R) : R :=
  g.factor * NineBinary.form g.c g.x g.y

theorem sum_nonnegative (l : List (Block R)) (hl : ∀ g ∈ l, valid g) :
    0 ≤ (l.map contribution).sum := by
  induction l with
  | nil => simp
  | cons g t ih =>
    obtain ⟨hc,hf,hx,hy⟩ := hl g (by simp)
    have hd : 0 ≤ contribution g :=
      OrderedRing.mul_nonneg hf (NineBinaryData.nonnegative hc g.x g.y hx hy)
    have ht := ih (fun v hv => hl v (by simp [hv]))
    rw [List.map_cons, List.sum_cons]
    grind

/-- Positivity follows from the grouped coefficient identity and one
strictly positive term among the ungrouped monomials. -/
theorem determinant (l : List (Block R)) (det mult witness rest : R)
    (hl : ∀ g ∈ l, valid g) (hm : 0 < mult)
    (hw : 0 < witness) (hr : 0 ≤ rest)
    (he : mult * det = witness + rest + (l.map contribution).sum) :
    0 < det := by
  have hs := sum_nonnegative l hl
  by_cases hn : 0 < det
  · exact hn
  have h := OrderedRing.mul_nonneg (show 0 ≤ mult by grind)
    (show 0 ≤ -det by grind)
  grind

/-- Size reduction in Corollary 13.5. Inputs include the smaller sign
results, the counting bound for k≥3, the neighbour lower bounds and
the exclusion of two triples by successive replacements. -/
theorem next_range (n k a b t : Nat)
    (hn : n ≤ 2*k+7) (hs : 2*k+6 < n) (h9 : 9 < n)
    (large : 3 ≤ k → 3*k+5 ≤ n)
    (sizes : 2 ≤ k → a+b+t = n ∧ 3 ≤ a ∧ a ≤ b ∧ 3 ≤ t)
    (triple : 2 ≤ k → a = 3 → 4 ≤ t)
    (both : 2 ≤ k → a = 3 → b = 3 → False) :
    n=11 ∧ k=2 ∧ ((a=3 ∧ t=4 ∧ b=4) ∨ (a=4 ∧ t=3 ∧ b=4)) := by
  have hk : k = 2 := by omega
  have hk2 : 2 ≤ k := by omega
  obtain ⟨ht,ha,hab,ht3⟩ := sizes hk2
  by_cases h : a = 3
  · have ht4 := triple hk2 h
    have hb : b ≠ 3 := both hk2 h
    omega
  · omega

end NineCertificate
