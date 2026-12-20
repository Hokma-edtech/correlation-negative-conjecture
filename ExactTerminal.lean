import RankConvolution
import StarsEnumeration

/-!
# Two marked edges on an arbitrary finite family of terminal pieces

The inputs are three-contact laws subject to the stated discriminant and
sign restrictions, and single or aligned double stars with rational arm
weights. The local star tables are evaluated by summing over all subsets.
The product of tables merges blocks and rejects cycles. Inserting 01, 23,
or both uses that same test. No inequality on the assembled law is assumed.
-/

namespace ExactTerminal

open ForestGluing ForestGluing.RankConvolution

def retained (extra : List Edge) : List Nat :=
  idx.filter fun i => run (0,1,2,3) (word i ++ extra) != 64

def mass (p : Table) (extra : List Edge) : Rat :=
  (retained extra).foldr (fun i z => weight p i + z) 0

theorem all_mass (p : Table) : mass p [] = p.all := by
  have e : retained [] = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] := by decide +kernel
  simp only [mass,e,List.foldr_cons,List.foldr_nil,weight,Table.all]
  grind only

theorem first_mass (p : Table) : mass p [(0,1)] = p.first := by
  have e : retained [(0,1)] = [0,2,3,4,5,6,7,8,12,13] := by decide +kernel
  simp only [mass,e,List.foldr_cons,List.foldr_nil,weight,Table.first,Table.both]
  grind only

theorem second_mass (p : Table) : mass p [(2,3)] = p.second := by
  have e : retained [(2,3)] = [0,1,3,4,5,6,9,10,12,13] := by decide +kernel
  simp only [mass,e,List.foldr_cons,List.foldr_nil,weight,Table.second,Table.both]
  grind only

theorem joint_mass (p : Table) : mass p [(0,1),(2,3)] = p.both := by
  have e : retained [(0,1),(2,3)] = [0,3,4,5,6] := by decide +kernel
  simp only [mass,e,List.foldr_cons,List.foldr_nil,weight,Table.both]
  grind only

def combine : List ForestStars.Piece → Table
  | [] => Table.empty
  | p :: ps => convolve (ForestStars.Enumeration.localTable p) (combine ps)

theorem combine_eq (ps : List ForestStars.Piece) :
    combine ps = ForestStars.Enumeration.product ps := by
  induction ps with
  | nil => rfl
  | cons v vs ih =>
    rw [combine, ForestStars.Enumeration.product, convolve_eq_join, ih]

/-- Unconditional conclusion in the specified terminal model. The common
normalization cancels from both products of masses. -/
theorem negative (ps : List ForestStars.Piece) (e f : Rat) (he : 0 ≤ e) (hf : 0 ≤ f) :
    let p := combine ps
    let m₀ := mass p []
    let m₁ := e*mass p [(0,1)]
    let m₂ := f*mass p [(2,3)]
    let m₁₂ := e*f*mass p [(0,1),(2,3)]
    m₁₂*(m₀ + m₁ + m₂ + m₁₂) ≤ (m₁+m₁₂)*(m₂+m₁₂) := by
  dsimp only
  rw [all_mass, first_mass, second_mass, joint_mass, combine_eq]
  exact ForestStars.Enumeration.negative ps e f he hf

end ExactTerminal
