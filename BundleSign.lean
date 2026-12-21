import Pinned
import ParallelBudget
import Hilbert
import ParallelForm

/-!
# From projected path data to the forest inequality

The hypotheses describe the projection and the two Schur identities
for each path in each required direction. The graph expansion into those
directions is a separate matching identity. The proof derives the cost
bound for each path and the sign of the entire centered quadratic form.
-/
namespace BundleSign

open Lean.Grind Std TerminalEnergy ForestReduction ForestPinned
attribute [local instance] Ring.intCast

variable {R V : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- x,y,d,h are the three-terminal data. The projected Gram matrix has
entries E,F,G and determinant δ. The constrained coordinates are a,b.
L is the local quadratic form evaluated in the given direction. -/
structure Path (R : Type) where
  x : R
  y : R
  d : R
  h : R
  g : R
  K : R
  R₀ : R
  k : R
  T : R
  E : R
  F : R
  G : R
  δ : R
  w : R
  N : R
  Z : R
  s : R
  a : R
  b : R
  L : R

def Path.cross (p : Path R) : R := -(p.h*(p.a+p.b))

/-- The two cleared Schur identities for the entries used in the
determinant calculation, before the polynomial factorization. -/
def Schur (x y h d A B γ N₀ Z₀ : R) : Prop :=
    let H := h^2+h-d
    let k := γ*h+d
    let C := B*(1+y+h)
    let F := A*(x+h)
    let D := C*F-k^2
    let a := B*H
    let b := k*h
    let c := A*h^2
    let U := (h-d)*a*D-(a^2*F-2*a*b*k+b^2*C)
    let V := (h-d)*b*D-(a*b*F-(a*c+b^2)*k+b*c*C)
    let W := (h-d)*c*D-(b^2*F-2*b*c*k+c^2*C)
    let r := A*B*((1+y+h)*(h-d)-H)*((x+h)*(h-d)-h^2)-k^2*d^2
    let N := h^2*(U+W+2*V-(B-2*h)*r)
    let Z := h^2*(A*B*H-k^2)*D-2*h*V-B*W-h^2*r
    h^4*N₀=N ∧ h^4*Z₀=Z

/-- ℓ is the global slack, g−d the local slack and ℓs=K the allocation.
The last inequality is the inverse Gram comparison from the projection. -/
structure Valid (p : Path R) (A B γ ℓ : R) : Prop where
  mass : 0 < p.x+p.y
  conductance : 0 < p.h
  defect : 0 < p.d
  normalized : 0 < p.g
  normalization : (1+p.x+p.y)*p.g=p.x*p.y+p.d
  three : p.d^2+p.d*(p.x*p.y+(p.x+p.y)*p.h) ≤ p.x*p.y*p.h
  slack : p.g-p.d < ℓ
  Kpos : 0 < p.K
  Rpos : 0 < p.R₀
  allocation : ℓ*p.s=p.K
  Kdef : p.K=A*p.x+B*p.y-(A+B+2*γ)*p.d
  Rdef : p.R₀=A*(p.x+p.x^2-p.d)+B*(p.y+p.y^2-p.d)-
    2*γ*(p.x*p.y+p.d)-2*(p.x*p.y-(p.x+p.y)*p.d)
  globalSlack : ℓ=A*B-γ^2
  schur : Schur p.x p.y p.h p.d A B γ p.N p.Z
  mixed : 0 ≤ p.k
  length : 0 < p.T
  determinant : p.δ=p.E*p.G-p.F^2
  detpos : 0 < p.δ
  weight : 0 < p.w
  numerator : p.N=p.w*p.h^2*(p.E+2*p.F+p.G+(2*p.h-B)*p.δ)
  denominator : p.Z=p.w*(1-2*p.h*p.F-B*p.G-p.h^2*p.δ)
  projection : (A+2*p.k+B*(1+p.T))*p.δ ≤ p.T*(p.E+2*p.F+p.G)
  energy : p.G*p.a^2+2*(-p.F-p.h*p.δ)*p.a*p.b+(p.E-B*p.δ)*p.b^2 ≤ p.δ*p.L

private theorem cancel_pos (u v : R) (hu : 0 < u) (hp : 0 < u*v) : 0 < v := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_nonneg (show 0 ≤ u by grind) (show 0 ≤ -v by grind)
  grind

private theorem unscale (h l K Z L N A B u : R) (hh : 0 < h)
    (eq : l*(K*(h^4*Z)-L*(h^4*N)) = h^4*A*B*u) :
    l*(K*Z-L*N) = A*B*u := by
  have h2 := OrderedRing.mul_pos hh hh
  have h4 : 0 < h^4 := by have := OrderedRing.mul_pos h2 h2; grind
  have heq : h^4*(l*(K*Z-L*N)-A*B*u) = 0 := by grind only
  by_cases hp : 0 < l*(K*Z-L*N)-A*B*u
  · have := OrderedRing.mul_pos h4 hp
    grind
  by_cases hn : 0 < -(l*(K*Z-L*N)-A*B*u)
  · have := OrderedRing.mul_pos h4 hn
    grind
  grind

private theorem factor (p : Path R) (A B γ ℓ : R) (hp : Valid p A B γ ℓ) :
    (p.g-p.d)*(p.K*p.Z-ℓ*p.N) =
    A*B*((1+p.x+p.y)*p.K*((p.g-p.d)*(γ-p.g)^2+(ℓ-(p.g-p.d))*(p.g^2+(p.g-p.d))) +
      (p.h*(p.g-p.d)-p.d*p.g)*ℓ*p.R₀) := by
  apply unscale p.h _ _ _ _ _ _ _ _ hp.conductance
  have h := hp.schur
  unfold Schur at h
  dsimp only at h
  rw [h.1, h.2, hp.Kdef, hp.Rdef, hp.globalSlack]
  exact ParallelBudget.budget_identity p.x p.y p.h p.d p.g A B γ
    (by have := hp.normalization; grind only)

theorem path_bound (p : Path R) (A B γ ℓ : R)
    (hA : 0 < A) (hB : 0 < B) (hp : Valid p A B γ ℓ) :
    0 ≤ p.L ∧ 0 ≤ p.s ∧ p.cross^2 ≤ p.s*p.L := by
  obtain ⟨hl,hs⟩ := ParallelBudget.path_slack p.x p.y p.d p.g p.h
    hp.normalization hp.mass hp.conductance hp.defect hp.normalized hp.three
  have hc := ParallelBudget.comparison p.x p.y p.g γ A B p.R₀ ℓ (p.g-p.d)
    p.K p.h p.d p.Z p.N hp.mass hA hB hp.Kpos hp.Rpos hl hp.slack hs (factor p A B γ ℓ hp)
  have hℓ : 0 < ℓ := by have := hp.slack; grind
  have hpos := cancel_pos ℓ p.s hℓ (by rw [hp.allocation]; exact hp.Kpos)
  have hgap : 0 < p.s*p.Z-p.N := by
    apply cancel_pos ℓ _ hℓ
    rw [← hp.allocation] at hc
    grind
  have hcost := PathHilbert.path_cost A B p.k p.T p.h p.E p.F p.G p.δ
    p.w p.N p.Z p.s p.a p.b p.L hA hB hp.mixed hp.length hp.conductance
    hp.determinant hp.detpos hp.weight hpos hp.numerator hp.denominator
    (by grind) hp.projection hp.energy
  obtain ⟨_,_,hL,hb⟩ := hcost
  exact ⟨hL, by grind, by unfold Path.cross; grind⟩

structure Direction (R : Type) where
  paths : List (Path R)
  α : R
  pole : R

def Direction.value (z : Direction R) (M : R) : R :=
  z.pole + sum z.paths Path.L + (M+2)*z.α^2 + 2*z.α*sum z.paths Path.cross

structure Admissible (z : Direction R) (A B γ ℓ M : R) : Prop where
  localData : ∀ p ∈ z.paths, Valid p A B γ ℓ
  total : sum z.paths Path.s ≤ M+2
  poles : 0 ≤ z.pole

theorem direction_nonneg (z : Direction R) (A B γ ℓ M : R)
    (hA : 0 < A) (hB : 0 < B) (hz : Admissible z A B γ ℓ M) :
    0 ≤ z.value M := by
  have h := fun p hp => path_bound p A B γ ℓ hA hB (hz.localData p hp)
  exact ParallelForm.assembled z.paths Path.L Path.cross Path.s z.α M z.pole
    (fun p hp => (h p hp).1) (fun p hp => (h p hp).2.1)
    (fun p hp => (h p hp).2.2) hz.total hz.poles

/-- The list can include the main direction and the coordinate directions
needed for vertices with attachments at both terminals. G omits both
marked edges. Their weights are positive natural numbers. -/
theorem negative_of_expansion [DecidableEq V] {I : Type}
    (G : List (Edge V)) (e f : Edge V) (he : 0 < e.w) (hf : 0 < f.w)
    (A B γ ℓ M : R) (hA : 0 < A) (hB : 0 < B)
    (indices : List I) (weight : I → R) (z : I → Direction R)
    (hw : ∀ i ∈ indices, 0 ≤ weight i)
    (hz : ∀ i ∈ indices, Admissible (z i) A B γ ℓ M)
    (scale : R) (hs : 0 < scale)
    (matching : scale * (Int.cast (ForestPinned.c G f e.a e.b) : R) =
      sum indices (fun i => weight i * (z i).value M)) :
    ForestReduction.Negative e f G := by
  have h : 0 ≤ sum indices (fun i => weight i * (z i).value M) := by
    apply sum_nonneg
    intro i hi
    exact OrderedRing.mul_nonneg (hw i hi)
      (direction_nonneg (z i) A B γ ℓ M hA hB (hz i hi))
  apply (negative_iff_connection G e f he hf).mpr
  apply Classical.byContradiction
  intro bad
  have ht := OrderedRing.neg_intCast_of_neg (R := R) (ForestPinned.c G f e.a e.b) (by omega)
  have hn := OrderedRing.mul_lt_mul_of_pos_left ht hs
  grind

end BundleSign
