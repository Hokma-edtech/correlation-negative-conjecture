import Std

/-!
Split a star after fixing a forest on the exterior vertices.
The list records the sums of the two attachment rows on each tree.
The identities use no divisions and hold for any number of trees.
-/
namespace ShiftIdentity
open Lean.Grind
set_option maxHeartbeats 1500000

variable {K : Type} [CommRing K]

/-- The two original rows are M and Y. -/
structure Part (K : Type) where
  m : K
  y : K

def total : List (Part K) → K
  | [] => 0
  | p :: l => p.y + total l

/-- The merged star, with row M + Y. -/
def T : List (Part K) → K
  | [] => 1
  | p :: l => (1+p.m+p.y)*T l

/-- First directional derivative of T along Y. -/
def D : List (Part K) → K
  | [] => 0
  | p :: l => (1+p.m+p.y)*D l + p.y*T l

/-- Second directional derivative, with the two probes ordered. -/
def E : List (Part K) → K
  | [] => 0
  | p :: l => (1+p.m+p.y)*E l + 2*p.y*D l

/-- Two centres have rows M+(1-u)Y and uY. The edge between them
has activity z. At most one exterior tree can meet both centres,
and then the edge between the centres must be absent. -/
def A (u z : K) : List (Part K) → K
  | [] => 1+z
  | p :: l => (1+p.m+p.y)*A u z l + (p.m+(1-u)*p.y)*(u*p.y)*T l

/-- Derivative of A when the first centre gains the row Y. -/
def B (u z : K) : List (Part K) → K
  | [] => 0
  | p :: l => (1+p.m+p.y)*B u z l + p.y*A u z l +
      (p.m+(1-u)*p.y)*(u*p.y)*D l + p.y*(u*p.y)*T l

def scale (u z h y : K) := 1+h-u^2*(1+z)+u*(1-u)*y

theorem resplit (u z h : K) (l : List (Part K)) :
    A u h l = u^2*A 1 z l + scale u z h (total l)*T l + u*(u-1)*D l := by
  induction l with
  | nil => simp only [A, total, T, D, scale]; grind only
  | cons p l ih =>
    simp only [A, total, T, D]
    rw [ih]
    unfold scale
    grind only

theorem resplit_probe (u z h : K) (l : List (Part K)) :
    B u h l = u^2*B 1 z l + scale u z h (total l)*D l + u*(u-1)*E l := by
  induction l with
  | nil => simp only [B, D, E]; grind only
  | cons p l ih =>
    simp only [B, total, D, E]
    rw [ih, resplit u z h l]
    unfold scale
    grind only

def kappa (s z y : K) := (1+s)^2*z + s*(1+s)*y - s^2

theorem shift (s z : K) (l : List (Part K)) :
    A (1+s) 0 l + kappa s z (total l)*T l =
    (1+s)^2*A 1 z l + (1+s)*s*(D l-2*T l) := by
  rw [resplit (1+s) z 0 l]
  unfold scale kappa
  grind only

theorem shift_probe (s z : K) (l : List (Part K)) :
    (1+s)^2*B 1 z l - 2*s*(1+s)*D l + s*(1+s)*E l =
    B (1+s) 0 l + kappa s z (total l)*D l := by
  rw [resplit_probe (1+s) z 0 l]
  unfold scale kappa
  grind only

theorem add_link (u z : K) (l : List (Part K)) :
    A u z l = A u 0 l + z*T l ∧ B u z l = B u 0 l + z*D l := by
  induction l with
  | nil => simp only [A, B, T, D]; grind only
  | cons p l ih =>
    simp only [A, B, T, D]
    rw [ih.1, ih.2]
    grind only

/-- The weights may count either forests omitting the opposite mark
or forests containing it, with the mark's own activity removed. -/
def mass (f : List (Part K) → K) : List (K × List (Part K)) → K
  | [] => 0
  | (w, l) :: rest => w*f l + mass f rest

/-- Summation over arbitrary exterior forests preserves both formulas
because the total of the attachment row is independent of the partition. -/
theorem aggregate (s z y : K) (L : List (K × List (Part K)))
    (hy : ∀ p ∈ L, total p.2 = y) :
    mass (A (1+s) 0) L + kappa s z y*mass T L =
      (1+s)^2*mass (A 1 z) L + (1+s)*s*(mass D L-2*mass T L) ∧
    (1+s)^2*mass (B 1 z) L - 2*s*(1+s)*mass D L + s*(1+s)*mass E L =
      mass (B (1+s) 0) L + kappa s z y*mass D L := by
  induction L with
  | nil => simp only [mass]; grind only
  | cons p L ih =>
    obtain ⟨w, l⟩ := p
    have ey : total l = y := hy _ (List.mem_cons_self)
    have a := shift s z l
    have b := shift_probe s z l
    rw [ey] at a b
    obtain ⟨c, d⟩ := ih (fun p hp => hy p (List.mem_cons_of_mem _ hp))
    simp only [mass]
    constructor
    · have := congrArg (fun x => w*x) a
      clear a b d ih
      grind only
    · have := congrArg (fun x => w*x) b
      clear a b c ih
      grind only

end ShiftIdentity
