import IntegerCriterion

/-!
# A graph on which a negative middle coefficient is unavoidable

The marked edges are 01 and 23. The background has weights k on
03 and 12, one on 13, and a variable activity t on 02.
-/
namespace CrossSquare
open ForestReduction ForestMixture

def e : Edge Nat := ⟨0,1,1⟩
def f : Edge Nat := ⟨2,3,1⟩
def g (t : Nat) : Edge Nat := ⟨0,2,t⟩
def H (k : Nat) : List (Edge Nat) := [⟨0,3,k⟩, ⟨1,2,k⟩, ⟨1,3,1⟩]
def X (k : Nat) : Masses := counts e f (H k)
def Y (k : Nat) : Masses := contracted e f (g 1) (H k)

private theorem terminal_eq (a b : Edge Nat) (c : Nat → Nat) :
    terminal a b c =
    let s : State Nat := ⟨c,[],1⟩
    ⟨1, if apart a s then 1 else 0, if apart b s then 1 else 0,
      if joint a b s then 1 else 0⟩ := rfl

set_option maxHeartbeats 1200000 in
theorem tables (k : Nat) :
    X k = ⟨2*(k+1)^2, (k+1)*(k+2), (k+1)*(k+2), 2*(k+1)⟩ ∧
    Y k = ⟨k^2+4*k+2, k+2, k+2, 1⟩ := by
  unfold X Y contracted counts
  rw [← evaluate_ordinary, ← evaluate_ordinary]
  simp [e,f,g,H,relabel,merge,ordinary,Step.edge,evaluate,terminal_eq,
        apart,joint,crossed,Masses.mix,Masses.zero]
  all_goals grind

theorem coefficients (k : Nat) :
    (X k).delta = (k : Int)^2*(k+1)^2 ∧
    (X k).middle (Y k) = 2-2*(k : Int)^2 ∧ (Y k).delta = 2 := by
  rw [(tables k).1, (tables k).2]
  simp [Masses.delta,Masses.middle]
  all_goals grind

theorem critical (k : Nat) (hk : 2 ≤ k) :
    (X k).middle (Y k) < 0 ∧
    (X k).middle (Y k) ^ 2 < 4*(X k).delta*(Y k).delta := by
  obtain ⟨h1,h2,h3⟩ := coefficients k
  rw [h1,h2,h3]
  have h : (2 : Int) ≤ k := by omega
  have hsq := Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg k)
  have hc := Int.mul_nonneg (Int.sq_nonneg (k : Int)) (Int.natCast_nonneg k)
  have hd := Int.sq_nonneg ((k : Int)*k)
  grind

end CrossSquare
