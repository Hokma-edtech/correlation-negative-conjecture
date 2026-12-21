import Mixture

/-!
# Three two-edge paths with six free attachment weights

The poles are 0,1. The other marked edge joins 2,3. Each pole has
one unit edge to each of 4,5,6. The six attachment activities are
a,b,c from 2 and d,e,f from 3. We compute the four masses by
deletion and contraction in the graph and separate three squares.
-/

namespace ThreePaths
open ForestReduction ForestMixture

def graph (a b c d e f : Nat) : List (Edge Nat) :=
  [⟨0,4,1⟩,⟨0,5,1⟩,⟨0,6,1⟩,⟨1,4,1⟩,⟨1,5,1⟩,⟨1,6,1⟩,
   ⟨3,6,f⟩,⟨3,5,e⟩,⟨3,4,d⟩,⟨2,6,c⟩,⟨2,5,b⟩,⟨2,4,a⟩]

private inductive Tree where
  | leaf : Masses → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq

private def combine : Tree → List Nat → Masses
  | .leaf X, _ => X
  | .fork u v, p :: ps => (combine u ps).mix (combine v ps) 1 p
  | .fork _ _, [] => Masses.zero

private def unitSteps : List (Step Nat) :=
  [⟨1,6,1,1⟩,⟨1,5,1,1⟩,⟨1,4,1,1⟩,⟨0,6,1,1⟩,⟨0,5,1,1⟩,⟨0,4,1,1⟩]

private def enumerate : List (Nat × Nat) → (Nat → Nat) → Tree
  | [], labels => .leaf (evaluate ⟨0,1,1⟩ ⟨2,3,1⟩ unitSteps labels)
  | (i,j) :: l, labels =>
    .fork (enumerate l labels)
      (if labels i = labels j then .leaf Masses.zero
       else enumerate l (merge labels ⟨i,j,1⟩))

private def steps : List (Nat × Nat) → List Nat → List (Step Nat)
  | (i,j) :: l, w :: ws => ⟨i,j,1,w⟩ :: steps l ws
  | _, _ => unitSteps

private theorem marks (x y : Nat) (l : List (Step Nat)) (c : Nat → Nat) :
    evaluate ⟨0,1,x⟩ ⟨2,3,y⟩ l c = evaluate ⟨0,1,1⟩ ⟨2,3,1⟩ l c := by
  induction l generalizing c with
  | nil => rfl
  | cons z l ih => simp only [evaluate, ih]

private theorem correct (l : List (Nat × Nat)) (ws : List Nat) (labels : Nat → Nat)
    (hlen : ws.length = l.length) :
    evaluate ⟨0,1,1⟩ ⟨2,3,1⟩ (steps l ws) labels = combine (enumerate l labels) ws := by
  induction l generalizing labels ws with
  | nil => cases ws <;> rfl
  | cons z l ih =>
    obtain ⟨i,j⟩ := z
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      have h := Nat.succ.inj hlen
      simp only [steps, evaluate, enumerate, combine, ih ws _ h]
      split <;> rfl

private def attachments : List (Nat × Nat) :=
  [(2,4),(2,5),(2,6),(3,4),(3,5),(3,6)]

/-- Each leaf gives the four masses on the remaining unit edges. -/
private def certificate : Tree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.leaf ⟨54,27,54,27⟩)
              (.leaf ⟨54,27,54,27⟩))
            (.fork (.leaf ⟨54,27,54,27⟩)
              (.leaf ⟨32,15,32,15⟩)))
          (.fork (.fork (.leaf ⟨54,27,54,27⟩)
              (.leaf ⟨32,15,32,15⟩))
            (.fork (.leaf ⟨32,15,32,15⟩)
              (.leaf ⟨16,7,16,7⟩))))
        (.fork (.fork (.fork (.leaf ⟨54,27,54,27⟩)
              (.leaf ⟨54,27,0,0⟩))
            (.fork (.leaf ⟨54,27,32,15⟩)
              (.leaf ⟨32,15,0,0⟩)))
          (.fork (.fork (.leaf ⟨54,27,32,15⟩)
              (.leaf ⟨32,15,0,0⟩))
            (.fork (.leaf ⟨32,15,16,7⟩)
              (.leaf ⟨16,7,0,0⟩)))))
      (.fork (.fork (.fork (.fork (.leaf ⟨54,27,54,27⟩)
              (.leaf ⟨54,27,32,15⟩))
            (.fork (.leaf ⟨54,27,0,0⟩)
              (.leaf ⟨32,15,0,0⟩)))
          (.fork (.fork (.leaf ⟨54,27,32,15⟩)
              (.leaf ⟨32,15,16,7⟩))
            (.fork (.leaf ⟨32,15,0,0⟩)
              (.leaf ⟨16,7,0,0⟩))))
        (.fork (.fork (.fork (.leaf ⟨32,15,32,15⟩)
              (.leaf ⟨32,15,0,0⟩))
            (.fork (.leaf ⟨32,15,0,0⟩)
              (.leaf ⟨0,0,0,0⟩)))
          (.fork (.fork (.leaf ⟨32,15,16,7⟩)
              (.leaf ⟨16,7,0,0⟩))
            (.fork (.leaf ⟨16,7,0,0⟩)
              (.leaf ⟨0,0,0,0⟩))))))
    (.fork (.fork (.fork (.fork (.fork (.leaf ⟨54,27,54,27⟩)
              (.leaf ⟨54,27,32,15⟩))
            (.fork (.leaf ⟨54,27,32,15⟩)
              (.leaf ⟨32,15,16,7⟩)))
          (.fork (.fork (.leaf ⟨54,27,0,0⟩)
              (.leaf ⟨32,15,0,0⟩))
            (.fork (.leaf ⟨32,15,0,0⟩)
              (.leaf ⟨16,7,0,0⟩))))
        (.fork (.fork (.fork (.leaf ⟨32,15,32,15⟩)
              (.leaf ⟨32,15,0,0⟩))
            (.fork (.leaf ⟨32,15,16,7⟩)
              (.leaf ⟨16,7,0,0⟩)))
          (.fork (.fork (.leaf ⟨32,15,0,0⟩)
              (.leaf ⟨0,0,0,0⟩))
            (.fork (.leaf ⟨16,7,0,0⟩)
              (.leaf ⟨0,0,0,0⟩)))))
      (.fork (.fork (.fork (.fork (.leaf ⟨32,15,32,15⟩)
              (.leaf ⟨32,15,16,7⟩))
            (.fork (.leaf ⟨32,15,0,0⟩)
              (.leaf ⟨16,7,0,0⟩)))
          (.fork (.fork (.leaf ⟨32,15,0,0⟩)
              (.leaf ⟨16,7,0,0⟩))
            (.leaf Masses.zero)))
        (.fork (.fork (.fork (.leaf ⟨16,7,16,7⟩)
              (.leaf ⟨16,7,0,0⟩))
            (.fork (.leaf ⟨16,7,0,0⟩)
              (.leaf ⟨0,0,0,0⟩)))
          (.fork (.fork (.leaf ⟨16,7,0,0⟩)
              (.leaf ⟨0,0,0,0⟩))
            (.leaf Masses.zero))))))

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem checked : enumerate attachments id = certificate := by decide +kernel

def table (a b c d e f : Nat) := combine certificate [a,b,c,d,e,f]

theorem enumeration (a b c d e f x y : Nat) :
    evaluate ⟨0,1,x⟩ ⟨2,3,y⟩ ((graph a b c d e f).reverse.map ordinary) id =
      table a b c d e f := by
  rw [marks, table, ← checked]
  exact correct attachments [a,b,c,d,e,f] id rfl

/-- All entries are nonnegative by construction in the natural numbers. -/
def residual (a b c d e f : Nat) : Nat :=
    16*a^2*b^2*f +
    16*a^2*b*e*f +
    54*a^2*b*f +
    16*a^2*c^2*e +
    16*a^2*c*e*f +
    54*a^2*c*e +
    108*a^2*e*f +
    54*a^2*e +
    54*a^2*f +
    16*a*b^2*d*f +
    54*a*b^2*f +
    16*a*b*c*d*e +
    16*a*b*c*d*f +
    16*a*b*c*e*f +
    16*a*b*d*e*f +
    16*a*b*d*f^2 +
    16*a*b*e*f^2 +
    108*a*b*f^2 +
    108*a*b*f +
    16*a*c^2*d*e +
    54*a*c^2*e +
    16*a*c*d*e^2 +
    16*a*c*d*e*f +
    16*a*c*e^2*f +
    108*a*c*e^2 +
    108*a*c*e +
    16*a*e^2*f^2 +
    54*a*e^2*f +
    54*a*e^2 +
    54*a*e*f^2 +
    108*a*e*f +
    54*a*e +
    54*a*f^2 +
    54*a*f +
    16*b^2*c^2*d +
    16*b^2*c*d*f +
    54*b^2*c*d +
    108*b^2*d*f +
    54*b^2*d +
    54*b^2*f +
    16*b*c^2*d*e +
    54*b*c^2*d +
    16*b*c*d^2*e +
    16*b*c*d^2*f +
    108*b*c*d^2 +
    16*b*c*d*e*f +
    108*b*c*d +
    16*b*d^2*f^2 +
    54*b*d^2*f +
    54*b*d^2 +
    54*b*d*f^2 +
    108*b*d*f +
    54*b*d +
    54*b*f^2 +
    54*b*f +
    108*c^2*d*e +
    54*c^2*d +
    54*c^2*e +
    16*c*d^2*e^2 +
    54*c*d^2*e +
    54*c*d^2 +
    54*c*d*e^2 +
    108*c*d*e +
    54*c*d +
    54*c*e^2 +
    54*c*e

def square (s t u v w : Nat) : Int :=
  ((54+54*w+8*w^2 : Nat) : Int)*((s:Int)*v-(t:Int)*u)^2

theorem expansion (a b c d e f : Nat) :
    (table a b c d e f).delta = (residual a b c d e f : Int) +
      square a b d e (c+f) + square b c e f (a+d) + square c a f d (b+e) := by
  unfold table certificate residual Masses.delta square
  simp only [combine, Masses.zero, Masses.mix, Int.natCast_mul, Int.natCast_add, Int.natCast_pow]
  grind only

private theorem square_nonneg (s t u v w : Nat) : 0 ≤ square s t u v w :=
  Int.mul_nonneg (Int.natCast_nonneg _) (Int.sq_nonneg _)

private theorem zero_weight (G : List (Edge Nat)) (e f : Edge Nat)
    (h : e.w = 0 ∨ f.w = 0) : Negative e f G := by
  unfold Negative
  change mass (extensions e f (forests G)) _ * total (extensions e f (forests G)) ≤
    mass (extensions e f (forests G)) _ * mass (extensions e f (forests G)) _
  rw [(deletion_counts e f (forests G)).2.2.2]
  rcases h with h | h <;> simp [h]

private theorem positive_marks (a b c d e f x y : Nat) (hx : 0 < x) (hy : 0 < y) :
    Negative ⟨0,1,x⟩ ⟨2,3,y⟩ (graph a b c d e f) := by
  rw [negative_iff_evaluate _ _ _ hx hy, enumeration, expansion]
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.natCast_nonneg _)
    (square_nonneg ..)) (square_nonneg ..)) (square_nonneg ..)

theorem negative (a b c d e f x y : Nat) :
    Negative ⟨0,1,x⟩ ⟨2,3,y⟩ (graph a b c d e f) := by
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · exact positive_marks a b c d e f x y hx hy
    · exact zero_weight _ _ _ (Or.inr (show y = 0 by omega))
  · exact zero_weight _ _ _ (Or.inl (show x = 0 by omega))

end ThreePaths
