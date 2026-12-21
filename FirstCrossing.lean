import RankOneCut

/-!
A first rank-one crossing from a marked network.  The matrix acting on
the three exterior coordinates is the kernel from RankOneCut.
-/
namespace FirstCrossing
open Lean.Grind Std RankOneCut

variable {R : Type} [CommRing R]

def a (x A B C : R) := (x+2)*A + x*(2*x+3)*B + x^3*C
def b (x A B C : R) := x*(2*x+3)*A + x*(4*x^2+2*x-3)*B + x^3*(2*x-3)*C
def d (x A B C : R) := x^3*A + x^3*(2*x-3)*B + x^3*(x^2-4*x+6)*C

theorem kernel (x A B C p q r : R) :
    gain x A B C p q r = a x A B C*p + b x A B C*q + d x A B C*r := by
  unfold gain a b d
  grind only

def output (x u v A B : R) (p q r s t w : R) :=
  form x 1 u v p q r * form x 0 (-A) (-B) s t w -
  form x 0 (-A) (-B) p q r * form x 1 u v s t w

theorem minors (x u v A B : R) :
    output x u v A B 1 0 0 0 1 0 = x^2*a x A B (u*B-v*A) ∧
    output x u v A B 1 0 0 0 0 1 = x^2*b x A B (u*B-v*A) ∧
    output x u v A B 0 1 0 0 0 1 = x^2*d x A B (u*B-v*A) := by
  unfold output form a b d
  grind only

theorem factors (x A B C : R) :
    b x A B C - (4+3*x)*x^2*B =
      x*(2*x+3)*(A-B)+x^3*(B-3*C)+2*x^4*C ∧
    d x A B C + 2*x^3*B =
      x^3*(A-B+2*x*B+((x-2)^2+2)*C) := by
  unfold b d
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem add_nn {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ u+v := by grind

private theorem pow_nn {u : R} {n : Nat} (hu : 0 ≤ u) : 0 ≤ u^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_nonneg ih hu

local macro "nn" : tactic =>
  `(tactic| (repeat' first
               | assumption
               | apply add_nn
               | apply OrderedRing.mul_nonneg
               | apply pow_nn
               | exact OrderedRing.ofNat_nonneg _))

theorem bounds (x A B C : R) (hx : 0 ≤ x)
    (hA : B ≤ A) (hB : 3*C ≤ B) (hC : 0 ≤ C) :
    0 ≤ a x A B C ∧ 0 ≤ b x A B C ∧ 0 ≤ b x A B C + d x A B C := by
  have ha : 0 ≤ A := by grind
  have hb : 0 ≤ B := by grind
  have h1 : 0 ≤ A-B := by grind
  have h2 : 0 ≤ B-3*C := by grind
  obtain ⟨h3,h4⟩ := factors x A B C
  have h5 : 0 ≤ (x-2)^2 := OrderedRing.sq_nonneg
  have h6 : 0 ≤ x*(2*x+3)*(A-B)+x^3*(B-3*C)+2*x^4*C := by nn
  have h7 : 0 ≤ x^3*(A-B+2*x*B+((x-2)^2+2)*C) := by nn
  have h8 : 0 ≤ (4+x)*x^2*B := by nn
  have h9 : 0 ≤ 2*x^3*B := by nn
  constructor
  · unfold a
    nn
  · rw [← h3] at h6
    rw [← h4] at h7
    have hh : (4+3*x)*x^2*B = (4+x)*x^2*B + 2*x^3*B := by grind only
    rw [hh] at h6
    clear h3 h4 h5 hh h1 h2 ha hb hA hB hC hx
    grind

theorem count (k d f b n : Nat)
    (hd : 3 ≤ d) (hf : 3 ≤ f) (hb : 3*(k-1) ≤ b)
    (hc : d+b+f ≤ n) (hn : n ≤ 3*k+3) :
    d=3 ∧ f=3 ∧ b=3*(k-1) ∧ n=3*k+3 := by omega

end FirstCrossing
