import Energy

/-!
# The cactus correction as a sum of squares

The data consist of finitely many phase choices, their weights, and an
orthonormal family of real-valued characters. The identity holds over any
field. Ordering is used only to deduce its sign. No completeness assumption
on the characters is needed.
-/

namespace CactusEnergy
open Lean.Grind Std ForestEnergy

variable {R I Ω : Type} [Field R] [DecidableEq I]

def average (W : List Ω) (w f : Ω → R) := total W (fun ε => w ε * f ε)

def series (S : List I) (χ : I → Ω → R) (a : I → R) (ε : Ω) :=
  total S (fun i => a i * χ i ε)

def Orthonormal (W : List Ω) (w : Ω → R) (S : List I) (χ : I → Ω → R) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S,
    average W w (fun ε => χ i ε * χ j ε) = if i = j then 1 else 0

private theorem delta_sum (S : List I) (i : I) (a : I → R) (hs : S.Nodup) :
    total S (fun j => a j * (if i = j then 1 else 0)) =
      if i ∈ S then a i else 0 := by
  induction S with
  | nil => simp [total]
  | cons j S ih =>
    obtain ⟨hn, hs⟩ := List.nodup_cons.mp hs
    have h := ih hs
    unfold total at *
    simp only [List.map_cons, List.sum_cons, List.mem_cons] at *
    rw [h]
    split <;> split <;> split <;> grind

omit [DecidableEq I] in
private theorem contract (W : List Ω) (w : Ω → R) (S : List I)
    (χ : I → Ω → R) (a : I → R) (f : Ω → R) :
    average W w (fun ε => f ε * series S χ a ε) =
      total S (fun i => a i * average W w (fun ε => f ε * χ i ε)) := by
  unfold average series
  simp only [← total_mul]
  rw [total_swap W S]
  apply total_congr
  intro i _
  apply total_congr
  intro ε _
  grind only

theorem parseval (W : List Ω) (w : Ω → R) (S : List I)
    (χ : I → Ω → R) (hs : S.Nodup) (ho : Orthonormal W w S χ) (a b : I → R) :
    average W w (fun ε => series S χ a ε * series S χ b ε) =
      total S (fun i => a i * b i) := by
  rw [contract]
  apply total_congr
  intro i hi
  have h : average W w (fun ε => series S χ a ε * χ i ε) = a i := by
    calc
      _ = average W w (fun ε => χ i ε * series S χ a ε) := by
        unfold average
        apply total_congr
        intro ε _
        grind only
      _ = total S (fun j => a j * (if i = j then 1 else 0)) := by
        rw [contract]
        apply total_congr
        intro j hj
        rw [ho i hi j hj]
      _ = a i := by rw [delta_sum S i a hs, ite_eq_left hi]
  rw [h]
  grind only

/-- The inputs a,b,c,d are the contractions of u,v with y and then p. -/
def correction (W : List Ω) (w : Ω → R) (S : List I)
    (χ : I → Ω → R) (a b c d : I → R) :=
  average W w (fun ε =>
    (series S χ (fun i => a i*d i + b i*c i) ε)^2 -
    series S χ (fun i => 2*a i*b i) ε * series S χ (fun i => 2*c i*d i) ε)

theorem correction_eq (W : List Ω) (w : Ω → R) (S : List I)
    (χ : I → Ω → R) (hs : S.Nodup) (ho : Orthonormal W w S χ) (a b c d : I → R) :
    correction W w S χ a b c d = total S (fun i => (a i*d i - b i*c i)^2) := by
  have h (f g h : Ω → R) :
      average W w (fun ε => (f ε)^2 - g ε * h ε) =
      average W w (fun ε => f ε * f ε) - average W w (fun ε => g ε * h ε) := by
    unfold average
    rw [← total_sub]
    apply total_congr
    intro ε _
    grind only
  unfold correction
  rw [h, parseval W w S χ hs ho, parseval W w S χ hs ho, ← total_sub]
  apply total_congr
  intro i _
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem correction_nonneg (W : List Ω) (w : Ω → R) (S : List I)
    (χ : I → Ω → R) (hs : S.Nodup) (ho : Orthonormal W w S χ) (a b c d : I → R) :
    0 ≤ correction W w S χ a b c d := by
  rw [correction_eq W w S χ hs ho]
  exact total_nonneg S _ (fun _ _ => OrderedRing.sq_nonneg)

end CactusEnergy
