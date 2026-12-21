import LinkReduction

/-! Forgetting one terminal and propagating signs from the origin.
The graph-specific inequalities are explicit hypotheses. -/
namespace BoundaryTests
open Lean.Grind Std
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1200000

def numerator (E X U V B : R) := E*(1+X)+V*X-U^2+B

theorem increment (E X U V B g t : R) :
    numerator E (X+t) (U+g*t) (V+g*t) B =
    numerator E X U V B + t*(E+V+g*X-2*g*U) + g*(1-g)*t^2 := by
  unfold numerator
  grind only

theorem correction (E X U V B g : R) :
    numerator E X U V B + g*(1-g)*(1+X)^2 -
    (1+X)*(E+V+g*X-2*g*U) =
    B+U-V+(g*(1+X)-U)*(1-(g*(1+X)-U)) := by
  unfold numerator
  grind only

theorem promoted (E X U V g : R) :
    E+V+g*X-2*g*U-g*(1-g)*(1+X)=
    E+V-2*g*U+g^2*X-g*(1-g) := by grind only

theorem conditional (t r X v U h : R) (hu : (1+r)*U=X+t*(X+v))
    (hh : (1+r)*h=(1+t)*(1+X)-(1+r)*U) :
    (1+r)*h=1+t-t*v := by grind only

theorem double_split (a b c d u v s t : R) :
    a + (s-u)*b + (t-v)*c + (s-u)*(t-v)*d =
    (a-u*b-v*c+u*v*d)+s*(b-v*d)+t*(c-u*d)+s*t*d := by grind only

variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R]

theorem lower (t v : R) (ht : 0 ≤ t) (hv : (1+t)*v ≤ 4) :
    0 ≤ 1+t-t*v := by
  by_cases h : 0 ≤ 1+t-t*v
  · exact h
  have := OrderedRing.mul_pos (show 0 < 1+t by grind) (show 0 < -(1+t-t*v) by grind)
  have := OrderedRing.mul_nonneg ht (show 0 ≤ 4-(1+t)*v by grind)
  have : 0 ≤ (1-t)^2 := OrderedRing.sq_nonneg
  grind

theorem upper (r a v : R) (ha : 0 < a) (hr : 0 < r) (hv : (r+a)*v ≤ 4*r) :
    1-a+a*v ≤ 1+r := by
  by_cases h : 1-a+a*v ≤ 1+r
  · exact h
  have := OrderedRing.mul_pos (show 0 < r+a by grind) (show 0 < a*v-a-r by grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ 4*r-(r+a)*v by grind)
  have : 0 ≤ (r-a)^2 := OrderedRing.sq_nonneg
  grind

/-- One step for an actual quadratic, including the vanishing mixed correction. -/
theorem step (a m c₀ c₁ c₂ g δ h x : R)
    (ha : 0 < a) (hm : 0 < m) (hg : 0 ≤ g)
    (hd : 0 ≤ δ) (hl : 0 ≤ h) (hu : h ≤ 1) (hx : 0 ≤ x)
    (eq : m*a*c₁ = a^2*c₀ + m^2*c₂ + a^2*(δ+h*(1-h))*g) :
    0 ≤ c₀ → 0 ≤ c₂ → 0 ≤ c₀+x*c₁+x^2*c₂ :=
  fun h₀ h₂ => LinkReduction.nonnegative a m c₀ c₁ c₂ g δ h x ha hm h₀ h₂ hg hd hl hu hx eq

variable {ι X : Type}

/-- A list of successive resets. No commutativity of the operations is needed. -/
def reset (zero : ι → X → X) (x : X) : List ι → X
  | [] => x
  | i :: l => reset zero (zero i x) l

omit [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R] in
theorem propagate (F : X → R) (L : ι → X → R) (zero : ι → X → X)
    (base : ∀ i x, 0 ≤ F (zero i x) → 0 ≤ L i x → 0 ≤ F x)
    (mixed : ∀ i j x, 0 ≤ L i (zero j x) → 0 ≤ L i x)
    (l : List ι) (x : X)
    (h : 0 ≤ F (reset zero x l)) (hl : ∀ i, 0 ≤ L i (reset zero x l)) :
    0 ≤ F x ∧ ∀ i, 0 ≤ L i x := by
  induction l generalizing x with
  | nil => exact ⟨h,hl⟩
  | cons j l ih =>
    obtain ⟨hf,hg⟩ := ih (zero j x) h hl
    have carry : ∀ i, 0 ≤ L i x := fun i => mixed i j x (hg i)
    exact ⟨base j x hf (carry j),carry⟩

omit [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R] in
theorem five (F : X → R) (L : Fin 4 → X → R) (zero : Fin 4 → X → X)
    (base : ∀ i x, 0 ≤ F (zero i x) → 0 ≤ L i x → 0 ≤ F x)
    (mixed : ∀ i j x, 0 ≤ L i (zero j x) → 0 ≤ L i x)
    (x : X) (h : 0 ≤ F (reset zero x [0,1,2,3]))
    (hl : ∀ i, 0 ≤ L i (reset zero x [0,1,2,3])) :
    0 ≤ F x :=
  (propagate F L zero base mixed [0,1,2,3] x h hl).1

end BoundaryTests
