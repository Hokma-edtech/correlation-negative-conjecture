import Energy

/-!
# Direct quadratic-form version of the energy and root comparison

The operator witnesses are the resolvents applied to the lifted test
vectors. This file takes their defining linear equations as inputs.
No positive definiteness of the two Schur products is required.
-/
namespace ForestEnergy
open Lean.Grind Std

variable {R : Type} [Field R] {I J : Type}
  [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Cost after writing x−y = diag(r)c. -/
def cost (L : List I) (M : List J) (f : I → J → R) (r c : I → R) :=
  total L (fun i => r i * (c i)^2 * dot M (f i) (f i))

def U (M : List J) (f ξ : I → J → R) (i : I) := dot M (f i) (ξ i)

theorem dual_cost (L : List I) (M : List J) (f ξ : I → J → R) (r c x y : I → R)
    (hr : ∀ i ∈ L, 0 ≤ r i) (he : ∀ i ∈ L, x i-y i = r i*c i) :
    0 ≤ addedEnergy L M ξ r - 2*(dot L x (U M f ξ) - dot L y (U M f ξ))
            + cost L M f r c := by
  have h : 0 ≤ total L (fun i => r i * total M (fun j => (ξ i j - c i*f i j)^2)) := by
    apply total_nonneg
    intro i hi
    exact OrderedRing.mul_nonneg (hr i hi)
      (total_nonneg _ _ (fun _ _ => OrderedRing.sq_nonneg))
  unfold addedEnergy cost
  change 0 ≤ _ - 2*(total L (fun i => x i * U M f ξ i)
    - total L (fun i => y i * U M f ξ i)) + _
  rw [← total_sub, ← total_mul, ← total_sub, ← total_add]
  suffices ht : total L (fun i => r i * total M (fun j => (ξ i j - c i*f i j)^2)) =
      total L (fun i => r i * dot M (ξ i) (ξ i) -
        2*(x i * U M f ξ i - y i * U M f ξ i) + r i * (c i)^2 * dot M (f i) (f i)) by
    rw [← ht]
    exact h
  apply total_congr
  intro i hi
  rw [dot_square]
  unfold U
  have heq := he i hi
  grind only

theorem kinetic (L : List I) (M : List J) (B : (I → J → R) → I → J → R)
    (hB : PositiveOperator L M B) (ξ η : I → J → R) :
    2*inner L M ξ (B η) ≤ inner L M ξ (B ξ) + inner L M η (B η) := by
  have hp := hB.nonneg (fun i j => ξ i j - η i j)
  have h : inner L M (fun i j => ξ i j-η i j) (B (fun i j => ξ i j-η i j)) =
      inner L M ξ (B ξ) + inner L M η (B η) -
      (inner L M ξ (B η) + inner L M η (B ξ)) := by
    unfold inner dot
    rw [← total_add, ← total_add, ← total_sub]
    apply total_congr
    intro i _
    rw [← total_add, ← total_add, ← total_sub]
    apply total_congr
    intro j _
    rw [hB.sub]
    grind only
  rw [h,← hB.symmetric ξ η] at hp
  grind

/-- When Bξ + diag(r)ξ = Uᵀx and Bη = Uᵀy, the unmarked energy for y
plus the diagonal mark cost bounds xᵀUξ. The latter is xᵀCx for the
marked Schur product C. The input A may be any upper bound on yᵀUη. -/
theorem direct_comparison (L : List I) (M : List J)
    (B : (I → J → R) → I → J → R) (hB : PositiveOperator L M B)
    (f ξ η : I → J → R) (r c x y : I → R) (A : R)
    (hr : ∀ i ∈ L, 0 ≤ r i) (he : ∀ i ∈ L, x i-y i = r i*c i)
    (hx : ∀ i ∈ L, ∀ j ∈ M, B ξ i j + r i*ξ i j = x i*f i j)
    (hy : ∀ i ∈ L, ∀ j ∈ M, B η i j = y i*f i j)
    (hA : dot L y (U M f η) ≤ A) :
    dot L x (U M f ξ) ≤ A + cost L M f r c := by
  have hxx : inner L M ξ (B ξ) + addedEnergy L M ξ r = dot L x (U M f ξ) := by
    rw [← dual_pairing L M f ξ (fun i j => B ξ i j + r i * ξ i j)
      (U M f ξ) x (fun _ _ => rfl) hx]
    have hs : ∀ a b c : R, a*(b+c*a) = a*b + c*(a*a) := by intros; grind only
    simp only [inner,dot,addedEnergy,hs,total_add,total_mul]
  have hyy := dual_pairing L M f η (B η) (U M f η) y (fun _ _ => rfl) hy
  have hxy := dual_pairing L M f ξ (B η) (U M f ξ) y (fun _ _ => rfl) hy
  have hc := dual_cost L M f ξ r c x y hr he
  have hp := kinetic L M B hB ξ η
  grind


/- Linear and quadratic coefficients of the shifted reduced estimate.
V=vᵀy, X=hᵀx, Y=hᵀy, H=hᵀr′, c=vᵀr′. The first bracket uses
R_* r′ = v−h, the second uses diag(h/r′). -/
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem shift_identity (A D C V X Y H c t : R) :
    (A+2*t*(V-Y)+t^2*(c-H)) + (D-2*t*(X-Y)+t^2*H) - C =
      A+D-C + 2*t*(V-X)+c*t^2 := by
  grind only

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem lift_identity (A D C V X c g r x y l t : R)
    (hg : g = 1+r+c) (ht : g*t = x+X) (hl : x-y = r*l) :
    (y+V)^2+A+D+r*l^2 - (g*t^2+C) =
      (A+D-C + 2*t*(V-X)+c*t^2) + (y+V-t)^2 + r*(l-t)^2 := by
  grind only

/-- Direct lifting from every shift of the reduced estimate to the full
strong inequality. Write x−y = r l at the root. In particular the proof
does not divide by the root mark, even when it is zero. -/
theorem root_lift (A D C V X c g r x y l : R)
    (hg : g = 1+r+c) (hpos : 0 < g) (hr : 0 ≤ r) (hl : x-y = r*l)
    (h : ∀ t : R, 0 ≤ A+D-C + 2*t*(V-X)+c*t^2) :
    (x+X)^2/g+C ≤ (y+V)^2+A+D+r*l^2 := by
  let t := (x+X)/g
  have ht : g*t = x+X := by
    have hh : t*g = x+X := Field.div_mul_cancel (by grind)
    grind only
  have ht' : (x+X)^2/g = g*t^2 := by
    have he := Field.div_mul_cancel (x := (x+X)^2) (y := g) (by grind)
    have hm := Field.mul_inv_cancel (a := g) (by grind)
    calc
      _ = ((x+X)^2/g*g)*g⁻¹ := by grind only
      _ = (x+X)^2*g⁻¹ := by rw [he]
      _ = g*t^2 := by rw [← ht]; grind only
  have h1 := h t
  have h2 : 0 ≤ (y+V-t)^2 := OrderedRing.sq_nonneg
  have h3 : 0 ≤ r*(l-t)^2 := OrderedRing.mul_nonneg hr OrderedRing.sq_nonneg
  have he := lift_identity A D C V X c g r x y l t hg ht hl
  rw [ht']
  grind


/-- A single scalar comparison suffices for equal full test vectors.
The shift t is determined by the root coordinate x. -/
theorem directional_lift (A C V X c g r x t : R)
    (hg : g = 1+r+c) (hr : 0 ≤ r) (ht : g*t=x+X)
    (h : C ≤ A+2*t*(V-X)+c*t^2) :
    g*t^2+C ≤ (x+V)^2+A := by
  have he := lift_identity A 0 C V X c g r x x 0 t hg ht (by grind only)
  have hs : 0 ≤ (x+V-t)^2 := OrderedRing.sq_nonneg
  have hs' : 0 ≤ r*(0-t)^2 := OrderedRing.mul_nonneg hr OrderedRing.sq_nonneg
  grind

/-- Combine the resolvent energy comparison with the single directional
bound on R_*. Here x₀ is the root coordinate, A = R_*[x], X = hᵀx,
V = vᵀx, H = hᵀr and R_* r = v−h. The witness y=x+t r is the only
direction on which the comparison with the unmarked operator is used. -/
theorem directional (L : List I) (M : List J)
    (B : (I → J → R) → I → J → R) (hB : PositiveOperator L M B)
    (f ξ η : I → J → R) (r x y : I → R) (A V X c g r₀ x₀ t : R)
    (hg : g = 1+r₀+c) (hr₀ : 0 ≤ r₀) (ht : g*t=x₀+X)
    (hr : ∀ i ∈ L, 0 ≤ r i) (he : ∀ i ∈ L, y i=x i+t*r i)
    (hx : ∀ i ∈ L, ∀ j ∈ M, B ξ i j + r i*ξ i j = x i*f i j)
    (hy : ∀ i ∈ L, ∀ j ∈ M, B η i j = y i*f i j)
    (hA : dot L y (U M f η) ≤ A+2*t*(V-X)+
       t^2*(c-total L (fun i => r i*dot M (f i) (f i)))) :
    g*t^2+dot L x (U M f ξ) ≤ (x₀+V)^2+A := by
  apply directional_lift A _ V X c g r₀ x₀ t hg hr₀ ht
  have hs : ∀ i ∈ L, x i-y i = r i*(-t) := by
    intro i hi
    rw [he i hi]
    grind only
  have h := direct_comparison L M B hB f ξ η r (fun _ => -t) x y _ hr hs hx hy hA
  have heq : cost L M f r (fun _ => -t) =
      t^2 * total L (fun i => r i*dot M (f i) (f i)) := by
    unfold cost
    rw [← total_mul]
    apply total_congr
    intro i _
    grind only
  rw [heq] at h
  grind only

end ForestEnergy
