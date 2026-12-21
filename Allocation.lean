import Std

/-!
# Allocation on parallel branches

We use r = R/(1+m) and specify the normalized coefficients by their
denominator-free equations. The local data are x,y,d and the other
branches contribute u,v,e. Lower-case l and upper-case L denote the
local and global slacks respectively.
-/

namespace BranchAllocation
open Lean.Grind Std
variable {F : Type} [CommRing F]

theorem allocation_identities (x y d u v e g γ : F)
    (hg : (1+x+y)*g=x*y+d)
    (hγ : (1+x+y+u+v)*γ=(x+u)*(y+v)+(d+e)) :
    let m := x+y
    let w := u+v
    let M := m+w
    let A := y+v-γ
    let B := x+u-γ
    let l := g-d
    let L := γ-d-e
    let K := A*x+B*y-M*d
    let R := A*(x+x^2-d)+B*(y+y^2-d)-2*γ*(x*y+d)-2*(x*y-m*d)
    let r := (1+w)*(L-l)-(u*v-w*e)
    K = (M+2)*l+r ∧ R = (1+m)*r ∧
      (1+M)*r = (1+w)*((x-g)*v+(y-g)*u)-m*(u*v+e) ∧
      w*m*(1+M)*r = (1+w)*(w^2*l+(x*v-y*u)^2)+m^2*(u*v-w*e) := by
  dsimp only
  have ht : (u+v)*(x+y)*((x-g)*v+(y-g)*u) =
      (u+v)^2*(g-d)+(x*v-y*u)^2+(x+y)^2*u*v := by grind only
  have hp : (1+(x+y)+(u+v))*((1+(u+v))*((γ-d-e)-(g-d))-(u*v-(u+v)*e)) =
      (1+(u+v))*((x-g)*v+(y-g)*u)-(x+y)*(u*v+e) := by grind only
  refine ⟨by grind only, by grind only, by grind only, ?_⟩
  have ht' := congrArg (fun z : F => (1+(u+v))*z) ht
  have hp' := congrArg (fun z : F => (u+v)*(x+y)*z) hp
  grind only

theorem budget_identity (X Y D γ : F) (hγ : (1+X+Y)*γ=X*Y+D) :
    (Y-γ)*X+(X-γ)*Y-(X+Y)*D = (X+Y+2)*(γ-D) := by
  grind only

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

private theorem right_pos (a b : F) (ha : 0 < a) (hab : 0 < a*b) : 0 < b := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_nonneg (show 0 ≤ a by grind) (show 0 ≤ -b by grind)
  grind

theorem allocation_signs (x y d u v e g γ : F)
    (hg : (1+x+y)*g=x*y+d)
    (hγ : (1+x+y+u+v)*γ=(x+u)*(y+v)+(d+e))
    (hm : 0 < x+y) (hw : 0 < u+v) (hl : 0 < g-d) (he : (u+v)*e ≤ u*v) :
    let m := x+y
    let M := m+u+v
    let A := y+v-γ
    let B := x+u-γ
    let K := A*x+B*y-M*d
    let R := A*(x+x^2-d)+B*(y+y^2-d)-2*γ*(x*y+d)-2*(x*y-m*d)
    0 < K ∧ 0 < R ∧ g-d < γ-d-e := by
  let w := u+v
  let m := x+y
  let M := m+w
  let r := (1+w)*((γ-d-e)-(g-d))-(u*v-w*e)
  have hh := allocation_identities x y d u v e g γ hg hγ
  have h₀ : w*m*(1+M)*r = (1+w)*(w^2*(g-d)+(x*v-y*u)^2)+m^2*(u*v-w*e) :=
    hh.2.2.2
  have hp : 0 < w*w := OrderedRing.mul_pos hw hw
  have hp' := OrderedRing.mul_pos hp hl
  have hsq : 0 ≤ (x*v-y*u)^2 := OrderedRing.sq_nonneg
  have h1 : 0 < (1+w)*(w^2*(g-d)+(x*v-y*u)^2) :=
    OrderedRing.mul_pos (by unfold w; grind) (by grind)
  have h2 : 0 ≤ m^2*(u*v-w*e) :=
    OrderedRing.mul_nonneg OrderedRing.sq_nonneg (by unfold w; grind)
  have hM : 0 < M := by unfold M m w; grind
  have hr : 0 < r :=
    right_pos _ _ (OrderedRing.mul_pos (OrderedRing.mul_pos hw hm)
      (show 0 < 1+M by grind)) (by rw [h₀]; grind)
  have h3 := OrderedRing.mul_pos (show 0 < M+2 by grind) hl
  have h4 := OrderedRing.mul_pos (show 0 < 1+m by unfold m; grind) hr
  have h5 : g-d < γ-d-e := by
    have ht := right_pos (1+w) ((γ-d-e)-(g-d)) (by unfold w; grind)
      (by unfold r w at hr; unfold w; grind)
    grind
  obtain ⟨hK,hR,_⟩ := hh
  dsimp only
  dsimp only [r,M,m,w] at hr h3 h4
  grind

structure Branch (F : Type) where
  x : F
  y : F
  d : F

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem sum_cost (L : List (Branch F)) (A B M : F) :
    (L.map (fun z => A*z.x+B*z.y-M*z.d)).sum =
      A*(L.map Branch.x).sum+B*(L.map Branch.y).sum-M*(L.map Branch.d).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; grind only
  | cons z L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    grind only

omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] in
theorem total_budget (L : List (Branch F)) (X Y D γ : F)
    (hx : (L.map Branch.x).sum = X)
    (hy : (L.map Branch.y).sum = Y)
    (hd : (L.map Branch.d).sum = D)
    (hγ : (1+X+Y)*γ=X*Y+D) :
    (L.map (fun z => (Y-γ)*z.x+(X-γ)*z.y-(X+Y)*z.d)).sum =
      (X+Y+2)*(γ-D) := by
  rw [sum_cost, hx, hy, hd]
  exact budget_identity X Y D γ hγ

end BranchAllocation
