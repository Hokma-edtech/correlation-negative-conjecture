import Std

/-!
# Determinant budget for the minimum kernel

Write q = K/(M+2), L = γ-D and ω = d/h.
All equalities below have their denominators cleared.
-/
namespace BranchBridge
open Lean.Grind Std
variable {F : Type} [CommRing F]

theorem kernel_identity (A B γ h T ω i j p r : F) (hh : T*h=1-ω) :
    T*(A*i+B*(1+i)*(T-j)*p*r+h*i*(T-j)*(p+r)+(1+γ)*(j-i)*p) =
      A*i*j+B*(T-i)*(T-j)*p*r+(1+γ)*((T-i)*p*j+(T-j)*r*i) +
      i*(T-j)*(A-(γ+ω)*(p+r)+(1+T)*B*p*r) := by
  have h1 : T*h*i*(T-j)*(p+r)=(1-ω)*i*(T-j)*(p+r) := by rw [hh]
  grind only

theorem rank_identity (A B γ D i j p r : F) (hab : A*B=γ-D+γ^2) :
    (A+B+2*(1+γ))*(A*i*j+B*p*r+(1+γ)*(p*j+r*i)) =
      ((1+γ+A)*i+(1+γ+B)*p)*((1+γ+A)*j+(1+γ+B)*r) -
      (1+γ+D)*(i-p)*(j-r) := by
  grind only

theorem trace_identity (A B γ M x y d q T ω : F)
    (hm : A+B+2*γ=M) (hk : (M+2)*q=A*x+B*y-M*d)
    (hd : T*d=ω-ω^2) :
    B*(T*y-ω)+A*(T*x-ω)-2*(γ+ω)*ω = (M+2)*(T*q-ω^2) := by
  grind only

theorem budget_identity (γ D L h d T ω q : F)
    (hL : L=γ-D) (hh : T*h=1-ω) (hd : d=h*ω) :
    q*((1+T)*(L+γ^2)-(γ+ω)^2) -
      ((1+γ+D)*q+(h-d)*L)*(T*q-ω^2) =
      T*((1+γ+D)*q*(L-q)+q*(D-d)^2+(L-q)*d^2) := by
  rw [hL,hd]
  have h1 : T*(h*ω)=ω-ω^2 := by grind only
  have h2 : T*(h*ω)^2=(h-h*ω)*ω^2 := by grind only
  grind only

theorem baseline (X Y M γ d h ω T : F)
    (hm : M=X+Y) (hg : (1+M)*γ=X*Y+d)
    (hh : T*h=1-ω) (hd : d=h*ω) :
    T*(1+M)*((1+T)*(γ-d+γ^2)-(γ+ω)^2) =
      (1+γ+h)*((T*X-ω)*(T*Y-ω)-(1+T)*ω^2) := by
  rw [hd] at hg ⊢
  grind only

variable [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

theorem budget_positive (A B γ D L h d T ω M q x y η : F)
    (hm : A+B+2*γ=M) (hk : (M+2)*q=A*x+B*y-M*d)
    (hab : A*B=L+γ^2)
    (hL : L=γ-D) (hh : T*h=1-ω) (hd : d=h*ω)
    (hη : (M+2)*q*η=(1+γ+D)*q+(h-d)*L)
    (hT : 0 < T) (hq : 0 < q) (hr : q < L)
    (hp : 0 < 1+γ+D) :
    η*(B*(T*y-ω)+A*(T*x-ω)-2*(γ+ω)*ω) <
      (1+T)*(A*B)-(γ+ω)^2 := by
  have hu : T*d=ω-ω^2 := by rw [hd, ← Semiring.mul_assoc, hh]; grind only
  rw [trace_identity _ _ _ _ _ _ _ _ _ _ hm hk hu, hab]
  have h1 := OrderedRing.mul_pos (OrderedRing.mul_pos hp hq) (show 0 < L-q by grind)
  have h2 : 0 ≤ q*(D-d)^2 :=
    OrderedRing.mul_nonneg (by grind) OrderedRing.sq_nonneg
  have h3 : 0 ≤ (L-q)*d^2 :=
    OrderedRing.mul_nonneg (by grind) OrderedRing.sq_nonneg
  have h4 := OrderedRing.mul_pos hT
    (show 0 < (1+γ+D)*q*(L-q)+q*(D-d)^2+(L-q)*d^2 by
      clear hm hk hab hL hh hd hη hu
      grind)
  have he := budget_identity _ _ _ _ _ _ _ q hL hh hd
  rw [← he,← hη] at h4
  apply Classical.byContradiction
  intro hn
  have hc := OrderedRing.mul_nonneg (show 0 ≤ q by grind)
    (show 0 ≤ η*((M+2)*(T*q-ω^2))-((1+T)*(L+γ^2)-(γ+ω)^2) by grind)
  grind only

end BranchBridge
