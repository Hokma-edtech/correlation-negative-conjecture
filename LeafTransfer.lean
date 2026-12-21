import CubicPivot

/-!
# A sufficient sign transfer from a graph with one fewer vertex

The identities are stated in terms of the smaller mark derivatives.
The conversion to those derivatives and the question of a smaller
graph sign remain separate from the scalar estimates.
-/
namespace ForestLeafTransfer
open Lean.Grind Std
variable {R : Type} [CommRing R]

theorem star (w t k : R) (hk : (1+w+t)*k = w*t) :
    -k*t+w*(t-k)=k := by grind only

theorem collect (w p A B U Q : R) :
    w*Q+p*B-w*p*A+w*p*(A+B-2*U-Q) =
      w*(1-p)*Q+p*((1+w)*B-2*w*U) := by grind only

def cost (s h q b g n : R) :=
  s^2*(q+b*g)+2*s*h*(1-n)+h^2

theorem shift (s h q b g n x A B U T : R) :
    s^2*(B-x*T+x^2*A*(q+b*g-1+2*n))+
      2*s*(s+h)*x*(U-n*x*A)+(s+h)^2*x^2*A =
    s^2*B+s*x*(2*(s+h)*U-s*T)+x^2*A*cost s h q b g n := by
  unfold cost
  grind only

theorem margin (s t p b g n v : R) :
    s*b*(s*g+p*(1+t))-cost s (s*v) (v^2) b g n =
      s*(b*p*(1+t)-2*s*v*(1-n+v)) := by
  unfold cost
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem discriminant (A B s d L : R) (hs : 0 < s)
    (h : ∀ x y : R, 0 ≤ A*L*x^2+s*d*x*y+s^2*B*y^2) :
    d^2 ≤ 4*A*B*L := by
  have h0 := ForestCubicPivot.discriminant (s^2) B (A*L) (s*d) h
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_lt_mul_of_pos_left (show 4*A*B*L < d^2 by grind)
    (OrderedRing.mul_pos hs hs)
  grind

theorem residual (A B u v d L : R)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hd : d^2 ≤ 4*A*B*L) (hl : L ≤ u*v) :
    0 ≤ u*A+v*B+d := by
  have h1 := OrderedRing.mul_nonneg hu ha
  have h2 := OrderedRing.mul_nonneg hv hb
  have h3 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hb)
    (show 0 ≤ u*v-L by grind)
  have h4 := OrderedRing.sq_nonneg (a := u*A-v*B)
  apply Classical.byContradiction
  intro hn
  have h5 := OrderedRing.mul_pos (show 0 < -(u*A+v*B+d) by grind)
    (show 0 < u*A+v*B-d by grind)
  grind

/-- The free scalar s satisfies s*sqrt(q) = τρ. -/
theorem transfer (s t p b g n v A B d : R)
    (hs : 0 < s) (hp : 0 ≤ p) (ht : 0 ≤ t) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (ha : 0 ≤ A) (hc : 0 ≤ B)
    (he : s*v = t*p)
    (hband : 2*t*(1-n+v) ≤ b*(1+t))
    (hshift : ∀ x y : R, 0 ≤ A*cost s (t*p) (v^2) b g n*x^2+s*d*x*y+s^2*B*y^2) :
    0 ≤ s*b*A+(s*g+p*(1+t))*B+d := by
  have h0 : 0 ≤ s := by grind
  have hx := OrderedRing.mul_nonneg hp (show 0 ≤ b*(1+t)-2*t*(1-n+v) by grind)
  have hm := margin s t p b g n v
  rw [he] at hm
  have hh := OrderedRing.mul_nonneg h0
    (show 0 ≤ b*p*(1+t)-2*s*v*(1-n+v) by
      have := congrArg (fun q => 2*q*(1-n+v)) he
      grind)
  have h1 := OrderedRing.mul_nonneg h0 hg
  have h2 := OrderedRing.mul_nonneg hp (show 0 ≤ 1+t by grind)
  exact residual A B (s*b) (s*g+p*(1+t)) d _ ha hc
     (OrderedRing.mul_nonneg h0 hb) (by grind)
     (discriminant A B s d _ hs hshift) (by grind)

end ForestLeafTransfer
