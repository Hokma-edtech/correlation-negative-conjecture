import ShiftProbe

/-! Compression of a marked triple. All identities are polynomial.
The graph interpretation and the exterior forest decomposition are in
the paper. The signed term is controlled by two determinant tests. -/
namespace TripleCompression
open Lean.Grind Std
variable {R : Type} [CommRing R]

theorem split_product (r s a b m w : R)
    (ha : (1+r)*a=m+s*w) (hb : (1+r)*b=r*m-s*w) :
    (1+r)^2*a*b=r*m^2+(r-1)*s*m*w-s^2*w^2 := by
  calc
    _ = ((1+r)*a)*((1+r)*b) := by grind only
    _ = _ := by rw [ha,hb]; grind only

theorem moment (S b L v t c e g : R)
    (hb : S-L=b-1+v) (ht : v^2=t+c) :
    b*L+(S+e-L)^2+g =
    (S-1+2*e)*b+(b*v+t+g)+(1-e)^2+2*(e-1)*v+c := by
  have h : S+e-L=b-1+v+e := by grind only
  rw [h]
  grind only

/-- The two directional derivatives at the merged vertex. -/
theorem direction (r s p q X Y U E D e : R) :
    r*((1+r)*X+s*Y+(p+q)*U)+(r-1)*((r*p-q)*U-s*Y)+
      s^2*(Y+(1-e)^2*U+2*(e-1)*D+E) =
    r*(1+r)*X+s*(1+s)*Y+(r^2*p+q+s^2*(1-e)^2)*U+
      2*s^2*(e-1)*D+s^2*E := by grind only

def gap (r s p q e : R) := r^2*p+q+s^2*(1-e)^2
def shift (s y z : R) := (1+s)^2*z+(1+s)*s*y-s^2

theorem transform (r s p q e y z h X Y U D E B : R)
    (hB : (1+s)^2*Y-2*s*(1+s)*D+s*(1+s)*E=B+shift s y z*D) :
    (1+s)*(r*(1+r)*X+s*(1+s)*Y+gap r s p q e*U+2*s^2*(e-1)*D+s^2*E) =
    (1+s)*r*(1+r)*X+(1+s)*gap r s p q e*U+
      2*(1+s)*s^2*e*D+s*(B+h*D)+s*(shift s y z-h)*D := by
  have := congrArg (fun a : R => s*a) hB
  grind only

theorem gap_identity (r s p q e y z : R)
    (hz : z=p+q) (hh : r*p-q=s*(z+y+e)) :
    z*(gap r s p q e-2*s^2*y) =
    (1+r)^2*p*q+s^2*(z^2+z+y^2+2*e*y+(1+z)*e^2) := by
  have h1 : z*(r^2*p+q)=(r*p-q)^2+(1+r)^2*p*q := by rw [hz]; grind only
  rw [hh] at h1
  unfold gap
  grind only

theorem shift_identity (s y z : R) :
    s^2*(z^2+z+y^2)+z*shift s y z*(1+y+z) =
    s^2*y^2+z*((1+s)^2*z*(1+y+z)+s*y+(1+s)*s*y*(y+z)) := by
  unfold shift
  grind only
variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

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


private theorem cancel_pos {x y : R} (hx : 0 < x) (h : 0 ≤ x*y) : 0 ≤ y := by
  apply Classical.byContradiction
  intro hh
  have := OrderedRing.mul_pos hx (show 0 < -y by grind)
  grind

theorem margins (r s p q e y z : R)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : 0 ≤ e) (hy : 0 ≤ y) (hz : 0 < z)
    (hz' : z=p+q) (hh : r*p-q=s*(z+y+e)) :
    0 ≤ gap r s p q e-2*s^2*y ∧
    0 ≤ gap r s p q e-2*s^2*y+shift s y z*(1+y+z) := by
  have hz0 : 0 ≤ z := by grind
  have hi := gap_identity r s p q e y z hz' hh
  constructor
  · apply cancel_pos hz
    rw [hi]
    nn
  · apply cancel_pos hz
    have h0 : 0 ≤ (1+r)^2*p*q+s^2*(2*e*y+(1+z)*e^2)+
        (s^2*y^2+z*((1+s)^2*z*(1+y+z)+s*y+(1+s)*s*y*(y+z))) := by nn
    rw [← shift_identity] at h0
    grind

theorem absorb (s T y z k h G l g F : R) (hs : 0 ≤ s) (hT : 0 ≤ T)
    (hl : 0 ≤ l) (hm : 0 ≤ G-2*s^2*y)
    (hn : 0 ≤ G-2*s^2*y+k*(1+y+z))
    (hu : s*g ≤ T*(1+y+z)*l)
    (hf : -(2*s*T*y*l) ≤ F)
    (hc : h=k ∨ (h=0 ∧ k ≤ 0)) :
    0 ≤ T*G*l+s*F+s*(k-h)*g := by
  have h0 : 0 ≤ s*(F+2*s*T*y*l) :=
    OrderedRing.mul_nonneg hs (by grind)
  rcases hc with he | ⟨he,hk⟩
  · have : 0 ≤ T*(G-2*s^2*y)*l := by nn
    rw [he]
    grind
  · have : 0 ≤ T*(G-2*s^2*y+k*(1+y+z))*l := by nn
    have : 0 ≤ (-k)*(T*(1+y+z)*l-s*g) :=
      OrderedRing.mul_nonneg (by grind) (by grind)
    rw [he]
    grind

open ShiftProbe

/-- A weighted sign criterion in terms of the signs for the smaller graphs.
Here X,Y are the brackets of the two directional derivatives of the merged
graph, E is the bracket of the second derivative of the star, and P is the
bracket of the shifted row derivative before adding the new link. -/
theorem compression (r s p q e y z h M m U u D d A a B b Q w X Y P E Δ : R)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : 0 ≤ e) (hy : 0 ≤ y) (hz : 0 < z)
    (hz' : z=p+q) (hh : r*p-q=s*(z+y+e))
    (hc : h=shift s y z ∨ (h=0 ∧ shift s y z ≤ 0))
    (hA : A+shift s y z*U=(1+s)^2*M+s*(1+s)*(D-2*U))
    (ha : a+shift s y z*u=(1+s)^2*m+s*(1+s)*(d-2*u))
    (hB : B=A+h*U) (hb : b=a+h*u)
    (hM : 0 ≤ M) (hU : 0 < U) (hD : 0 ≤ D) (hMD : M+D ≤ (1+y+z)*U)
    (hB0 : 0 < B) (hQ : 0 ≤ Q) (hQB : Q ≤ y*B)
    (hl : 0 ≤ bracket M m U u) (hj : 0 ≤ bracket U u D d)
    (hi : 0 ≤ bracket A a U u) (hw : 0 ≤ bracket B b Q w)
    (hX : 0 ≤ X)
    (hP : P+h*bracket M m D d=bracket M m Q w)
    (hY : (1+s)^2*Y-2*s*(1+s)*bracket M m D d+s*(1+s)*E =
      P+shift s y z*bracket M m D d)
    (hΔ : (1+r)^2*Δ=r*(1+r)*X+s*(1+s)*Y+gap r s p q e*bracket M m U u+
      2*s^2*(e-1)*bracket M m D d+s^2*E) : 0 ≤ Δ := by
  have hT : 0 ≤ 1+s := by nn
  have hhk : shift s y z ≤ h := by rcases hc with h | h <;> grind
  have hg := nonnegative M m U u D d hM hU hD hl hj
  have hu := upper M m U u D d A a (1+s) s (shift s y z) y z rfl hs
    hA ha hM hU hD hMD hl hi
  have hf := shifted M m U u D d A a (1+s) s (shift s y z) h B b Q w y
    hs hT hhk hA ha hB hb hM hB0 hQ hQB hl hg hw
  obtain ⟨hm,hn⟩ := margins r s p q e y z hs hr hp hq he hy hz hz' hh
  have hmain := absorb s (1+s) y z (shift s y z) h (gap r s p q e)
    (bracket M m U u) (bracket M m D d) (bracket M m Q w)
    hs hT hl hm hn hu hf hc
  have h₁ : 0 ≤ (1+s)*r*(1+r)*X := by nn
  have h₂ : 0 ≤ 2*(1+s)*s^2*e*bracket M m D d := by nn
  have hr' : 0 < 1+r := by grind
  apply cancel_pos (OrderedRing.mul_pos hr' hr')
  rw [← Semiring.pow_two, hΔ]
  apply cancel_pos (show 0 < 1+s by grind)
  rw [transform r s p q e y z h X Y (bracket M m U u) (bracket M m D d) E P hY, hP]
  grind

end TripleCompression
