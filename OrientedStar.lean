import Std

/-!
# Preserving a prescribed terminal pair in a three-terminal reduction

For contacts a, c, h, let X, Y, A be the normalized single-pair masses of
ah, ch and ac. A nonnegative admissible excess d determines an equivalent
three-arm star and a nonnegative direct edge ac. When d vanishes the
triangle already realizes the data. All the identities below are rational.
-/

namespace OrientedStar

/-- The full five-state law, including its discrete normalization. -/
structure Representation (X Y A d : Rat) where
  a : Rat
  b : Rat
  v : Rat
  e : Rat
  q : Rat
  armA : 0 ≤ a
  armC : 0 ≤ b
  armH : 0 < v
  direct : 0 ≤ e
  positive : 0 < q
  normalization : (1+a+b+v)*q = 1
  pairAH : a*v*q = X
  pairCH : b*v*q = Y
  pairAC : a*b*q + e = A
  connected : a*b*v*q + e*(X+Y) = X*Y + A*(X+Y) + d

private theorem quotient_pos {x y : Rat} (hx : 0 < x) (hy : 0 < y) :
    0 < x/y := by
  rw [Rat.div_def]
  exact Rat.mul_pos hx (Rat.inv_pos.mpr hy)

private theorem identities {X Y d g v q : Rat} (h : g*(X*Y-(X+Y)*d) = X*Y+d)
    (hv : v*d = X*Y) (hq : (v*g)*q = 1) (hd : 0 < d) :
    (1+X*g+Y*g+v)*q = 1 ∧ X*g*v*q = X ∧ Y*g*v*q = Y ∧
    X*g*(Y*g)*q = d*g ∧ X*g*(Y*g)*v*q = X*Y*g ∧
    X*Y*g = X*Y+d*g*(X+Y)+d := by
  have dt : (1+X*g+Y*g+v)*d = (v*g)*d := by grind only
  have he : 1+X*g+Y*g+v = v*g := by
    have h₁ := Rat.le_of_mul_le_mul_right (by grind only : (1+X*g+Y*g+v)*d ≤ (v*g)*d) hd
    have h₂ := Rat.le_of_mul_le_mul_right (by grind only : (v*g)*d ≤ (1+X*g+Y*g+v)*d) hd
    grind only
  have e1 : X*g*v*q = X*(v*g*q) := by grind only
  have e2 : Y*g*v*q = Y*(v*g*q) := by grind only
  have e3 : X*g*(Y*g)*q = X*Y*g*g*q := by grind only
  have e4 : X*g*(Y*g)*v*q = (X*Y*g)*(v*g*q) := by grind only
  refine ⟨by rw [he,hq], by rw [e1,hq,Rat.mul_one], by rw [e2,hq,Rat.mul_one],
    ?_, by rw [e4,hq,Rat.mul_one], by grind only⟩
  rw [e3, ← hv]
  have hv' : v*d*g*g*q = d*g*(v*g*q) := by grind only
  rw [hv', hq, Rat.mul_one]

/-- The discriminant condition makes the mass of the extra edge nonnegative.
No additional direct edges touching h are needed. -/
theorem existence {X Y A d : Rat} (hx : 0 ≤ X) (hy : 0 ≤ Y) (ha : 0 ≤ A)
    (hd : 0 < d) (h : d^2 + d*(X*Y + A*(X+Y)) ≤ A*X*Y) :
    Nonempty (Representation X Y A d) := by
  let D := X*Y-(X+Y)*d
  have hxyd := Rat.mul_nonneg (Rat.mul_nonneg hx hy) (Rat.le_of_lt hd)
  have hd2 := Rat.mul_pos hd hd
  have hA : d*(X*Y+d) ≤ A*D := by
    unfold D
    grind only
  have hp : 0 < D := by
    by_cases hp : 0 < D
    · exact hp
    · have hw := Rat.mul_nonneg ha (by grind only : 0 ≤ -D)
      grind only
  have hs := Rat.mul_nonneg (Rat.add_nonneg hx hy) (Rat.le_of_lt hd)
  have hxy : 0 < X*Y := by
    unfold D at hp
    grind only
  let g := (X*Y+d)/D
  let v := (X*Y)/d
  let q := (v*g)⁻¹
  have hg : 0 < g := quotient_pos (by grind only) hp
  have hv : 0 < v := quotient_pos hxy hd
  have hvg := Rat.mul_pos hv hg
  have hq : 0 < q := Rat.inv_pos.mpr hvg
  have hgD : g*D = X*Y+d := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have hres : d*g ≤ A := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.mul_assoc, hgD]
    exact hA
  obtain ⟨nr,xr,yr,ar,tr,ts⟩ := identities (X:=X) (Y:=Y) (v:=v) (q:=q)
    hgD (Rat.div_mul_cancel (Rat.ne_of_gt hd))
    (Rat.mul_inv_cancel _ (Rat.ne_of_gt hvg)) hd
  exact ⟨⟨X*g,Y*g,v,A-d*g,q,Rat.mul_nonneg hx (Rat.le_of_lt hg),
    Rat.mul_nonneg hy (Rat.le_of_lt hg),hv,by grind only,hq,nr,xr,yr,
    by rw [ar]; grind only,by rw [tr,ts]; grind only⟩⟩

end OrientedStar
