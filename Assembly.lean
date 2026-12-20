import Std

/-!
# Four-terminal forest inequalities for finite assemblies

Algebraic part of the exact result over rational weights. Each atom is
specified by its mass, the two Bernoulli coordinates, two coefficients and
the reciprocal central weight. The proof uses polynomial identities, also
when a row or column is identically zero. No result about the realization
of these parameters by a graph is used in this file.
-/

namespace ForestAssembly

private theorem square (x : Rat) : 0 ≤ x^2 := by
  rw [show x^2 = x*x from by grind]
  rcases (show 0 ≤ x ∨ x ≤ 0 from Rat.le_total) with h | h
  · exact Rat.mul_nonneg h h
  · have hh : 0 ≤ -x := by grind
    have h' := Rat.mul_nonneg hh hh
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h'

/-- A cross matrix, four triple coefficients, L and twice K. -/
structure Profile where
  x : Rat
  y : Rat
  z : Rat
  w : Rat
  f : Rat
  g : Rat
  j : Rat
  k : Rat
  L : Rat
  K₂ : Rat

namespace Profile

def empty : Profile := ⟨0,0,0,0,0,0,0,0,0,0⟩
def join (p q : Profile) : Profile :=
  ⟨p.x + q.x, p.y + q.y, p.z + q.z, p.w + q.w,
   p.f + q.f, p.g + q.g, p.j + q.j, p.k + q.k,
   p.L + q.L, p.K₂ + q.K₂⟩

def S (p : Profile) : Rat := p.x + p.y + p.z + p.w

/-- Quadratic part, with LS included for the polarization argument. -/
def quad (p : Profile) : Rat :=
  p.x*p.w + p.y*p.z - p.f*(p.z+p.w) - p.g*(p.x+p.y)
   - p.j*(p.y+p.w) - p.k*(p.x+p.z) + (p.f+p.g)*(p.j+p.k) + p.L*p.S

/-- Cross term of the augmented quadratic part. -/
def mixed (p q : Profile) : Rat :=
  p.x*q.w + p.w*q.x + p.y*q.z + p.z*q.y
   - p.f*(q.z+q.w) - p.g*(q.x+q.y) - q.f*(p.z+p.w) - q.g*(p.x+p.y)
   - p.j*(q.y+q.w) - p.k*(q.x+q.z) - q.j*(p.y+p.w) - q.k*(p.x+p.z)
   + (p.f+p.g)*(q.j+q.k) + (p.j+p.k)*(q.f+q.g) + p.L*q.S + q.L*p.S

def cubic (p Z : Profile) : Rat :=
  p.x*Z.w^2 + p.y*Z.z^2 + p.z*Z.y^2 + p.w*Z.x^2
   - p.f*(Z.z+Z.w)^2 - p.g*(Z.x+Z.y)^2
   - p.j*(Z.y+Z.w)^2 - p.k*(Z.x+Z.z)^2

/-- For fixed total Z, this expression is linear in the local profile p. -/
def linear (p Z : Profile) : Rat :=
  p.cubic Z + p.L*(1+Z.S)^2 - p.K₂*(1+Z.S) - p.L*Z.S

def det (p : Profile) : Rat := p.x*p.w - p.y*p.z
def u (p : Profile) : Rat := 1 + p.S
def A (p : Profile) : Rat := p.u + (p.x+p.z)*(p.y+p.w) + p.f + p.g
def B (p : Profile) : Rat := p.u + (p.x+p.y)*(p.z+p.w) + p.j + p.k
def n (p : Profile) : Rat :=
  (1+p.x)*(1+p.y)*(1+p.z)*(1+p.w) - p.x*p.y*p.z*p.w
   + p.f*(1+p.z+p.w) + p.g*(1+p.x+p.y)
   + p.j*(1+p.y+p.w) + p.k*(1+p.x+p.z) + p.K₂ - p.L*p.u

theorem quad_join (p q : Profile) :
    (p.join q).quad = p.quad + q.quad + p.mixed q := by
  simp only [quad, mixed, S, join]
  grind only

theorem mixed_join (p q t : Profile) :
    p.mixed (q.join t) = p.mixed q + p.mixed t := by
  simp only [mixed, S, join]
  grind only

theorem linear_join (p q Z : Profile) :
    (p.join q).linear Z = p.linear Z + q.linear Z := by
  simp only [linear, cubic, join]
  grind only

theorem rayleigh_identity (p : Profile) :
    p.A*p.B - p.n*p.u = p.det^2 + (p.quad + p.linear p) := by
  unfold A B n det quad linear cubic u S
  grind only

end Profile

/-- Parameters of a single piece. Here t is the reciprocal central weight,
with t = 0 for a single star or a piece meeting at most three terminals. -/
structure Atom where
  s : Rat
  r : Rat
  h : Rat
  a : Rat
  b : Rat
  t : Rat

namespace Atom

def R (v : Atom) := v.r*(1-v.r)
def C (v : Atom) := v.h*(1-v.h)
def P (v : Atom) := v.s^2*v.R*v.C
def eta (v : Atom) := 1-v.a-v.b+v.s*v.t

def toProfile (v : Atom) : Profile :=
  ⟨v.s*v.r*v.h, v.s*v.r*(1-v.h), v.s*(1-v.r)*v.h, v.s*(1-v.r)*(1-v.h),
   v.a*v.s*v.r*v.C, v.a*v.s*(1-v.r)*v.C,
   v.b*v.s*v.h*v.R, v.b*v.s*(1-v.h)*v.R,
   v.P*v.t, 2*v.P*v.eta + v.P*v.t⟩

/-- The last condition becomes vacuous for a single row or column. -/
structure Admissible (v : Atom) : Prop where
  mass : 0 ≤ v.s
  row : 0 ≤ v.r
  row' : 0 ≤ 1-v.r
  col : 0 ≤ v.h
  col' : 0 ≤ 1-v.h
  alpha : 0 ≤ 1-v.a
  beta : 0 ≤ 1-v.b
  remainder : 0 ≤ v.eta
  moment : 0 ≤ v.P*(v.a*v.b - v.s*(v.eta+v.t))

theorem mass_identity (v : Atom) : v.toProfile.S = v.s := by
  simp only [Profile.S, toProfile]
  grind only

/-- A polynomial sum of three squares. There are no denominators, including
when one of the Bernoulli coordinates is zero. -/
def interaction (v : Atom) (Z : Profile) : Rat :=
  v.s * ((Z.x - v.r*(Z.x+Z.z) - v.h*(Z.x+Z.y) + v.r*v.h*Z.S)^2 +
    (1-v.a)*v.C*(Z.x+Z.y-v.r*Z.S)^2 +
    (1-v.b)*v.R*(Z.x+Z.z-v.h*Z.S)^2)

set_option maxHeartbeats 3000000 in
theorem variance_identity (v : Atom) (Z : Profile) :
    v.toProfile.cubic Z =
    v.interaction Z + v.s*v.R*v.C*(1-v.a-v.b)*Z.S^2 := by
  simp only [Profile.cubic, toProfile, interaction, Profile.S, R, C]
  grind only

theorem quad_identity (v : Atom) :
    v.toProfile.quad =
    2*v.P*(1-v.a-v.b)+v.P*v.a*v.b+v.P*v.t*v.s := by
  unfold Profile.quad
  rw [mass_identity]
  simp only [toProfile, P, R, C]
  grind only

/-- Combining self terms and evaluating the tangent at s. -/
theorem local_identity (v : Atom) (Z : Profile) :
    v.toProfile.quad + v.toProfile.linear Z =
    v.interaction Z + v.s*v.R*v.C*v.eta*(Z.S-v.s)^2 +
    v.P*(v.a*v.b - v.s*(v.eta+v.t)) := by
  rw [quad_identity]
  unfold Profile.linear
  rw [variance_identity]
  simp only [toProfile, P, eta]
  grind only

theorem row_nonneg {v : Atom} (hv : v.Admissible) : 0 ≤ v.R :=
  Rat.mul_nonneg hv.row hv.row'

theorem col_nonneg {v : Atom} (hv : v.Admissible) : 0 ≤ v.C :=
  Rat.mul_nonneg hv.col hv.col'

theorem interaction_nonneg {v : Atom} (hv : v.Admissible) (Z : Profile) :
    0 ≤ v.interaction Z :=
  Rat.mul_nonneg hv.mass (Rat.add_nonneg (Rat.add_nonneg (square _)
    (Rat.mul_nonneg (Rat.mul_nonneg hv.alpha (col_nonneg hv)) (square _)))
    (Rat.mul_nonneg (Rat.mul_nonneg hv.beta (row_nonneg hv)) (square _)))

theorem local_nonneg {v : Atom} (hv : v.Admissible) (Z : Profile) :
    0 ≤ v.toProfile.quad + v.toProfile.linear Z := by
  rw [local_identity]
  have h := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg hv.mass (row_nonneg hv)) (col_nonneg hv)) hv.remainder
  exact Rat.add_nonneg (Rat.add_nonneg (interaction_nonneg hv Z)
    (Rat.mul_nonneg h (square _))) hv.moment

def rowPart (v : Atom) := (1-v.b)*v.R
def colPart (v : Atom) := (1-v.a)*v.C

/- An exact nonnegative expansion of the entire mixed contribution. -/
set_option maxHeartbeats 3000000 in
theorem mixed_identity (v w : Atom) :
    v.toProfile.mixed w.toProfile = v.s*w.s*(
      v.eta*v.R*v.C + w.eta*w.R*w.C +
      v.rowPart*w.colPart + w.rowPart*v.colPart +
      (v.r-w.r)^2*(v.colPart+w.colPart) +
      (v.h-w.h)^2*(v.rowPart+w.rowPart) +
      (v.r-w.r)^2*(v.h-w.h)^2) := by
  unfold Profile.mixed
  rw [mass_identity, mass_identity]
  simp only [rowPart, colPart, toProfile, eta, P, R, C]
  grind only

theorem mixed_nonneg {v w : Atom} (hv : v.Admissible) (hw : w.Admissible) :
    0 ≤ v.toProfile.mixed w.toProfile := by
  rw [mixed_identity]
  have vr : 0 ≤ v.rowPart := Rat.mul_nonneg hv.beta (row_nonneg hv)
  have vc : 0 ≤ v.colPart := Rat.mul_nonneg hv.alpha (col_nonneg hv)
  have wr : 0 ≤ w.rowPart := Rat.mul_nonneg hw.beta (row_nonneg hw)
  have wc : 0 ≤ w.colPart := Rat.mul_nonneg hw.alpha (col_nonneg hw)
  have vrt := Rat.mul_nonneg (Rat.mul_nonneg hv.remainder (row_nonneg hv)) (col_nonneg hv)
  have wrt := Rat.mul_nonneg (Rat.mul_nonneg hw.remainder (row_nonneg hw)) (col_nonneg hw)
  apply Rat.mul_nonneg (Rat.mul_nonneg hv.mass hw.mass)
  repeat' apply Rat.add_nonneg
  · exact vrt
  · exact wrt
  · exact Rat.mul_nonneg vr wc
  · exact Rat.mul_nonneg wr vc
  · exact Rat.mul_nonneg (square _) (Rat.add_nonneg vc wc)
  · exact Rat.mul_nonneg (square _) (Rat.add_nonneg vr wr)
  · exact Rat.mul_nonneg (square _) (square _)

end Atom

def assemble : List Atom → Profile
  | [] => Profile.empty
  | v :: vs => v.toProfile.join (assemble vs)

theorem mixed_list {v : Atom} (hv : v.Admissible) (vs : List Atom)
    (hs : ∀ w ∈ vs, w.Admissible) : 0 ≤ v.toProfile.mixed (assemble vs) := by
  induction vs with
  | nil =>
    simp only [assemble, Profile.mixed, Profile.S, Profile.empty]
    grind only
  | cons w ws ih =>
    rw [assemble, Profile.mixed_join]
    exact Rat.add_nonneg (Atom.mixed_nonneg hv (hs w (by simp)))
      (ih (fun z hz => hs z (by simp [hz])))

/-- The aggregate inequality holds for every environment Z, independently
of the number and order of the pieces. -/
theorem environment_nonneg (vs : List Atom) (hs : ∀ v ∈ vs, v.Admissible) (Z : Profile) :
    0 ≤ (assemble vs).quad + (assemble vs).linear Z := by
  induction vs with
  | nil =>
    simp only [assemble, Profile.quad, Profile.linear, Profile.cubic, Profile.S,
      Profile.empty]
    grind only
  | cons v ws ih =>
    have hv := hs v (by simp)
    have hw : ∀ w ∈ ws, w.Admissible := fun w h => hs w (by simp [h])
    have h := Rat.add_nonneg (Rat.add_nonneg (Atom.local_nonneg hv Z) (ih hw))
      (mixed_list hv ws hw)
    rw [assemble, Profile.quad_join, Profile.linear_join]
    grind only

theorem determinant_bound (vs : List Atom) (hs : ∀ v ∈ vs, v.Admissible) :
    let p := assemble vs
    p.det^2 ≤ p.A*p.B - p.n*p.u := by
  dsimp only
  rw [Profile.rayleigh_identity]
  have h := environment_nonneg vs hs (assemble vs)
  grind only

theorem rayleigh (vs : List Atom) (hs : ∀ v ∈ vs, v.Admissible) :
    let p := assemble vs
    p.n*p.u ≤ p.A*p.B := by
  have h := determinant_bound vs hs
  have h' := square (assemble vs).det
  dsimp only at h ⊢
  grind only

/-- Translating either marked variable, including by arbitrary parallel
weights a and b, leaves the Rayleigh difference unchanged. -/
theorem rayleigh_translated (vs : List Atom) (hs : ∀ v ∈ vs, v.Admissible)
    (a b : Rat) :
    let p := assemble vs
    (p.n + a*p.A + b*p.B + a*b*p.u)*p.u ≤ (p.A+b*p.u)*(p.B+a*p.u) := by
  have h := rayleigh vs hs
  dsimp only at h ⊢
  grind only

end ForestAssembly
