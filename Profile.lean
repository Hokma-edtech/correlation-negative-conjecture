import Gluing

/-!
# Additive variance bounds for two proportional families

This file proves the normalized algebraic estimate over Rat. Inputs are the
seven local parameters mu, r, h, dx, dy, Z, dxy of the proportional pieces.
The two mean parameters r and h lie in [0,1], and mu, dx, dy are nonnegative.
No constraints on Z and dxy are needed for the aggregate *lower bound*.

The additive coefficients are stored in ForestAssembly.Profile. Here
(G0,G1,G2,G3) = (g,f,k,j), and kappa = K₂ - L. The proof first establishes
the centered identity, then the local polynomial variance formulas, and
finally the bound for an arbitrary finite list. The derivation of the local
parameters from a graph is a separate argument.
-/

namespace Proportional
open ForestAssembly

private theorem sq (x : Rat) : 0 ≤ x^2 := by
  rw [show x^2 = x*x from by grind]
  rcases (show 0 ≤ x ∨ x ≤ 0 from Rat.le_total) with h | h
  · exact Rat.mul_nonneg h h
  · have hh : 0 ≤ -x := by grind
    have h' := Rat.mul_nonneg hh hh
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h'

def V₁ (p : Profile) (r : Rat) :=
  (p.x+p.y)*(1-r)^2 + (p.z+p.w)*r^2 - p.j - p.k

def V₂ (p : Profile) (h : Rat) :=
  (p.x+p.z)*(1-h)^2 + (p.y+p.w)*h^2 - p.f - p.g

def quartic (p : Profile) (r h : Rat) :=
  p.x*(1-r)^2*(1-h)^2 + p.y*(1-r)^2*h^2 +
  p.z*r^2*(1-h)^2 + p.w*r^2*h^2 -
  p.g*r^2 - p.f*(1-r)^2 - p.k*h^2 - p.j*(1-h)^2 + p.L

def kappa (p : Profile) := p.K₂-p.L

def score (p : Profile) (r h m : Rat) :=
  V₁ p r * V₂ p h + (1+m)*(m*quartic p r h - kappa p)

theorem v1_join (u v : Profile) (r : Rat) :
    V₁ (u.join v) r = V₁ u r + V₁ v r := by
  simp only [V₁,Profile.join]
  grind only

theorem v2_join (u v : Profile) (h : Rat) :
    V₂ (u.join v) h = V₂ u h + V₂ v h := by
  simp only [V₂,Profile.join]
  grind only

theorem score_join (u v : Profile) (r h m : Rat) :
    score (u.join v) r h m = score u r h m + score v r h m +
      V₁ u r * V₂ v h + V₁ v r * V₂ u h := by
  unfold score
  rw [v1_join,v2_join]
  simp only [quartic,kappa,Profile.join]
  grind only

private def recentered (p : Profile) (r h m c : Rat) : Profile :=
  ⟨m*r*h+c,m*r*(1-h)-c,m*(1-r)*h-c,m*(1-r)*(1-h)+c, p.f,p.g,p.j,p.k,p.L,p.K₂⟩

private theorem recenter_eq (p : Profile) (r h : Rat)
    (hr : p.x+p.y = p.S*r) (hh : p.x+p.z = p.S*h) :
    recentered p r h p.S (p.x-p.S*r*h) = p := by
  cases p
  simp only [recentered,Profile.mk.injEq, Profile.S] at *
  grind only

set_option maxHeartbeats 4000000 in
private theorem centered_expansion (p : Profile) (r h m c : Rat) :
    let u := recentered p r h m c
    u.A*u.B - u.n*u.u = score u r h m + (1+m)*(2+m)*c^2 := by
  simp only [recentered,Profile.A,Profile.B,Profile.u,Profile.S,Profile.n,score,
    V₁,V₂,quartic,kappa]
  grind only

theorem centered_identity (p : Profile) (r h : Rat)
    (hr : p.x+p.y = p.S*r) (hh : p.x+p.z = p.S*h) :
    p.A*p.B - p.n*p.u =
      score p r h p.S + (1+p.S)*(2+p.S)*(p.x-p.S*r*h)^2 := by
  have t := centered_expansion p r h p.S (p.x-p.S*r*h)
  dsimp only at t
  rw [recenter_eq p r h hr hh] at t
  exact t

/-- Entries with r or h at an endpoint also encode the one-row and one-column
terms. In those cases the local lower bound is identically zero. -/
structure Data where
  mu : Rat
  r : Rat
  h : Rat
  dx : Rat
  dy : Rat
  Z : Rat
  dxy : Rat
  mass : 0 ≤ mu
  row : 0 ≤ r
  row' : 0 ≤ 1-r
  col : 0 ≤ h
  col' : 0 ≤ 1-h
  derX : 0 ≤ dx
  derY : 0 ≤ dy

namespace Data

def R (a : Data) := a.r*(1-a.r)
def C (a : Data) := a.h*(1-a.h)

def profile (a : Data) : Profile :=
  let L := a.R*a.C*(a.Z+a.mu-a.dx-a.dy)
  ⟨a.mu*a.r*a.h, a.mu*a.r*(1-a.h), a.mu*(1-a.r)*a.h, a.mu*(1-a.r)*(1-a.h),
   a.C*a.r*(a.mu-a.dy), a.C*(1-a.r)*(a.mu-a.dy),
   a.R*a.h*(a.mu-a.dx), a.R*(1-a.h)*(a.mu-a.dx),
   L, L+a.R*a.C*(a.dxy-a.Z)⟩

def localBound (a : Data) (m : Rat) :=
  a.R*a.C*(a.dx*a.dy + (1+m)*((1+m)*a.Z - a.dxy))

theorem v1 (a : Data) (r : Rat) :
    V₁ a.profile r = a.R*a.dx + a.mu*(a.r-r)^2 := by
  simp only [V₁,profile,R]
  grind only

theorem v2 (a : Data) (h : Rat) :
    V₂ a.profile h = a.C*a.dy + a.mu*(a.h-h)^2 := by
  simp only [V₂,profile,C]
  grind only

theorem fourth (a : Data) (r h : Rat) :
    quartic a.profile r h =
    a.mu*(a.r-r)^2*(a.h-h)^2 + a.R*a.dx*(a.h-h)^2 +
      a.C*a.dy*(a.r-r)^2 + a.R*a.C*a.Z := by
  simp only [quartic,profile,R,C]
  grind only

theorem kappa_eq (a : Data) : kappa a.profile = a.R*a.C*(a.dxy-a.Z) := by
  simp only [kappa,profile]
  grind only

theorem score_identity (a : Data) (r h m : Rat) :
    score a.profile r h m =
    a.localBound m +
    (a.mu + (1+m)*m) * (a.mu*(a.r-r)^2*(a.h-h)^2 +
      a.R*a.dx*(a.h-h)^2 + a.C*a.dy*(a.r-r)^2) := by
  unfold score localBound
  rw [v1,v2,fourth,kappa_eq]
  grind only

theorem rdx (a : Data) : 0 ≤ a.R*a.dx :=
  Rat.mul_nonneg (Rat.mul_nonneg a.row a.row') a.derX

theorem cdy (a : Data) : 0 ≤ a.C*a.dy :=
  Rat.mul_nonneg (Rat.mul_nonneg a.col a.col') a.derY

theorem local_estimate (a : Data) (r h m : Rat) (hm : 0 ≤ m) :
    a.localBound m ≤ score a.profile r h m := by
  rw [score_identity]
  have hg := Rat.add_nonneg a.mass (Rat.mul_nonneg
    (by grind only : 0 ≤ 1+m) hm)
  have H := Rat.mul_nonneg hg (Rat.add_nonneg
    (Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg a.mass (sq (a.r-r))) (sq (a.h-h)))
      (Rat.mul_nonneg a.rdx (sq (a.h-h))))
    (Rat.mul_nonneg a.cdy (sq (a.r-r))))
  grind only

end Data

def glue : List Data → Profile
  | [] => Profile.empty
  | a :: as => a.profile.join (glue as)

def bounds (m : Rat) : List Data → Rat
  | [] => 0
  | a :: as => a.localBound m + bounds m as

theorem total (as : List Data) : (glue as).S = (as.map Data.mu).sum := by
  induction as with
  | nil =>
    simp only [glue,Profile.empty,Profile.S,List.map,List.sum_nil]
    grind only
  | cons a as ih =>
    simp only [glue,Profile.join,Profile.S,Data.profile,List.map,List.sum_cons]
    unfold Profile.S at ih
    grind only

theorem mass_nonneg (as : List Data) :
    0 ≤ (glue as).x ∧ 0 ≤ (glue as).y ∧ 0 ≤ (glue as).z ∧ 0 ≤ (glue as).w := by
  induction as with
  | nil =>
    simp only [glue,Profile.empty]
    grind only
  | cons a as ih =>
    exact ⟨Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg a.mass a.row) a.col) ih.1,
      Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg a.mass a.row) a.col') ih.2.1,
      Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg a.mass a.row') a.col) ih.2.2.1,
      Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg a.mass a.row') a.col') ih.2.2.2⟩

theorem nonneg (as : List Data) : 0 ≤ (glue as).S := by
  obtain ⟨hx,hy,hz,hw⟩ := mass_nonneg as
  unfold Profile.S
  grind only

/-- A center exists even for a table of zero total cross mass. -/
theorem centers (as : List Data) :
    ∃ r h : Rat, (glue as).x+(glue as).y = (glue as).S*r ∧
                  (glue as).x+(glue as).z = (glue as).S*h := by
  by_cases hs : (glue as).S = 0
  · obtain ⟨hx,hy,hz,hw⟩ := mass_nonneg as
    refine ⟨0,0,?_,?_⟩ <;> unfold Profile.S at * <;> grind only
  · exact ⟨((glue as).x+(glue as).y)/(glue as).S,
           ((glue as).x+(glue as).z)/(glue as).S,
           by rw [Rat.mul_comm, Rat.div_mul_cancel hs],
           by rw [Rat.mul_comm, Rat.div_mul_cancel hs]⟩

/-- Receives an arbitrary common environment (r,h,m). The powers of
center differences supply the nonnegative variance terms. -/
theorem aggregate (as : List Data) (r h m : Rat) (hm : 0 ≤ m) :
    0 ≤ V₁ (glue as) r ∧ 0 ≤ V₂ (glue as) h ∧
    bounds m as ≤ score (glue as) r h m := by
  induction as with
  | nil =>
    simp only [glue,bounds,score,quartic,kappa,V₁,V₂,Profile.empty]
    grind only
  | cons a as ih =>
    obtain ⟨h₁,h₂,h₀⟩ := ih
    have p₁ : 0 ≤ V₁ a.profile r := by
      rw [a.v1]
      exact Rat.add_nonneg a.rdx (Rat.mul_nonneg a.mass (sq _))
    have p₂ : 0 ≤ V₂ a.profile h := by
      rw [a.v2]
      exact Rat.add_nonneg a.cdy (Rat.mul_nonneg a.mass (sq _))
    rw [glue,v1_join,v2_join,score_join,bounds]
    refine ⟨Rat.add_nonneg p₁ h₁, Rat.add_nonneg p₂ h₂, ?_⟩
    have h₃ := Rat.mul_nonneg p₁ h₂
    have h₄ := Rat.mul_nonneg h₁ p₂
    have h₅ := a.local_estimate r h m hm
    grind only

/-- The aggregate lower bound, with all local terms evaluated at the same
sum of cross masses. The discarded global square has nonnegative weight. -/
theorem estimate (as : List Data) :
    let p := glue as
    bounds p.S as ≤ p.A*p.B - p.n*p.u := by
  dsimp only
  obtain ⟨r,h,hr,hh⟩ := centers as
  rw [centered_identity (glue as) r h hr hh]
  have hm := nonneg as
  have he := (aggregate as r h (glue as).S hm).2.2
  have hq := Rat.mul_nonneg
    (Rat.mul_nonneg (by grind only : 0 ≤ 1+(glue as).S)
      (by grind only : 0 ≤ 2+(glue as).S))
    (sq ((glue as).x-(glue as).S*r*h))
  grind only

theorem bounds_nonneg (as : List Data) (m : Rat)
    (hp : ∀ a ∈ as, 0 ≤ a.localBound m) : 0 ≤ bounds m as := by
  induction as with
  | nil => unfold bounds; grind only
  | cons a as ih =>
    exact Rat.add_nonneg (hp a (by simp)) (ih (fun b h => hp b (by simp [h])))

/-- The final implication, allowing arbitrary translations in both marked
edge weights. The pointwise hypotheses concern only one piece at a time. -/
theorem rayleigh (as : List Data)
    (hp : ∀ a ∈ as, 0 ≤ a.localBound (glue as).S) (u v : Rat) :
    let p := glue as
    (p.n+u*p.A+v*p.B+u*v*p.u)*p.u ≤ (p.A+v*p.u)*(p.B+u*p.u) := by
  have h := estimate as
  have h' := bounds_nonneg as _ hp
  dsimp only at h ⊢
  grind only


/-- The four values are J, Jₓ, Jᵧ and Jₓᵧ at x=y=1. -/
structure Jet where
  val : Rat
  x : Rat
  y : Rat
  xy : Rat

namespace Jet

def difference (J : Jet) : Rat := J.x*J.y - J.val*J.xy

def shifted (W D : Jet) (z : Rat) : Jet :=
  ⟨W.val+z*D.val, W.x+z*D.x, W.y+z*D.y, W.xy+z*D.xy⟩

/-- Product rule for W = D(1+mu). -/
def multiply (D : Jet) (a : Data) : Jet :=
  ⟨D.val*(1+a.mu), D.x*(1+a.mu)+D.val*a.dx, D.y*(1+a.mu)+D.val*a.dy,
    D.xy*(1+a.mu)+D.x*a.dy+D.y*a.dx+D.val*a.dxy⟩

/-- Cancellation in the two vertex splitting operators. The resulting four
masses are unnormalized, with no divisions by the all-apart weight. -/
theorem split_identity (W : Jet) (R C t v : Rat) :
    let n := (1+R*t)*(1+C*v)*W.val - R*(1+C*v)*W.x -
             C*(1+R*t)*W.y + R*C*W.xy
    let A := (1+C*v)*W.val - C*W.y
    let B := (1+R*t)*W.val - R*W.x
    A*B - n*W.val = R*C*W.difference := by
  unfold difference
  dsimp only
  grind only

/-- The shift m−mu is held constant when differentiating. -/
theorem shifted_identity (D : Jet) (a : Data) (m : Rat)
    (hz : D.difference = D.val^2 * a.Z) :
    D.val^2 * a.localBound m =
    a.R*a.C*((D.multiply a).shifted D (m-a.mu)).difference := by
  unfold difference at hz
  have e : ((D.multiply a).shifted D (m-a.mu)).difference =
      D.val^2*(a.dx*a.dy - (1+m)*a.dxy) + (1+m)^2*D.difference := by
    simp only [difference,shifted,multiply]
    grind only
  rw [e]
  unfold difference
  rw [hz]
  unfold Data.localBound
  grind only

end Jet

/-- A piece in additive table coordinates, together with the separated jet
D. The parallel masses and common crossed double-pair defect are arbitrary.
For a row or column piece one may choose D=1 and Z=0. -/
structure Piece where
  a : Data
  edge01 : Rat
  edge23 : Rat
  defect : Rat
  D : Jet
  separated : 0 < D.val
  logarithmic : D.difference = D.val^2 * a.Z

namespace Piece

def W (p : Piece) : Jet := p.D.multiply p.a

def coordinates (p : Piece) : ForestGluing.Coordinates :=
  ⟨p.edge01,p.edge23,p.defect,p.a.profile⟩

def contribution (p : Piece) (m : Rat) :=
  p.a.R*p.a.C*(p.W.shifted p.D (m-p.a.mu)).difference / p.D.val^2

theorem contribution_eq (p : Piece) (m : Rat) :
    p.contribution m = p.a.localBound m := by
  unfold contribution W
  rw [← Jet.shifted_identity p.D p.a m p.logarithmic]
  have hp := Rat.mul_pos p.separated p.separated
  rw [show p.D.val^2 = p.D.val*p.D.val from by grind only]
  rw [Rat.mul_comm _ (p.a.localBound m), Rat.mul_div_cancel (Rat.ne_of_gt hp)]

def criterion (p : Piece) (m : Rat) : Prop :=
  p.a.R*p.a.C = 0 ∨ 0 ≤ (p.W.shifted p.D (m-p.a.mu)).difference

theorem contribution_nonneg (p : Piece) (m : Rat) (hp : p.criterion m) :
    0 ≤ p.contribution m := by
  unfold contribution
  have h : 0 ≤ p.a.R*p.a.C*(p.W.shifted p.D (m-p.a.mu)).difference := by
    rcases hp with h|h
    · rw [h,Rat.zero_mul]
      grind only
    · exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg p.a.row p.a.row')
        (Rat.mul_nonneg p.a.col p.a.col')) h
  have hs : 0 < p.D.val^2 := by
    rw [show p.D.val^2 = p.D.val*p.D.val from by grind only]
    exact Rat.mul_pos p.separated p.separated
  rw [Rat.div_def]
  exact Rat.mul_nonneg h (Rat.le_of_lt (Rat.inv_pos.mpr hs))

end Piece

def product : List Piece → ForestGluing.Table
  | [] => ForestGluing.Table.empty
  | p :: ps => p.coordinates.eval.join (product ps)

def combine : List Piece → ForestGluing.Coordinates
  | [] => ForestGluing.Coordinates.empty
  | p :: ps => p.coordinates.join (combine ps)

def M (ps : List Piece) := ((ps.map Piece.a).map Data.mu).sum

theorem product_eq (ps : List Piece) : product ps = (combine ps).eval := by
  induction ps with
  | nil => exact ForestGluing.Coordinates.eval_empty.symm
  | cons p ps ih => rw [product,combine,ih,ForestGluing.Coordinates.eval_join]

theorem combine_eq (ps : List Piece) : (combine ps).p = glue (ps.map Piece.a) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p.a.profile.join (combine ps).p =
           p.a.profile.join (glue (ps.map Piece.a))
    rw [ih]

theorem shifted_weight (ps : List Piece) (p : Piece) (hp : p ∈ ps) :
    0 ≤ M ps - p.a.mu := by
  induction ps with
  | nil => simp at hp
  | cons a as ih =>
    have h : M (a :: as) = a.a.mu + M as := by simp [M]
    rw [h]
    rcases List.mem_cons.mp hp with rfl|h'
    · have ht : 0 ≤ M as := by
        unfold M
        rw [← total]
        exact nonneg _
      grind only
    · have hx := ih h'
      have ha := a.a.mass
      grind only

theorem contributions_eq (ps : List Piece) (m : Rat) :
    (ps.map (fun p => p.contribution m)).sum = bounds m (ps.map Piece.a) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map,List.sum_cons,bounds]
    rw [ih,Piece.contribution_eq]

/-- Complete estimate in terms of the merged-vertex jets, for the actual
15-state product. All terms use the same M, the sum of the cross masses. -/
theorem profile_estimate (ps : List Piece) :
    let t := product ps
    (ps.map (fun p => p.contribution (M ps))).sum ≤ t.first*t.second - t.all*t.both := by
  dsimp only
  rw [contributions_eq, product_eq, ForestGluing.Coordinates.eval_first,
      ForestGluing.Coordinates.eval_second, ForestGluing.Coordinates.eval_all,
      ForestGluing.Coordinates.eval_both, combine_eq]
  have h := estimate (ps.map Piece.a)
  dsimp only at h
  have hm : M ps = (glue (ps.map Piece.a)).S := (total _).symm
  rw [hm]
  grind only

theorem profile_rayleigh (ps : List Piece) (hp : ∀ p ∈ ps, p.criterion (M ps)) :
    (product ps).all * (product ps).both ≤ (product ps).first * (product ps).second := by
  have h := profile_estimate ps
  dsimp only at h
  rw [contributions_eq] at h
  have ht : 0 ≤ bounds (M ps) (ps.map Piece.a) := by
    apply bounds_nonneg
    intro a ha
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
    rw [← Piece.contribution_eq]
    exact Piece.contribution_nonneg _ _ (hp _ hp')
  grind only

end Proportional
