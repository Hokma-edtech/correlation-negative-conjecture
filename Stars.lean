import Gluing
import Interface
/-!
Local expressions for the four contact stars.
Write a,b for the arms at 0,1 and c,d for those at 2,3.
Use t = 0 for a single star and t = 1/λ for a double star with central
weight λ > 0. Dividing all its partition masses by λ before normalization
gives the common coefficient q = 1 / D.
-/
namespace ForestStars

def normalizer (u v t : Rat) : Rat := 1+u+v+t*(1+u)*(1+v)

theorem normalizer_pos {u v t : Rat} (hu : 0 < u) (hv : 0 < v) (ht : 0 ≤ t) :
    0 < normalizer u v t := by
  have hw := Rat.mul_nonneg (Rat.mul_nonneg ht
    (by grind : 0 ≤ 1 + u)) (by grind : 0 ≤ 1 + v)
  unfold normalizer
  grind

theorem parameter_identities {u v t q : Rat} (hq : normalizer u v t * q = 1) :
    let A := v*(1+t*(1+u))*q
    let B := u*(1+t*(1+v))*q
    let s := u*v*q
    1-A=(1+u)*(1+t)*q ∧
    1-B=(1+v)*(1+t)*q ∧
    1-A-B+s*t=(1+t)*q ∧
    A*B=s*(1-A-B+s*t+t) := by
  unfold normalizer at hq
  dsimp only
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

/-- Tree mass on the complete graph with the indicated six edge weights.
The two aligned edges have masses m,n and the four other edges form the
matrix with rows (x,y) and (z,w). -/
def tree (m n x y z w : Rat) : Rat :=
  m*n*(x+y+z+w)+m*(x+z)*(y+w)+n*(x+y)*(z+w)+
  x*y*z+x*y*w+x*z*w+y*z*w

/-- Relative to the pair model augmented by the four triple terms, these are
the residual masses of the three double pairs and the four triples. -/
theorem pair_triple_residuals {a b c d t q : Rat}
    (hq : normalizer (a+b) (c+d) t * q = 1) :
    let m := a*b*(1+t*(1+c+d))*q
    let n := c*d*(1+t*(1+a+b))*q
    let x := a*c*q
    let y := a*d*q
    let z := b*c*q
    let w := b*d*q
    let f := a*c*d*(1+t*(1+a+b))*q*q
    let g := b*c*d*(1+t*(1+a+b))*q*q
    let i := a*b*c*(1+t*(1+c+d))*q*q
    let j := a*b*d*(1+t*(1+c+d))*q*q
    let P := a*b*c*d*q*q
    a*b*c*d*t*q-m*n = -P-t*P ∧
    -(x*w) = -P ∧ -(y*z) = -P ∧
    a*c*d*q-x*y-n*(x+y)-f=P ∧
    b*c*d*q-z*w-n*(z+w)-g=P ∧
    a*b*c*q-x*z-m*(x+z)-i=P ∧
    a*b*d*q-y*w-m*(y+w)-j=P := by
  dsimp only
  unfold normalizer at hq
  repeat' apply And.intro
  all_goals grind

set_option maxHeartbeats 2000000 in
theorem connected_residual {a b c d t q : Rat}
    (hq : normalizer (a+b) (c+d) t * q = 1) :
    let m := a*b*(1+t*(1+c+d))*q
    let n := c*d*(1+t*(1+a+b))*q
    let x := a*c*q
    let y := a*d*q
    let z := b*c*q
    let w := b*d*q
    let f := a*c*d*(1+t*(1+a+b))*q*q
    let g := b*c*d*(1+t*(1+a+b))*q*q
    let i := a*b*c*(1+t*(1+c+d))*q*q
    let j := a*b*d*(1+t*(1+c+d))*q*q
    let P := a*b*c*d*q*q
    let s := (a+b)*(c+d)*q
    let twiceK := P*(2*(1+t)*q+t)
    a*b*c*d*q-tree m n x y z w -
      (f*(m+z+w)+g*(m+x+y)+i*(n+y+w)+j*(n+x+z))
      = twiceK-P-t*P*s := by
  dsimp only
  unfold normalizer at hq
  unfold tree
  grind

/-- The correction after any further gluing depends only on the total
external mass v of the four cross pairs. Products with states of rank
two or greater vanish and either aligned join contributes zero. -/
theorem residual_totals (P L twiceK s v : Rat) :
    let total := 4*P + 2*(-P) + (-P-L) + (twiceK-P-L*s)
    let aligned := 2*P + 2*(-P)
    let crossed := 2*P + (-P) + (-P-L)
    total=twiceK-L*(1+s) ∧ aligned=0 ∧ crossed = -L ∧
    total + crossed*v = twiceK-L*(1+s+v) := by
  dsimp only
  repeat' apply And.intro
  all_goals grind

open ForestAssembly

/-- Parameterization for a star in terms of the two groups and the
proportions carried by their first arms. -/
def normalized (u v r h t q : Rat) : Atom :=
  ⟨u*v*q, r, h, v*(1+t*(1+u))*q, u*(1+t*(1+v))*q, t⟩

theorem normalized_admissible {u v r h t q : Rat}
    (hu : 0 < u) (hv : 0 < v) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hr' : 0 ≤ 1-r) (hh : 0 ≤ h) (hh' : 0 ≤ 1-h)
    (hq : normalizer u v t * q = 1) : (normalized u v r h t q).Admissible := by
  have hp : 0 < q := by
    rw [← Rat.inv_eq_of_mul_eq_one hq]
    exact Rat.inv_pos.mpr (normalizer_pos hu hv ht)
  have hn := Rat.le_of_lt hp
  have h1 : 0 ≤ 1+t := by grind
  have h2 : 0 ≤ 1+u := by grind
  have h3 : 0 ≤ 1+v := by grind
  obtain ⟨hA,hB,he,hm⟩ := parameter_identities hq
  refine ⟨Rat.le_of_lt (Rat.mul_pos (Rat.mul_pos hu hv) hp),hr,hr',hh,hh',?_,?_,?_,?_⟩
  · simp only [normalized]
    rw [hA]
    exact Rat.mul_nonneg (Rat.mul_nonneg h2 h1) hn
  · simp only [normalized]
    rw [hB]
    exact Rat.mul_nonneg (Rat.mul_nonneg h3 h1) hn
  · simp only [Atom.eta, normalized]
    rw [he]
    exact Rat.mul_nonneg h1 hn
  · simp only [Atom.eta, normalized]
    rw [hm]
    grind only

/-- The star and double star share this definition. -/
def star (a b c d t : Rat) : Atom :=
  normalized (a+b) (c+d) (a/(a+b)) (c/(c+d)) t (normalizer (a+b) (c+d) t)⁻¹

private theorem proportions {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < a+b) :
    0 ≤ a/(a+b) ∧ 0 ≤ 1-a/(a+b) := by
  have h := Rat.le_of_lt (Rat.inv_pos.mpr hu)
  have hm := Rat.mul_inv_cancel _ (Rat.ne_of_gt hu)
  have hp := Rat.mul_nonneg hb h
  rw [Rat.div_def]
  exact ⟨Rat.mul_nonneg ha h, by grind⟩

theorem star_admissible {a b c d t : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hu : 0 < a+b) (hv : 0 < c+d) :
    (star a b c d t).Admissible := by
  have hr := proportions ha hb hu
  have hh := proportions hc hd hv
  exact normalized_admissible hu hv ht hr.1 hr.2 hh.1 hh.2
    (Rat.mul_inv_cancel _ (Rat.ne_of_gt (normalizer_pos hu hv ht)))

/-- Direct formulas for all ten entries in the profile of a star. -/
def rawProfile (a b c d t q : Rat) : Profile :=
  let P := a*b*c*d*q*q
  ⟨a*c*q,a*d*q,b*c*q,b*d*q,
   a*c*d*(1+t*(1+a+b))*q*q, b*c*d*(1+t*(1+a+b))*q*q,
   a*b*c*(1+t*(1+c+d))*q*q, a*b*d*(1+t*(1+c+d))*q*q,
   t*P, P*(2*(1+t)*q+t)⟩

set_option maxHeartbeats 2000000 in
private theorem raw_identity {u v r h t q : Rat}
    (hq : normalizer u v t * q = 1) :
    (normalized u v r h t q).toProfile =
    rawProfile (u*r) (u*(1-r)) (v*h) (v*(1-h)) t q := by
  have he := (parameter_identities hq).2.2.1
  simp only [normalized,Atom.toProfile,Atom.P,Atom.C,Atom.R,Atom.eta,rawProfile]
  rw [he]
  congr 1 <;> grind only

theorem star_profile {a b c d t : Rat}
    (ht : 0 ≤ t) (hu : 0 < a+b) (hv : 0 < c+d) :
    (star a b c d t).toProfile =
    rawProfile a b c d t (normalizer (a+b) (c+d) t)⁻¹ := by
  have hn := Rat.mul_inv_cancel _ (Rat.ne_of_gt (normalizer_pos hu hv ht))
  have ha : (a+b)*(a/(a+b))=a := by
    rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt hu)]
  have hb : (a+b)*(1-a/(a+b))=b := by grind
  have hc : (c+d)*(c/(c+d))=c := by
    rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt hv)]
  have hd : (c+d)*(1-c/(c+d))=d := by grind
  unfold star
  rw [raw_identity hn, ha,hb,hc,hd]

/-- Coefficient for a contact on one row or one column.
At zero products the convention 0/0 = 0 in Rat is harmless. -/
def coefficient (x y d : Rat) : Rat := d*(x+y)/(x*y)

private theorem angle {x y d : Rat} (H : ForestInterface.Admissible x y d) :
    let h := x/(x+y)
    let a := coefficient x y d
    0 ≤ x+y ∧ 0 ≤ h ∧ 0 ≤ 1-h ∧ 0 ≤ 1-a ∧
    (x+y)*h = x ∧ (x+y)*(1-h)=y ∧ a*(x+y)*(h*(1-h))=d := by
  have hx := H.x_nonneg
  have hy := H.y_nonneg
  have hd := H.nonneg
  have hd₁ := H.le_x
  have hd₂ := H.le_y
  have hb := H.bound
  dsimp only
  by_cases hs : 0 < x+y
  · have hh := proportions hx hy hs
    have hu : (x+y)*(x/(x+y))=x := by
      rw [Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt hs)]
    have hv : (x+y)*(1-x/(x+y))=y := by grind
    refine ⟨Rat.le_of_lt hs, hh.1, hh.2, ?_, hu, hv, ?_⟩
    · by_cases hp : 0 < x*y
      · apply Rat.le_of_mul_le_mul_right _ hp
        unfold coefficient
        have he := Rat.div_mul_cancel (a:=d*(x+y)) (Rat.ne_of_gt hp)
        grind
      · have hn := Rat.mul_nonneg hx hy
        have hz : x*y = 0 := by grind
        unfold coefficient
        rw [hz, Rat.div_def, Rat.inv_zero]
        grind
    · have hxy : coefficient x y d * (x*y) = d*(x+y) := by
        by_cases hp : x*y = 0
        · have hd0 : d = 0 := by
            rcases Rat.mul_eq_zero.mp hp with h | h <;> grind
          rw [hd0,hp]
          grind
        · exact Rat.div_mul_cancel hp
      have ha : coefficient x y d * ((x+y)*(x/(x+y)) * ((x+y)*(1-x/(x+y)))) = d*(x+y) := by
        rw [hu,hv,hxy]
      have he : (coefficient x y d*(x+y)*(x/(x+y)*(1-x/(x+y)))-d)*(x+y)=0 := by
        grind
      rcases Rat.mul_eq_zero.mp he with h|h <;> grind
  · have hz : x = 0 ∧ y = 0 ∧ d = 0 := by grind
    obtain ⟨rfl,rfl,rfl⟩ := hz
    unfold coefficient
    simp only [Rat.div_def, Rat.zero_mul, Rat.add_zero]
    grind

def row (r x y d : Rat) : Atom :=
  ⟨x+y,r,x/(x+y),coefficient x y d,0,0⟩

def column (h x y d : Rat) : Atom :=
  ⟨x+y,x/(x+y),h,0,coefficient x y d,0⟩

theorem row_admissible {r x y d : Rat} (hr : r = 0 ∨ r = 1)
    (H : ForestInterface.Admissible x y d) :
    (row r x y d).Admissible := by
  obtain ⟨hs,h,h',hA,_,_,_⟩ := angle H
  refine ⟨hs,?_,?_,h,h',hA,?_,?_,?_⟩
  all_goals simp only [row, Atom.eta, Atom.P, Atom.R]
  all_goals rcases hr with rfl|rfl <;> grind

theorem column_admissible {h x y d : Rat} (hh : h = 0 ∨ h = 1)
    (H : ForestInterface.Admissible x y d) :
    (column h x y d).Admissible := by
  obtain ⟨hs,r,r',hB,_,_,_⟩ := angle H
  refine ⟨hs,r,r',?_,?_,?_,hB,?_,?_⟩
  all_goals simp only [column, Atom.eta, Atom.P, Atom.C]
  all_goals rcases hh with rfl|rfl <;> grind

theorem row_profile {r x y d : Rat} (hr : r = 0 ∨ r = 1)
    (H : ForestInterface.Admissible x y d) :
    (row r x y d).toProfile =
    ⟨r*x,r*y,(1-r)*x,(1-r)*y,r*d,(1-r)*d,0,0,0,0⟩ := by
  obtain ⟨_,_,_,_,hx,hy,hd⟩ := angle H
  simp only [Atom.toProfile, Atom.eta, Atom.R, Atom.C, Atom.P, row]
  rcases hr with rfl|rfl <;> congr 1 <;> grind

theorem column_profile {h x y d : Rat} (hh : h = 0 ∨ h = 1)
    (H : ForestInterface.Admissible x y d) :
    (column h x y d).toProfile =
    ⟨h*x,(1-h)*x,h*y,(1-h)*y,0,0,h*d,(1-h)*d,0,0⟩ := by
  obtain ⟨_,_,_,_,hx,hy,hd⟩ := angle H
  simp only [Atom.toProfile, Atom.eta, Atom.R, Atom.C, Atom.P, column]
  rcases hh with rfl|rfl <;> congr 1 <;> grind

/-- Raw local input data. Each three-contact piece is specified by its pair
masses and its excess. The inequalities on those data are the three-terminal
hypotheses, not hypotheses on the assembled Rayleigh difference. -/
inductive Piece where
  | arm (a b c d t : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hd : 0 ≤ d) (ht : 0 ≤ t) (hu : 0 < a+b) (hv : 0 < c+d)
  | horizontal (r x y H d : Rat) (hr : r = 0 ∨ r = 1)
      (hx : 0 ≤ x) (hy : 0 ≤ y) (hH : 0 ≤ H) (hd : 0 ≤ d)
      (hs : d^2 + d*(x*y + H*(x+y)) ≤ x*y*H)
  | vertical (h x y H d : Rat) (hh : h = 0 ∨ h = 1)
      (hx : 0 ≤ x) (hy : 0 ≤ y) (hH : 0 ≤ H) (hd : 0 ≤ d)
      (hs : d^2 + d*(x*y + H*(x+y)) ≤ x*y*H)

namespace Piece

def atom : Piece → Atom
  | .arm a b c d t .. => star a b c d t
  | .horizontal r x y _ d .. => row r x y d
  | .vertical h x y _ d .. => column h x y d

/-- The effective activities of the two aligned edges. -/
def par₁ : Piece → Rat
  | .arm a b c d t .. => a*b*(1+t*(1+c+d))*(normalizer (a+b) (c+d) t)⁻¹
  | .horizontal .. => 0
  | .vertical _ _ _ H .. => H

def par₂ : Piece → Rat
  | .arm a b c d t .. => c*d*(1+t*(1+a+b))*(normalizer (a+b) (c+d) t)⁻¹
  | .horizontal _ _ _ H .. => H
  | .vertical .. => 0

theorem admissible (p : Piece) : p.atom.Admissible := by
  cases p with
  | arm _ _ _ _ _ ha hb hc hd ht hu hv => exact star_admissible ha hb hc hd ht hu hv
  | horizontal _ _ _ _ _ hr hx hy hH hd hs =>
    exact row_admissible hr (ForestInterface.admissible_of_schubr hx hy hH hd hs)
  | vertical _ _ _ _ _ hh hx hy hH hd hs =>
    exact column_admissible hh (ForestInterface.admissible_of_schubr hx hy hH hd hs)

theorem admissible_list (ps : List Piece) :
    ∀ v ∈ ps.map atom, v.Admissible := by
  intro v hv
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
  exact p.admissible

/-- Algebraic conclusion for arbitrary lists, allowing parallel translations. -/
theorem determinant (ps : List Piece) (a b : Rat) :
    let p := assemble (ps.map atom)
    p.det^2 ≤ (p.A+b*p.u)*(p.B+a*p.u) - (p.n+a*p.A+b*p.B+a*b*p.u)*p.u := by
  have hb := determinant_bound (ps.map atom) (admissible_list ps)
  dsimp only at hb ⊢
  grind only

theorem sign (ps : List Piece) (a b : Rat) :
    let p := assemble (ps.map atom)
    (p.n+a*p.A+b*p.B+a*b*p.u)*p.u ≤ (p.A+b*p.u)*(p.B+a*p.u) :=
  rayleigh_translated (ps.map atom) (admissible_list ps) a b

end Piece


namespace Piece

/-- The actual masses on a star, normalized by the separated state.
For t = 0 this is the table of a single four-arm star. For t > 0 it is
that of two stars joined by one edge of weight 1/t. -/
def armTable (a b c d t : Rat) : ForestGluing.Table :=
  let q := (normalizer (a+b) (c+d) t)⁻¹
  ⟨a*b*(1+t*(1+c+d))*q, c*d*(1+t*(1+a+b))*q,
   a*c*q, a*d*q, b*c*q, b*d*q, a*c*d*q, b*c*d*q, a*b*c*q, a*b*d*q,
   a*b*c*d*t*q, 0, 0, a*b*c*d*q⟩

/-- Input tables use the masses themselves, without the model correction. -/
def actual : Piece → ForestGluing.Table
  | .arm a b c d t .. => armTable a b c d t
  | .horizontal r x y H d .. =>
    let T := x*y+H*(x+y)+d
    ⟨0,H,r*x,r*y,(1-r)*x,(1-r)*y,r*T,(1-r)*T,0,0,0,0,0,0⟩
  | .vertical h x y H d .. =>
    let T := x*y+H*(x+y)+d
    ⟨H,0,h*x,(1-h)*x,h*y,(1-h)*y,0,0,h*T,(1-h)*T,0,0,0,0⟩

def correction : Piece → Rat
  | .arm a b c d t .. =>
    let q := (normalizer (a+b) (c+d) t)⁻¹
    a*b*c*d*q*q
  | .horizontal .. => 0
  | .vertical .. => 0

def model (v : Piece) : ForestGluing.Piece :=
  ⟨v.par₁,v.par₂,v.correction,v.atom⟩

set_option maxHeartbeats 3000000 in
private theorem star_actual {a b c d t q : Rat}
    (hq : normalizer (a+b) (c+d) t * q = 1) :
    let m := a*b*(1+t*(1+c+d))*q
    let n := c*d*(1+t*(1+a+b))*q
    let p : ForestGluing.Coordinates := ⟨m,n,a*b*c*d*q*q,rawProfile a b c d t q⟩
    p.eval =
      ⟨m,n,a*c*q,a*d*q,b*c*q,b*d*q,a*c*d*q,b*c*d*q,a*b*c*q,a*b*d*q,
       a*b*c*d*t*q,0,0,a*b*c*d*q⟩ := by
  obtain ⟨hm,hx,hy,hf,hg,hi,hj⟩ := pair_triple_residuals hq
  have h := connected_residual hq
  simp only [ForestGluing.Coordinates.eval, rawProfile, Profile.S,
    ForestGluing.Table.mk.injEq, true_and]
  repeat' apply And.intro
  · grind only
  · grind only
  · grind only
  · grind only
  · grind only
  · grind only
  · grind only
  · unfold ForestGluing.Coordinates.tree
    unfold tree at h
    grind only

/-- The modeled table agrees with every entry of each input table. -/
theorem actual_eq (p : Piece) : p.actual = p.model.coordinates.eval := by
  cases p with
  | arm a b c d t _ _ _ _ ht hu hv =>
    simp only [actual, armTable, model, ForestGluing.Piece.coordinates,
      par₁,par₂,correction,atom]
    rw [star_profile ht hu hv]
    exact (star_actual (Rat.mul_inv_cancel _ (Rat.ne_of_gt
      (normalizer_pos hu hv ht)))).symm
  | horizontal r x y H d hr hx hy hH hd hs =>
    have h := ForestInterface.admissible_of_schubr hx hy hH hd hs
    simp only [actual, model, ForestGluing.Piece.coordinates, par₁,par₂,correction,atom]
    rw [row_profile hr h]
    simp only [ForestGluing.Coordinates.eval, Profile.S,
      ForestGluing.Coordinates.tree, ForestGluing.Table.mk.injEq, true_and]
    rcases hr with rfl|rfl <;> grind only
  | vertical r x y H d hr hx hy hH hd hs =>
    have h := ForestInterface.admissible_of_schubr hx hy hH hd hs
    simp only [actual, model, ForestGluing.Piece.coordinates, par₁,par₂,correction,atom]
    rw [column_profile hr h]
    simp only [ForestGluing.Coordinates.eval, Profile.S,
      ForestGluing.Coordinates.tree, ForestGluing.Table.mk.injEq, true_and]
    rcases hr with rfl|rfl <;> grind only

def table : List Piece → ForestGluing.Table
  | [] => ForestGluing.Table.empty
  | p :: ps => p.actual.join (table ps)

theorem table_eq (ps : List Piece) : table ps = ForestGluing.glue (ps.map model) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [table, actual_eq, ih, List.map_cons, ForestGluing.glue]

/-- Pairwise negative correlation for all products of the explicit local
tables. This statement has no hypothesis on the assembled table. -/
theorem table_rayleigh (ps : List Piece) :
    (table ps).all * (table ps).both ≤ (table ps).first * (table ps).second := by
  rw [table_eq]
  apply ForestGluing.glued_rayleigh
  intro q hq
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  exact p.admissible


/-- Final version for two marked edges with arbitrary nonnegative rational
activities. These are the four weighted numerators, so no denominators
are needed. -/
theorem table_negative (ps : List Piece) (e f : Rat) (he : 0 ≤ e) (hf : 0 ≤ f) :
    let t := table ps
    let joint := e*f*t.both
    let first := e*t.first + joint
    let second := f*t.second + joint
    let total := t.all + e*t.first + f*t.second + joint
    joint*total ≤ first*second := by
  dsimp only
  have hc := Rat.mul_le_mul_of_nonneg_left (table_rayleigh ps) (Rat.mul_nonneg he hf)
  grind only

end Piece

end ForestStars
