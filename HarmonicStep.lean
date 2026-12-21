import Std

/-!
# First variation of the ungrounded determinant

The matrix-tree formula, harmonic extension and block inversion are
proved in the article. This module checks the two determinant updates,
the edgewise summation-by-parts identity, and the complete square over
any finite list of edges, including its sign and vanishing conditions.
-/
namespace HarmonicStep
open Lean.Grind Std
variable {R : Type} [CommRing R]

def det2 (a b c : R) := a*c - b^2

/-- The inverse changes in the direction minus vv-transpose. -/
theorem inverse_minor (a b c x y t : R) :
    det2 (a-t*x^2) (b-t*x*y) (c-t*y^2) =
      det2 a b c - t*(y^2*a-2*x*y*b+x^2*c) := by
  unfold det2
  grind only

/-- A common harmonic row at the two endpoints of a probe. -/
theorem common_row (a b c z : R) :
    det2 (a+z) (b+z) (c+z) = det2 a b c + (a+c-2*b)*z := by
  unfold det2
  grind only

structure Item (R : Type) where
  w : R
  x : R
  y : R
  u : R
  v : R

def wedge (e : Item R) := e.y*e.u - e.x*e.v
def dropV (e : Item R) := e.y-e.x
def boundary (e : Item R) :=
  e.x*e.u*(e.w*(e.x-e.y)) + e.y*e.v*(e.w*(e.y-e.x))
  - e.x^2*(e.w*(e.u-e.v)) - e.y^2*(e.w*(e.v-e.u))
def energy (e : Item R) := e.w * (dropV e)^2
def raw (e : Item R) := e.w * (wedge e)^2
def residual (h : R) (e : Item R) := e.y*(e.u-h)-e.x*(e.v-h)
def cost (h : R) (e : Item R) := e.w*(residual h e)^2

theorem divergence (e : Item R) :
    e.w * dropV e * wedge e = boundary e := by
  unfold dropV wedge boundary
  grind only

theorem edge_square (h : R) (e : Item R) :
    cost h e = raw e - 2*h*boundary e + h^2*energy e := by
  rw [← divergence]
  unfold cost raw residual energy wedge dropV
  grind only

def total (es : List (Item R)) (g : Item R → R) := (es.map g).sum

theorem sum_square (h : R) (es : List (Item R)) :
    total es (cost h) =
      total es raw - 2*h*total es boundary + h^2*total es energy := by
  induction es with
  | nil => simp [total]; grind only
  | cons e es ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, edge_square]
    rw [ih]
    grind only

/-- The hypothesis is the boundary contribution after summing by parts. -/
theorem complete (h : R) (es : List (Item R))
    (hb : total es boundary = h * total es energy) :
    total es raw - h^2*total es energy = total es (cost h) := by
  rw [sum_square, hb]
  grind only

/-- Zero residual propagates a common value across an edge. -/
theorem propagate (h : R) (e : Item R)
    (hr : residual h e = 0) (hu : e.u = h) :
    e.x*(e.v-h) = 0 := by
  unfold residual at hr
  rw [hu] at hr
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem positive_cost (h : R) (e : Item R) (hw : 0 ≤ e.w) :
    0 ≤ cost h e :=
  OrderedRing.mul_nonneg hw (show 0 ≤ (residual h e)^2 from OrderedRing.sq_nonneg)

theorem total_nonneg (h : R) (es : List (Item R))
    (hw : ∀ e ∈ es, 0 ≤ e.w) : 0 ≤ total es (cost h) := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    have h1 := positive_cost h e (hw e (by simp))
    have h2 := ih (fun a ha => hw a (by simp [ha]))
    unfold total at *
    simp only [List.map_cons, List.sum_cons]
    grind

theorem semidefinite (h : R) (es : List (Item R))
    (hw : ∀ e ∈ es, 0 ≤ e.w)
    (hb : total es boundary = h * total es energy) :
    h^2*total es energy ≤ total es raw := by
  have hc := complete h es hb
  have hp := total_nonneg h es hw
  grind

theorem kernel (h : R) (es : List (Item R))
    (hw : ∀ e ∈ es, 0 < e.w)
    (hz : total es (cost h) = 0) :
    ∀ e ∈ es, residual h e = 0 := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have hw1 := hw e (by simp)
    have hw2 : ∀ a ∈ es, 0 < a.w := fun a ha => hw a (by simp [ha])
    have h1 := positive_cost h e (by grind)
    have h2 := total_nonneg h es (fun a ha => by have := hw2 a ha; grind)
    have h3 : cost h e + total es (cost h) = 0 := by
      simpa only [total, List.map_cons, List.sum_cons] using hz
    have h4 := ih hw2 (by grind)
    have h5 : residual h e = 0 := by
      have h6 : e.w * (residual h e)^2 = 0 := by exact (show cost h e = 0 by grind)
      have h7 : 0 ≤ (residual h e)^2 := OrderedRing.sq_nonneg
      have h8 : (residual h e)^2 = 0 := by
        apply Classical.byContradiction
        intro hm
        have := OrderedRing.mul_pos hw1 (show 0 < (residual h e)^2 by grind)
        grind
      by_cases hp : 0 < residual h e
      · have := OrderedRing.mul_pos hp hp
        grind
      by_cases hn : residual h e < 0
      · have hneg : 0 < -residual h e := by grind
        have := OrderedRing.mul_pos hneg hneg
        grind
      grind
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact h5
    · exact h4 a ha

end HarmonicStep
