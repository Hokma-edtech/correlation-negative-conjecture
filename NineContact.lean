import Std

/-!
The contact estimate on nine vertices. A row stores the weighted quantities
for one contact. The graph expansion and the final determinant test are
separate. The scaled polarization formula below gives the local hypothesis
in the list estimate by positive semidefiniteness of the five-variable form.
-/
namespace NineContact
open Lean.Grind Std
set_option maxHeartbeats 1800000

variable {R : Type} [CommRing R]

def psi (f x y u v : R) := u^2 - 4*x*y + 4*f*v

theorem lift (d f x y u v a b c e g l m n p : R) :
    d^2 * psi f x y u v + d * (2*u*e - 4*(x*c+y*b) + 4*(f*g+v*a)) +
      psi a b c e g + 2*u*n - 4*(x*m+y*l) + 4*f*p =
    psi (d*f+a) (d*x+b) (d*y+c) (d*u+e) (d*v+g) +
      2*u*n - 4*(x*m+y*l) + 4*f*p := by
  unfold psi
  grind only

theorem second (f x y u a b c X Y W : R) :
    2*u*(2*a*b*c) - 4*(x*(b^2*c)+y*(a^2*c)) +
      4*f*(a^2*X+b^2*Y-a*b*W) =
    4*c*(a*b*u-b^2*x-a^2*y)+4*f*(a^2*X+b^2*Y-a*b*W) := by
  grind only

def form (w z f x y u v t p : R) := w * psi f x y u v + 2*t^2 + z*p^2

def polar (w z f x y u v t p F X Y U V T P : R) :=
  w*(u*U-2*(x*Y+X*y)+2*(f*V+F*v))+2*t*T+z*p*P

theorem polarization (w z f x y u v t p F X Y U V T P h r : R) :
    form w z (h*f-r*F) (h*x-r*X) (h*y-r*Y) (h*u-r*U)
      (h*v-r*V) (h*t-r*T) (h*p-r*P) =
    h^2*form w z f x y u v t p - 2*h*r*polar w z f x y u v t p F X Y U V T P +
      r^2*form w z F X Y U V T P := by
  unfold form polar psi
  grind only

/-- mass is the activity, a the share, r its reciprocal. -/
structure Row (R : Type) where
  mass : R
  a : R
  r : R
  val : R
  pair : R

def energy (xs : List (Row R)) := (xs.map (fun x => x.mass*x.a*x.val)).sum
def pairing (xs : List (Row R)) := (xs.map (fun x => x.mass*x.pair)).sum
def total (xs : List (Row R)) := (xs.map Row.mass).sum
def gap (x : Row R) (h y : R) := h^2*x.val - 2*h*x.r*x.pair + x.r^2*y

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem local_bound (x : Row R) (h y : R)
    (hm : 0 ≤ x.mass) (ha : 0 ≤ x.a) (hr : x.a*x.r=1)
    (hc : x.r ≤ 2) (hy : 0 ≤ y) (hg : 0 ≤ gap x h y) :
    0 ≤ h^2*(x.mass*x.a*x.val) - 2*h*(x.mass*x.pair)+2*x.mass*y := by
  have h₁ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hm ha) hg
  have h₂ := OrderedRing.mul_nonneg
    (OrderedRing.mul_nonneg hm (show 0 ≤ 2-x.r by grind)) hy
  have e : x.mass*x.a*gap x h y + x.mass*(2-x.r)*y =
      h^2*(x.mass*x.a*x.val) - 2*h*(x.mass*x.pair)+2*x.mass*y := by
    unfold gap
    grind only
  grind

theorem sum_bound (xs : List (Row R)) (h y : R)
    (hy : 0 ≤ y)
    (ok : ∀ x ∈ xs, 0 ≤ x.mass ∧ 0 ≤ x.a ∧ x.a*x.r=1 ∧ x.r ≤ 2 ∧ 0 ≤ gap x h y) :
    0 ≤ h^2*energy xs - 2*h*pairing xs + 2*total xs*y := by
  induction xs with
  | nil => simp [energy, pairing, total]; grind
  | cons x xs ih =>
    obtain ⟨hm,ha,hr,hc,hg⟩ := ok x (by simp)
    have h₁ := local_bound x h y hm ha hr hc hy hg
    have h₂ := ih (fun a b => ok a (by simp [b]))
    unfold energy pairing total at *
    simp only [List.map_cons, List.sum_cons]
    grind

theorem contacts (xs : List (Row R)) (h y rest : R)
    (hh : 0 < h) (hw : h = 2*total xs) (hy : 0 ≤ y)
    (hcut : rest ≤ y) (hp : pairing xs = y)
    (ok : ∀ x ∈ xs, 0 ≤ x.mass ∧ 0 ≤ x.a ∧ x.a*x.r=1 ∧ x.r ≤ 2 ∧ 0 ≤ gap x h y) :
    rest ≤ h*energy xs := by
  have aux := sum_bound xs h y hy ok
  have e : 0 ≤ h*(h*energy xs-y) := by grind
  by_cases h' : y ≤ h*energy xs
  · grind
  · have := OrderedRing.mul_pos hh (show 0 < y-h*energy xs by grind)
    grind

end NineContact
