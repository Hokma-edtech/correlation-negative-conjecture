import Std

/-!
# Balancing two rates in a three-terminal table

Here x,y,z denote the normalized pair entries and a,b,c are scaled
derivatives. The finite polynomial sign checks enter as hypotheses.
The two final theorems include the signs of the translated terms.
-/
namespace BalancedArm

open Lean.Grind Std
variable {R : Type} [CommRing R]
set_option maxHeartbeats 2000000

def Q (x y z : R) := x*y+x*z+y*z
def L (x y b c : R) := x*(b+c)+y*c
def W (x y z a b d r : R) := y*d-r*b+(y+z)*(x*b-y*a)
def eta (x y z a b c d : R) := d-(y+z)*a-(x+z)*b-(x+y)*c
def shifted (s f t q : R) := s-t*f-t^2*q
def margin (f t q u : R) := f+2*t*q-u

theorem scale (n x y z a b c d r : R) :
    L (n*x) (n*y) b c = n*L x y b c ∧
    n*d-(n*y+n*z)*a-(n*x+n*z)*b-(n*x+n*y)*c = n*eta x y z a b c d ∧
    n*(y*d-r*b)+(n*y+n*z)*(x*b-y*a) = n*W x y z a b d r := by
  unfold L eta W
  constructor
  · grind only
  · constructor <;> grind only

theorem balance (x y a₀ b c t : R) (h₁ : t*a₀=x) (h₂ : t*b=y) :
    t*Q a₀ b c = L x y b c ∧ y*a₀=x*b := by
  subst x; subst y
  unfold Q L
  constructor <;> grind only

theorem connected (x y z a b c d r a₀ t : R)
    (h₁ : t*a₀=x) (h₂ : t*b=y) :
    b*shifted (r-Q x y z) (eta x y z a b c d) t (Q a₀ b c)
      = -W x y z a b d r := by
  subst x; subst y
  unfold shifted eta W Q
  grind only

theorem certificate (x y z a b c d r a₀ t : R)
    (h₁ : t*a₀=x) (h₂ : t*b=y) :
    y*(margin (eta x y z a b c d) t (Q a₀ b c) (-c) -
        (a₀+b)*shifted (r-Q x y z) (eta x y z a b c d) t (Q a₀ b c)) =
      y*(eta x y z a b c d+2*L x y b c+c)+(x+y)*W x y z a b d r := by
  have hb := balance x y a₀ b c t h₁ h₂
  have hw := connected x y z a b c d r a₀ t h₁ h₂
  unfold margin
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R]

private theorem cancel {x y : R} (hx : 0 < x) (h : 0 ≤ x*y) : 0 ≤ y := by
  by_cases hy : 0 ≤ y
  · exact hy
  · have := OrderedRing.mul_pos hx (show 0 < -y by grind)
    grind

theorem neighbours (m s : R) (hm : 0 ≤ m) :
    0 ≤ 2*m-m*s+21*m*s^2 := by
  have h₁ : 0 ≤ (s-1)^2 := by
    by_cases h : 0 ≤ s-1
    · have := OrderedRing.mul_nonneg h h
      grind
    · have h' : 0 ≤ 1-s := by grind
      have := OrderedRing.mul_nonneg h' h'
      grind
  have h₂ : 0 ≤ s^2 := by
    by_cases h : 0 ≤ s
    · have := OrderedRing.mul_nonneg h h
      grind
    · have h' : 0 ≤ -s := by grind
      have := OrderedRing.mul_nonneg h' h'
      grind
  have := OrderedRing.mul_nonneg hm (show 0 ≤ 2-s+21*s^2 by grind)
  grind

theorem discriminant (x y z s : R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 < z) (hs : 0 ≤ s) (hd : s*Q x y z+s^2 ≤ x*y*z) :
    s*(x+y) ≤ x*y := by
  have := OrderedRing.mul_nonneg hs (OrderedRing.mul_nonneg hx hy)
  have := OrderedRing.mul_nonneg hs hs
  unfold Q at hd
  have := cancel hz (show 0 ≤ z*(x*y-s*(x+y)) by grind)
  grind

theorem negative (x y z a b c d r a₀ t : R)
    (h₁ : t*a₀=x) (h₂ : t*b=y) (hy : 0 < y) (ht : 0 < t)
    (hL : 0 ≤ L x y b c)
    (hH : 0 ≤ eta x y z a b c d+2*L x y b c+c)
    (hC : 0 ≤ y*(eta x y z a b c d+2*L x y b c+c)+(x+y)*W x y z a b d r) :
    0 ≤ Q a₀ b c ∧ 0 ≤ margin (eta x y z a b c d) t (Q a₀ b c) (-c) ∧
      (a₀+b)*shifted (r-Q x y z) (eta x y z a b c d) t (Q a₀ b c) ≤
        margin (eta x y z a b c d) t (Q a₀ b c) (-c) := by
  have hb := balance x y a₀ b c t h₁ h₂
  have he := certificate x y z a b c d r a₀ t h₁ h₂
  rw [← he] at hC
  have := cancel hy hC
  have := cancel ht (show 0 ≤ t*Q a₀ b c by grind)
  unfold margin at *
  grind

theorem nonnegative (x y z a₀ b c f s t : R)
    (h₁ : t*a₀=x) (h₂ : t*b=y) (hx : 0 ≤ x) (hy : 0 < y)
    (hz : 0 < z) (ht : 0 < t) (hc : 0 ≤ c)
    (hs : 0 ≤ s) (hd : s*Q x y z+s^2 ≤ x*y*z)
    (hL : 0 ≤ L x y b c) (hJ : 0 ≤ f+L x y b c) :
    0 ≤ Q a₀ b c ∧ 0 ≤ margin f t (Q a₀ b c) 0 ∧
      (a₀+b+c)*shifted s f t (Q a₀ b c) ≤ margin f t (Q a₀ b c) 0 := by
  have hb := balance x y a₀ b c t h₁ h₂
  have hq := cancel ht (show 0 ≤ t*Q a₀ b c by grind)
  have hd' := discriminant x y z s hx (show 0 ≤ y by grind) hz hs hd
  have hy' : 0 ≤ y := by grind
  have hu : 0 < x+y := by grind
  have hm := cancel ht (show 0 ≤ t*(a₀+b+c) by
    have := OrderedRing.mul_nonneg (show 0 ≤ t by grind) hc
    grind)
  have hS : shifted s f t (Q a₀ b c) ≤ s := by
    rw [← hb.1] at hJ
    have := OrderedRing.mul_nonneg (show 0 ≤ t by grind) hJ
    unfold shifted
    grind
  have hw := OrderedRing.mul_nonneg hm (show 0 ≤ s-shifted s f t (Q a₀ b c) by grind)
  have hv := OrderedRing.mul_nonneg hm (show 0 ≤ x*y-s*(x+y) by grind)
  have hn : 0 ≤ x^2+x*y+y^2 := by
    have := OrderedRing.mul_nonneg hx hx
    have := OrderedRing.mul_nonneg hx hy'
    have := OrderedRing.mul_nonneg hy' hy'
    grind
  have he : (x+y)*L x y b c - (a₀+b+c)*x*y = c*(x^2+x*y+y^2) := by
    unfold L
    grind only
  have := OrderedRing.mul_nonneg hc hn
  have := cancel hu (show 0 ≤ (x+y)*(L x y b c-(a₀+b+c)*s) by grind)
  unfold margin
  grind

end BalancedArm
