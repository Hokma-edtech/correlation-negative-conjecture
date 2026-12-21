import Pinned

/-!
# A four-by-four connection response test on an enumerated graph

The derivative numerator c is computed from the entire list of forests.
The determinant is for a symmetric zero-diagonal matrix, with the two
ends of f first, followed by the ends of e. All weights are natural.
-/
namespace FourResponse
open ForestReduction ForestPinned

variable {V : Type} [DecidableEq V]

def det4 (a b c d e f : Int) : Int :=
  a^2*f^2 + b^2*e^2 + c^2*d^2 - 2*(a*b*e*f+a*c*d*f+b*c*d*e)

theorem expand (a b c d e f : Int) :
    det4 a b c d e f = (b*e+c*d-a*f)^2 - 4*b*c*d*e := by
  unfold det4
  grind only

/-- Product of diagonal terms minus the off-diagonal square
of the scaled two-by-two Schur complement. -/
theorem minor (a b c d e f : Int) :
    (2*b*d)*(2*c*e) - (b*e+c*d-a*f)^2 = -det4 a b c d e f := by
  rw [expand]
  grind only

/-- The row connecting the two ends of the varying edge. -/
theorem ends (G : List (Edge V)) (f : Edge V) :
    c G f f.a f.b = (mass (forests G) (apart f) : Int)^2 := by
  rw [connection_identity G f f]
  have hj : joint f f = fun _ => false := by
    funext s
    simp [joint,crossed]
  rw [hj]
  have hz (K : List (State V)) : mass K (fun _ => false) = 0 := by
    induction K with
    | nil => rfl
    | cons s K ih => simp [mass] at ih ⊢; exact ih
  rw [hz]
  simp [Int.pow_succ]

def determinant (G : List (Edge V)) (e f : Edge V) : Int :=
  det4 (c G f f.a f.b) (c G f f.a e.a) (c G f f.a e.b)
       (c G f f.b e.a) (c G f f.b e.b) (c G f e.a e.b)

/-- A negative entry in the last position forces a positive determinant,
even after accounting for the squared skew term. -/
theorem strict (a b c d e f : Int) (ha : 0 < a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : f < 0) :
    (b*e-c*d)^2 < det4 a b c d e f := by
  have hx := Int.add_nonneg (Int.mul_nonneg hb he) (Int.mul_nonneg hc hd)
  have hn := Int.mul_pos ha (show 0 < -f by omega)
  have hpos := Int.mul_pos hn (show 0 < a*(-f)+2*(b*e+c*d) by omega)
  have h : det4 a b c d e f =
      (b*e-c*d)^2 + a*(-f)*(a*(-f)+2*(b*e+c*d)) := by
    unfold det4
    grind only
  omega

/-- This is a graph theorem conditional only on the four incident tests
and the sign of the four-coordinate determinant. -/
theorem negative (G : List (Edge V)) (e f : Edge V)
    (hb : 0 ≤ c G f f.a e.a) (hc : 0 ≤ c G f f.a e.b)
    (hd : 0 ≤ c G f f.b e.a) (he : 0 ≤ c G f f.b e.b)
    (test : determinant G e f ≤ 0) : Negative e f G := by
  by_cases zero : e.w = 0 ∨ f.w = 0
  · unfold Negative
    change mass (extensions e f (forests G)) _ * total (extensions e f (forests G)) ≤
      mass (extensions e f (forests G)) _ * mass (extensions e f (forests G)) _
    rw [(deletion_counts e f (forests G)).2.2.2]
    rcases zero with h | h <;> simp [h]
  rw [negative_iff_connection G e f (by omega) (by omega)]
  by_cases empty : mass (forests G) (apart f) = 0
  · unfold c
    rw [empty]
    simp
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hp : 0 < c G f f.a f.b := by
    rw [ends, Int.pow_succ, Int.pow_one]
    exact Int.mul_pos (by omega) (by omega)
  apply Classical.byContradiction
  intro bad
  have h := strict _ _ _ _ _ _ hp hb hc hd he (by omega : c G f e.a e.b < 0)
  have hn := Int.sq_nonneg (c G f f.a e.a * c G f f.b e.b - c G f f.a e.b * c G f f.b e.a)
  unfold determinant at test
  omega


-- Four free activities on the background cycle and two free labels.
def cycle (p q r s : Nat) : List (Edge Nat) :=
  [⟨0,2,p⟩,⟨0,3,q⟩,⟨1,2,r⟩,⟨1,3,s⟩]

def base (p q r s : Int) : Int :=
  (p*s-q*r)^2 + p*s*(1+p+s) + q*r*(1+q+r)

private theorem a01 (p q r s y : Nat) :
    c (cycle p q r s) ⟨0,1,y⟩ 0 1 = ((p : Int)+r+1)^2*((q : Int)+s+1)^2 := by
  change ((1 + (p*(1) + (q*(1) + (p*(q*(1)) + (r*(1) + (p*(r*(1)) + (q*(r*(1)) + (p*(q*(r*(1))) + (s*(1) + (p*(s*(1)) + (q*(s*(1)) + (p*(q*(s*(1))) + (r*(s*(1)) + (p*(r*(s*(1))) + (q*(r*(s*(1))) + (0))))))))))))))) : Nat) : Int) *
      ((1 + (p*(1) + (q*(1) + (p*(q*(1)) + (r*(1) + (0 + (q*(r*(1)) + (0 + (s*(1) + (p*(s*(1)) + (0 + (0 + (r*(s*(1)) + (0 + (0 + (0))))))))))))))) : Nat) : Int) -
      ((1 + (p*(1) + (q*(1) + (p*(q*(1)) + (r*(1) + (0 + (q*(r*(1)) + (0 + (s*(1) + (p*(s*(1)) + (0 + (0 + (r*(s*(1)) + (0 + (0 + (0))))))))))))))) : Nat) : Int) *
      ((0 + (0 + (0 + (0 + (0 + (p*(r*(1)) + (0 + (p*(q*(r*(1))) + (0 + (0 + (q*(s*(1)) + (p*(q*(s*(1))) + (0 + (p*(r*(s*(1))) + (q*(r*(s*(1))) + (0))))))))))))))) : Nat) : Int) = _
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_zero, Int.natCast_one]
  grind only

private theorem a02 (p q r s y : Nat) :
    c (cycle p q r s) ⟨0,1,y⟩ 0 2 = (r : Int)*(r+1 : Int)*((q : Int)+s+1)^2 := by
  change ((1 + (p*(1) + (q*(1) + (p*(q*(1)) + (r*(1) + (p*(r*(1)) + (q*(r*(1)) + (p*(q*(r*(1))) + (s*(1) + (p*(s*(1)) + (q*(s*(1)) + (p*(q*(s*(1))) + (r*(s*(1)) + (p*(r*(s*(1))) + (q*(r*(s*(1))) + (0))))))))))))))) : Nat) : Int) *
      ((0 + (p*(1) + (0 + (p*(q*(1)) + (r*(1) + (0 + (q*(r*(1)) + (0 + (0 + (p*(s*(1)) + (0 + (0 + (r*(s*(1)) + (0 + (0 + (0))))))))))))))) : Nat) : Int) -
      ((1 + (p*(1) + (q*(1) + (p*(q*(1)) + (r*(1) + (0 + (q*(r*(1)) + (0 + (s*(1) + (p*(s*(1)) + (0 + (0 + (r*(s*(1)) + (0 + (0 + (0))))))))))))))) : Nat) : Int) *
      ((0 + (p*(1) + (0 + (p*(q*(1)) + (0 + (p*(r*(1)) + (0 + (p*(q*(r*(1))) + (0 + (p*(s*(1)) + (0 + (p*(q*(s*(1))) + (0 + (p*(r*(s*(1))) + (q*(r*(s*(1))) + (0))))))))))))))) : Nat) : Int) = _
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_zero, Int.natCast_one]
  grind only

private theorem a03 (p q r s y : Nat) :
    c (cycle p q r s) ⟨0,1,y⟩ 0 3 = (s : Int)*(s+1 : Int)*((p : Int)+r+1)^2 := by
  change ((1 + (p*(1) + (q*(1) + (p*(q*(1)) + (r*(1) + (p*(r*(1)) + (q*(r*(1)) + (p*(q*(r*(1))) + (s*(1) + (p*(s*(1)) + (q*(s*(1)) + (p*(q*(s*(1))) + (r*(s*(1)) + (p*(r*(s*(1))) + (q*(r*(s*(1))) + (0))))))))))))))) : Nat) : Int) *
      ((0 + (0 + (q*(1) + (p*(q*(1)) + (0 + (0 + (q*(r*(1)) + (0 + (s*(1) + (p*(s*(1)) + (0 + (0 + (r*(s*(1)) + (0 + (0 + (0))))))))))))))) : Nat) : Int) -
      ((1 + (p*(1) + (q*(1) + (p*(q*(1)) + (r*(1) + (0 + (q*(r*(1)) + (0 + (s*(1) + (p*(s*(1)) + (0 + (0 + (r*(s*(1)) + (0 + (0 + (0))))))))))))))) : Nat) : Int) *
      ((0 + (0 + (q*(1) + (p*(q*(1)) + (0 + (0 + (q*(r*(1)) + (p*(q*(r*(1))) + (0 + (0 + (q*(s*(1)) + (p*(q*(s*(1))) + (0 + (p*(r*(s*(1))) + (q*(r*(s*(1))) + (0))))))))))))))) : Nat) : Int) = _
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_zero, Int.natCast_one]
  grind only

private theorem a12 (p q r s y : Nat) :
    c (cycle p q r s) ⟨0,1,y⟩ 1 2 = (p : Int)*(p+1 : Int)*((q : Int)+s+1)^2 := by
  change ((1 + (p*(1) + (q*(1) + (p*(q*(1)) + (r*(1) + (p*(r*(1)) + (q*(r*(1)) + (p*(q*(r*(1))) + (s*(1) + (p*(s*(1)) + (q*(s*(1)) + (p*(q*(s*(1))) + (r*(s*(1)) + (p*(r*(s*(1))) + (q*(r*(s*(1))) + (0))))))))))))))) : Nat) : Int) *
      ((0 + (p*(1) + (0 + (p*(q*(1)) + (r*(1) + (0 + (q*(r*(1)) + (0 + (0 + (p*(s*(1)) + (0 + (0 + (r*(s*(1)) + (0 + (0 + (0))))))))))))))) : Nat) : Int) -
      ((1 + (p*(1) + (q*(1) + (p*(q*(1)) + (r*(1) + (0 + (q*(r*(1)) + (0 + (s*(1) + (p*(s*(1)) + (0 + (0 + (r*(s*(1)) + (0 + (0 + (0))))))))))))))) : Nat) : Int) *
      ((0 + (0 + (0 + (0 + (r*(1) + (p*(r*(1)) + (q*(r*(1)) + (p*(q*(r*(1))) + (0 + (0 + (0 + (p*(q*(s*(1))) + (r*(s*(1)) + (p*(r*(s*(1))) + (q*(r*(s*(1))) + (0))))))))))))))) : Nat) : Int) = _
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_zero, Int.natCast_one]
  grind only

private theorem a13 (p q r s y : Nat) :
    c (cycle p q r s) ⟨0,1,y⟩ 1 3 = (q : Int)*(q+1 : Int)*((p : Int)+r+1)^2 := by
  change ((1 + (p*(1) + (q*(1) + (p*(q*(1)) + (r*(1) + (p*(r*(1)) + (q*(r*(1)) + (p*(q*(r*(1))) + (s*(1) + (p*(s*(1)) + (q*(s*(1)) + (p*(q*(s*(1))) + (r*(s*(1)) + (p*(r*(s*(1))) + (q*(r*(s*(1))) + (0))))))))))))))) : Nat) : Int) *
      ((0 + (0 + (q*(1) + (p*(q*(1)) + (0 + (0 + (q*(r*(1)) + (0 + (s*(1) + (p*(s*(1)) + (0 + (0 + (r*(s*(1)) + (0 + (0 + (0))))))))))))))) : Nat) : Int) -
      ((1 + (p*(1) + (q*(1) + (p*(q*(1)) + (r*(1) + (0 + (q*(r*(1)) + (0 + (s*(1) + (p*(s*(1)) + (0 + (0 + (r*(s*(1)) + (0 + (0 + (0))))))))))))))) : Nat) : Int) *
      ((0 + (0 + (0 + (0 + (0 + (0 + (0 + (p*(q*(r*(1))) + (s*(1) + (p*(s*(1)) + (q*(s*(1)) + (p*(q*(s*(1))) + (r*(s*(1)) + (p*(r*(s*(1))) + (q*(r*(s*(1))) + (0))))))))))))))) : Nat) : Int) = _
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_zero, Int.natCast_one]
  grind only

private theorem a23 (p q r s y : Nat) :
    c (cycle p q r s) ⟨0,1,y⟩ 2 3 = base p q r s := by
  change ((1 + (p*(1) + (q*(1) + (p*(q*(1)) + (r*(1) + (p*(r*(1)) + (q*(r*(1)) + (p*(q*(r*(1))) + (s*(1) + (p*(s*(1)) + (q*(s*(1)) + (p*(q*(s*(1))) + (r*(s*(1)) + (p*(r*(s*(1))) + (q*(r*(s*(1))) + (0))))))))))))))) : Nat) : Int) *
      ((0 + (0 + (0 + (p*(q*(1)) + (0 + (0 + (q*(r*(1)) + (0 + (0 + (p*(s*(1)) + (0 + (0 + (r*(s*(1)) + (0 + (0 + (0))))))))))))))) : Nat) : Int) -
      ((1 + (p*(1) + (q*(1) + (p*(q*(1)) + (r*(1) + (0 + (q*(r*(1)) + (0 + (s*(1) + (p*(s*(1)) + (0 + (0 + (r*(s*(1)) + (0 + (0 + (0))))))))))))))) : Nat) : Int) *
      ((0 + (0 + (0 + (p*(q*(1)) + (0 + (0 + (0 + (p*(q*(r*(1))) + (0 + (0 + (0 + (p*(q*(s*(1))) + (r*(s*(1)) + (p*(r*(s*(1))) + (q*(r*(s*(1))) + (0))))))))))))))) : Nat) : Int) = _
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_zero, Int.natCast_one, base]
  grind only

private theorem decompose (b c d e f X Y : Int) :
    det4 (X^2*Y^2) (b*Y^2) (c*X^2) (d*Y^2) (e*X^2) f =
       X^4*Y^4*((b*e+c*d-f)^2-4*b*c*d*e) := by
  unfold det4
  grind only

def mass4 (p q r s : Int) :=
  (1+p)*(1+q)*(1+r)*(1+s) - p*q*r*s

private theorem reduce (p q r s : Int) :
    (r*(r+1)*(q*(q+1))+s*(s+1)*(p*(p+1))-base p q r s)^2 -
      4*(r*(r+1))*(s*(s+1))*(p*(p+1))*(q*(q+1)) =
      -(4*p*q*r*s*mass4 p q r s) := by
  unfold base mass4
  grind only

theorem cycle_identity (p q r s x y : Nat) :
    determinant (cycle p q r s) ⟨2,3,x⟩ ⟨0,1,y⟩ =
    ((p : Int)+r+1)^4*((q : Int)+s+1)^4 * (-(4*(p : Int)*q*r*s*mass4 p q r s)) := by
  unfold determinant
  dsimp only
  rw [a01,a02,a03,a12,a13,a23,decompose,reduce]

theorem cycle_negative (p q r s x y : Nat) :
    Negative ⟨2,3,x⟩ ⟨0,1,y⟩ (cycle p q r s) := by
  apply negative
  · rw [a02]; grind
  · rw [a03]; grind
  · rw [a12]; grind
  · rw [a13]; grind
  · rw [cycle_identity]
    have h : 0 ≤ mass4 p q r s := by
      unfold mass4
      grind
    rw [Int.mul_neg]
    apply Int.neg_nonpos_of_nonneg
    exact Int.mul_nonneg (Int.mul_nonneg (by grind) (by grind))
      (Int.mul_nonneg (by grind) h)

end FourResponse
