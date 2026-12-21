import Std

/-!
# Removing an unmarked triangle at a stationary ratio

The graph supplies the common double contraction, stationarity and
the nonnegative second-order coefficient.  The star construction is
homogeneous so that only polynomial equalities and order are needed.
-/
namespace TriangleMove
open Lean.Grind Std
variable {K : Type} [CommRing K]

def H (x y z : K) : K := x*y+x*z+y*z

/-- Increment of the triple mass for a piece of defect d. -/
theorem increment (x y z a b c d : K) :
    H (x+a) (y+b) (z+c)+d =
      H x y z+(y+z)*a+(x+z)*b+(x+y)*c+(H a b c+d) := by
  unfold H
  grind only

def P (n a b u N A B U h : K) : K :=
  (1+a+A*h)*(1+b+B*h)-(1+n+N*h)*(1+u+U*h)

/-- The lower-case inputs are the first variations, and the upper-case
inputs are the normalized double contractions. -/
theorem split (n a b u N A B U h : K) (hs : a+b=n+u) :
    P n a b u N A B U h =
      (1+n+N*h)*(A+B-N-U)*h+((n-a)+(N-A)*h)*((n-b)+(N-B)*h) := by
  unfold P
  grind

theorem direction (p q r : K) :
    (q-r)+(r-p)+(p-q)=0 ∧ p*(q-r)+q*(r-p)+r*(p-q)=0 := by
  constructor <;> grind only

/-- After factoring out the square of the step, the constant coefficient
of the remaining polynomial is D times H. -/
theorem second (D H₀ n N q r t e : K) :
    (1+e*n+N*(e^2*H₀))*D*(e^2*H₀)+
      r*(e^2*H₀)*(e*q+t*(e^2*H₀)) =
    e^2*(D*H₀+e*H₀*(D*n+r*q)+e^2*H₀^2*(N*D+r*t)) := by
  grind only

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem curvature (D x y z : K) (hs : x+y+z=0) (hz : 0 < x^2+y^2+z^2)
    (h : 0 ≤ D*H x y z) : D ≤ 0 := by
  have he : 2*H x y z+x^2+y^2+z^2=(x+y+z)^2 := by
    unfold H
    grind only
  have hn : 0 < -H x y z := by grind
  by_cases hD : D ≤ 0
  · exact hD
  · have := OrderedRing.mul_pos (show 0 < D by grind) hn
    grind

theorem nonzero (x p q : K) (h : 0 < x^2*p*q) : p ≠ 0 := by
  grind

/-- Here a is the first weight, m and h are the sum and product of
the other two. Given p*T=r*h and the positive square root s, the
new first pair mass is X/g and the star defect is d/g. -/
theorem star (a m h p r T s : K)
    (ha : 0 < a) (hm : 0 < m) (hh : 0 < h) (ht : p*T=r*h)
    (hs : 0 ≤ s) (he : s^2=(a*m-h-T)^2+4*a*h*(m+1)) :
    let g := a*m+h+T+s
    let X := a*(g-2*T)
    let d := 2*a*h
    0 < g ∧ 0 < X ∧ 0 < d ∧ p*(X-a*g)+r*d=0 ∧
      d^2+(m*X+h*g)*d=h*X*g := by
  have ham := OrderedRing.mul_pos ha hm
  have hah := OrderedRing.mul_pos ha hh
  have hs2 : 0 < (s-(a*m-h-T))*(s+(a*m-h-T)) := by
    have := OrderedRing.mul_pos hah (show 0 < m+1 by grind)
    grind
  have hl : 0 < s-(a*m-h-T) := by
    by_cases Ly : 0 < s-(a*m-h-T)
    · exact Ly
    · have := OrderedRing.mul_nonneg (show 0 ≤ -(s-(a*m-h-T)) by grind)
        (show 0 ≤ s+(a*m-h-T) by grind)
      grind
  have hr : 0 < s+(a*m-h-T) := by
    by_cases H : 0 < s+(a*m-h-T)
    · exact H
    · have := OrderedRing.mul_nonneg (show 0 ≤ s-(a*m-h-T) by grind)
        (show 0 ≤ -(s+(a*m-h-T)) by grind)
      grind
  dsimp only
  refine ⟨by grind, OrderedRing.mul_pos ha (by grind), by grind, ?_, ?_⟩
  · have hmul := congrArg (fun x => 2*a*x) ht
    grind
  · have hmul := congrArg (fun x => a*h*x) he
    grind

theorem improve (n a b u N A B U h : K) (hs : a+b=n+u)
    (hd : A+B-N-U ≤ 0) (hn : 0 ≤ 1+n+N*h) (hh : 0 ≤ h)
    (hc : (n-a)+(N-A)*h=0) : P n a b u N A B U h ≤ 0 := by
  rw [split n a b u N A B U h hs, hc]
  have := OrderedRing.mul_nonneg hn
    (OrderedRing.mul_nonneg (show 0 ≤ -(A+B-N-U) by grind) hh)
  grind

end TriangleMove
