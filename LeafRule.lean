import Std

/-!
# Scalar pullback at a leaf

The conditioned quadratic forms are given explicitly. The calculation
also handles disconnected poles, when c=0.
-/
namespace ForestLeaf
open Lean.Grind Std
variable {R : Type} [CommRing R]

def form (C D A U : R) := C-D+2*A*(U-A)

/-- Shift the b coordinate by t. Its pairings in the two laws are B
and U, and its correlations with the first pole are c and one. -/
theorem shift (C D A B U c t : R) :
    form (C+2*t*B+t^2) (D+2*t*U+t^2) (A+t*c) (U+t) =
      form C D A U + 2*t*((1-2*c)*A+B-(1-c)*U)+2*t^2*c*(1-c) := by
  unfold form
  grind only

/-- The use probabilities p and r are for a leaf edge and for the
same edge after identification. No positivity assumption is needed
for this identity with the common denominator retained. -/
theorem pullback (C D A B U c p r t z : R)
    (hr : (1-p*c)*r=p*(1-c)) (ht : (1-c)*t=(1-p)*(A+z)) :
    (1-p*c)*form (C+2*p*z*A+2*p*z^2)
      ((1-r)*C+r*(D+2*z*U+2*z^2)) (p*(A+z)) ((1-r)*B+r*(U+z)) =
    (1-p*c)*r*form (C+2*t*B+t^2) (D+2*t*U+t^2) (A+t*c) (U+t) := by
  rw [shift, hr]
  unfold form
  have := congrArg (fun q => q*(-D+C-2*z*U-2*z^2+2*p*(A+z)*(U+z-B))) hr
  have := congrArg (fun q => 2*p*q*((1-2*c)*A+B-(1-c)*U)) ht
  have := congrArg (fun q => 2*p*c*q^2) ht
  grind only

end ForestLeaf
