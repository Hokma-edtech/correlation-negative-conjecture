import Std

/-!
The obstruction to a cycle-supported positive semidefinite Gram representation.
The six coefficient equations are inputs. The only PSD consequences used
are two-vector bounds and the form on (2,1,1) at cycles 3,4,7 for S=qr.
-/

namespace WagnerGram
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [OrderedRing R] [LawfulOrderLT R]

theorem forced (x y z : R) (hx : 2*x = -2) (hy : 2*y = -2)
    (hpsd : 0 ≤ 6 + 4*x + 4*y + 2*z) : 1 ≤ z := by
  grind

def squarefree (a13 a16 a25 a12a a17a a14b a15b a24p a47qr a57s : R) :=
  28 + 2*(a13 + a16 + 4*a25 + 10*a12a + a17a + a14b + 10*a15b + a24p + a47qr + a57s)

set_option maxHeartbeats 800000 in
theorem bound (a13 a16 a25 a12a a17a a14b a15b a24p a34qr a37qr a47qr a57s : R)
    (h1 : 2*a14b = 4-2) (h2 : 2*a17a = 4-2)
    (h3 : 4 + 2*(a16+a25+2*a12a+2*a15b) = 36-20)
    (h4 : 2*a34qr = 32-34) (h5 : 2*a37qr = 32-34)
    (h16 : a16 ≤ 1) (h25 : a25 ≤ 1)
    (h13 : -1 ≤ a13) (h24 : -1 ≤ a24p) (h57 : -1 ≤ a57s)
    (hpsd : 0 ≤ 6 + 4*a34qr + 4*a37qr + 2*a47qr) :
    78 ≤ squarefree a13 a16 a25 a12a a17a a14b a15b a24p a47qr a57s := by
  have h47 := forced a34qr a37qr a47qr (by grind) (by grind) hpsd
  unfold squarefree
  grind

theorem contradiction (u : R) (lower : 78 ≤ u) (last : u = 372-298) : False := by
  grind

end WagnerGram
