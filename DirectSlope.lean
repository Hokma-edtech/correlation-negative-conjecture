import ForestReduction

/-!
# A negative derivative of the direct determinant remainder

Edges 01 and 23 are tested. The sole variable direct activity is 02.
The background has no direct edge. The table is checked by enumerating
the weighted forests of a six-vertex graph.
-/
namespace ForestDirectSlope
open ForestReduction

def background : List (Edge Nat) :=
  [⟨0,5,5⟩,⟨2,4,5⟩,⟨1,4,1⟩,⟨3,4,1⟩,⟨1,5,1⟩,⟨3,5,1⟩,⟨4,5,1⟩]

def e : Edge Nat := ⟨0,1,1⟩
def f : Edge Nat := ⟨2,3,1⟩
def probe : Edge Nat := ⟨0,2,1⟩

def single (a b c d : Nat) (s : State Nat) : Bool :=
  s.c a == s.c b && s.c a != s.c c && s.c a != s.c d && s.c c != s.c d

def discrete (s : State Nat) : Bool :=
  apart e s && apart f s && s.c 0 != s.c 2 && s.c 0 != s.c 3 &&
  s.c 1 != s.c 2 && s.c 1 != s.c 3

def table : List Nat :=
  let L := forests background
  [total L, mass L (apart e), mass L (apart f), mass L (joint e f),
   mass L (apart probe), mass L (joint e probe), mass L (joint f probe),
   mass L discrete, mass L (single 0 2 1 3), mass L (single 0 3 1 2),
   mass L (single 1 2 0 3), mass L (single 1 3 0 2)]

set_option maxHeartbeats 4000000 in
theorem counts : table = [864,444,444,224,489,199,199,79,25,50,50,20] := by
  decide +kernel

def numerator (n A B u n' A' B' D x y z w : Int) : Int :=
  D*(A'*B+A*B'-n'*u-n*D)-2*w*(x*w-y*z)

/-- Numerator of the derivative after multiplying by D cubed. -/
theorem negative : numerator 864 444 444 224 489 199 199 79 25 50 50 20 = -5320 := by
  decide

/-- The negative initial slope occurs despite a strictly positive minimum. -/
theorem square (t : Rat) :
    3*(79^2*((444+199*t)^2-(864+489*t)*(224+79*t))
        -((25+79*t)*20-50*50)^2) =
      190*(237*t-14)^2+55365560 := by
  grind only

end ForestDirectSlope
