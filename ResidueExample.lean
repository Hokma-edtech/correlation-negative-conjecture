import ForestReduction
/-!
# The negative residue before the diagonal correction
The apex is 4. Label 0 of the edge list is the tested edge.
Each optional-mark numerator counts pairs in the same tree off the apex.
-/
namespace ResidueExample
open ForestReduction

def graph : List (Edge Nat) :=
  [⟨0,1,1⟩,⟨0,2,1⟩,⟨0,3,1⟩,⟨1,2,1⟩,⟨0,4,1⟩,⟨1,4,1⟩,⟨2,4,1⟩,⟨3,4,1⟩]

def tally (p : State Nat → Bool) : Int × Int :=
  (mass (forests graph) (fun s => !(kept 0 s) && p s),
   mass (forests graph) (fun s => kept 0 s && p s))

def denominator := tally (fun _ => true)
def entry (i j : Nat) :=
  let (n,u) := denominator
  let (a,b) := tally (fun s => s.c i == s.c j && s.c i != s.c 4)
  a*u-b*n

abbrev Six := Int × Int × Int × Int × Int × Int

/-- Upper triangle in row order, multiplied by Z(0)^2. -/
def matrix : Six :=
  (entry 1 1, entry 1 2, entry 1 3, entry 2 2, entry 2 3, entry 3 3)

def probe (M : Six) (x y z : Int) :=
  let (a,b,c,d,e,f) := M
  a*x*x + d*y*y + f*z*z + 2*(b*x*y+c*x*z+e*y*z)

def corrected (M : Six) : Six :=
  let (a,b,c,d,e,f) := M
  (2*a,b,c,2*d,e,2*f)

def pivots (M : Six) : Prop :=
  let (a,b,c,d,e,f) := M
  0 < a ∧ 0 < a*d-b*b ∧
    0 < a*d*f+2*b*c*e-a*e*e-d*c*c-f*b*b

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem counts : denominator = (82,46) ∧
    matrix = (580,-32,-282,68,-26,88) := by decide +kernel

theorem obstruction : probe matrix 1 1 3 = -472 ∧ pivots (corrected matrix) := by
  rw [counts.2]
  unfold pivots
  dsimp [corrected]
  decide +kernel
end ResidueExample
