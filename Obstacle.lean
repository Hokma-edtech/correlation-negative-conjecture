import ForestReduction

/-!
# The five-edge test of the proposed local inequality

The poles are 0,1 and the auxiliary vertex is 5. The variable activity
is assigned to edge 45. At unit activities, its coefficient in each
mass counts precisely the forests using edge 45. All computations use
kernel reduction, including the rational remainder.
-/

namespace PathObstacle
open ForestReduction

def piece : List (Edge Nat) :=
  [⟨0,2,1⟩,⟨2,3,1⟩,⟨3,4,1⟩,⟨4,1,1⟩,⟨2,1,1⟩]

def states := forests ([⟨4,5,1⟩,⟨2,5,1⟩,⟨3,5,1⟩] ++ piece)

def discrete (s : State Nat) : Bool :=
  s.c 0 != s.c 1 && s.c 0 != s.c 5 && s.c 1 != s.c 5

/-- A mass at unit activity and the coefficient of the variable edge. -/
def tally (p : State Nat → Bool) :=
  (mass states p, mass states (fun s => p s && kept 0 s))

def entries :=
  (tally discrete,
   tally (fun s => s.c 0 == s.c 5 && s.c 1 != s.c 5),
   tally (fun s => s.c 1 == s.c 5 && s.c 0 != s.c 5),
   tally (fun s => s.c 0 == s.c 1 && s.c 0 != s.c 5),
   tally (fun _ => true))

def transfers :=
  (mass states (fun s => discrete s && s.c 0 == s.c 4),
   mass states (fun s => discrete s && s.c 1 == s.c 4),
   mass states (fun s => s.c 0 == s.c 4 && s.c 0 != s.c 5),
   mass states (fun s => s.c 1 == s.c 4 && s.c 1 != s.c 5))

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem counts : (forests piece).length = 30 ∧
    entries = ((62,18),(19,6),(43,24),(15,4),(172,68)) ∧
    transfers = (1,19,7,30) := by decide +kernel

abbrev Pair := Nat × Nat

/-- Value and twice the first derivative of a normalized mass at 1. -/
def norm (D E : Pair) : Rat × Rat :=
  let z := (E.1 : Rat) / D.1
  (z, 2 * ((E.2 : Rat) - z * D.2) / D.1)

def remainder (data : Pair × Pair × Pair × Pair × Pair)
    (tr : Nat × Nat × Nat × Nat) : Rat :=
  let (D,X,Y,H,F) := data
  let (u,v,m,n) := tr
  let (x,dx) := norm D X
  let (y,dy) := norm D Y
  let (h,dh) := norm D H
  let (f,df) := norm D F
  let P := 1+x+h
  let Q := 1+y+h
  let d := f-P*Q+h^2+h
  let dd := df-(dx+dh)*Q-P*(dy+dh)+(2*h+1)*dh
  let U := (u : Rat)/D.1
  let V := (v : Rat)/D.1
  let a := (n : Rat)/D.1-P*V-h*U
  let b := (m : Rat)/D.1-Q*U-h*V
  let CC := -2*(dh+U*V)
  let DD := dd-dh-2*(a*V+b*U)
  DD-2*a*b/h-(1-d/h)*CC

theorem failure : remainder entries transfers = -16/14415 ∧
    remainder entries transfers < 0 := by
  rw [counts.2.1, counts.2.2]
  decide +kernel

end PathObstacle
