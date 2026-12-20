import Stars

/-!
# Local enumeration of single and double stars

Every subset of a double star is acyclic. A subset is specified by five
Booleans in order of the four arms and the middle edge. With t the
reciprocal middle activity, multiplying all subset weights by t gives
factors 1 for a retained middle edge and t for a deleted middle edge. The
case t=0 gives the single star directly after contraction.
-/

namespace ForestStars.Enumeration

/-- The six coordinates record 01,23,02,03,12,13 connectivity, in order.
A path between different sides uses the middle edge. -/
abbrev Key := Bool × Bool × Bool × Bool × Bool × Bool

def connections (i j k l e : Bool) : Key :=
  (i && j, k && l, i && e && k, i && e && l, j && e && k, j && e && l)

def sumBit (f : Bool → Rat) := f false + f true
def arm (a : Rat) (i : Bool) := if i then a else 1

def mass (a b c d t : Rat) (p : Key) : Rat :=
  sumBit fun i => sumBit fun j => sumBit fun k => sumBit fun l => sumBit fun e =>
    if connections i j k l e = p then
      arm a i * arm b j * arm c k * arm d l * (if e then 1 else t)
    else 0

def separated (a b c d t : Rat) := mass a b c d t (false,false,false,false,false,false)

set_option maxHeartbeats 1000000 in
theorem separated_mass (a b c d t : Rat) :
    separated a b c d t = normalizer (a+b) (c+d) t := by
  simp [separated, mass, sumBit, connections, arm, normalizer]
  grind only

/-- Divide each nondiscrete state by the weight of the discrete state. -/
def table (a b c d t : Rat) : ForestGluing.Table :=
  let f := fun p => mass a b c d t p * (separated a b c d t)⁻¹
  ⟨f (true,false,false,false,false,false),
   f (false,true,false,false,false,false),
   f (false,false,true,false,false,false),
   f (false,false,false,true,false,false),
   f (false,false,false,false,true,false),
   f (false,false,false,false,false,true),
   f (false,true,true,true,false,false),
   f (false,true,false,false,true,true),
   f (true,false,true,false,true,false),
   f (true,false,false,true,false,true),
   f (true,true,false,false,false,false),
   f (false,false,true,false,false,true),
   f (false,false,false,true,true,false),
   f (true,true,true,true,true,true)⟩

set_option maxHeartbeats 3000000 in
theorem table_eq (a b c d t : Rat) : table a b c d t = Piece.armTable a b c d t := by
  unfold table Piece.armTable
  rw [separated_mass]
  simp only [ForestGluing.Table.mk.injEq]
  repeat' apply And.intro
  all_goals simp [mass, sumBit, connections, arm]
  all_goals grind only

/-- Use enumerated masses for every star and the supplied three-contact
data for the other components. -/
def localTable : Piece → ForestGluing.Table
  | .arm a b c d t .. => table a b c d t
  | v => v.actual

def product : List Piece → ForestGluing.Table
  | [] => ForestGluing.Table.empty
  | p :: ps => (localTable p).join (product ps)

theorem product_eq (ps : List Piece) : product ps = Piece.table ps := by
  induction ps with
  | nil => rfl
  | cons v ps ih =>
    rw [product, Piece.table, ih]
    cases v with
    | arm =>
      rw [localTable, table_eq, Piece.actual]
    | horizontal => rfl
    | vertical => rfl

/-- The Rayleigh inequality with the two marked activities restored. -/
theorem negative (ps : List Piece) (e f : Rat) (he : 0 ≤ e) (hf : 0 ≤ f) :
    let t := product ps
    let joint := e*f*t.both
    let first := e*t.first + joint
    let second := f*t.second + joint
    let total := t.all + e*t.first + f*t.second + joint
    joint*total ≤ first*second := by
  rw [product_eq]
  exact Piece.table_negative ps e f he hf

end ForestStars.Enumeration
