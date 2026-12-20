import Assembly

/-!
# Four-terminal partition algebra

Normalize the mass of the discrete partition to one. The six single pairs
are 01,23,02,03,12,13. The four triples are 023,123,012,013. The three double
pairs are 01|23,02|13,03|12. The last entry represents one block. Multiplying
two tables joins the partitions and retains exactly the rank-additive pairs.
-/

namespace ForestGluing
open ForestAssembly

structure Table where
  m : Rat
  n : Rat
  x : Rat
  y : Rat
  z : Rat
  w : Rat
  f : Rat
  g : Rat
  j : Rat
  k : Rat
  d : Rat
  e : Rat
  l : Rat
  c : Rat

namespace Table

/-- Rank-two states in the second table that can be joined to one edge
from the first, with a connected result. -/
def cross (p q : Table) :=
  p.m*(q.f+q.g+q.e+q.l) + p.n*(q.j+q.k+q.e+q.l) +
  p.x*(q.g+q.k+q.d+q.l) + p.y*(q.g+q.j+q.d+q.e) +
  p.z*(q.f+q.k+q.d+q.e) + p.w*(q.f+q.j+q.d+q.l)

/-- Each triple has contributions from three possible spanning paths,
with the choice of which of its two edges belongs to each piece. -/
def join (p q : Table) : Table :=
  ⟨p.m+q.m, p.n+q.n, p.x+q.x, p.y+q.y, p.z+q.z, p.w+q.w,
   p.f+q.f+p.x*q.y+p.y*q.x+p.n*(q.x+q.y)+q.n*(p.x+p.y),
   p.g+q.g+p.z*q.w+p.w*q.z+p.n*(q.z+q.w)+q.n*(p.z+p.w),
   p.j+q.j+p.x*q.z+p.z*q.x+p.m*(q.x+q.z)+q.m*(p.x+p.z),
   p.k+q.k+p.y*q.w+p.w*q.y+p.m*(q.y+q.w)+q.m*(p.y+p.w),
   p.d+q.d+p.m*q.n+p.n*q.m, p.e+q.e+p.x*q.w+p.w*q.x,
   p.l+q.l+p.y*q.z+p.z*q.y, p.c+q.c+p.cross q+q.cross p⟩

def empty : Table := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

def all (p : Table) : Rat :=
  1 + p.m+p.n+p.x+p.y+p.z+p.w+p.f+p.g+p.j+p.k+p.d+p.e+p.l+p.c

def both (p : Table) : Rat := 1 + p.x+p.y+p.z+p.w

def first (p : Table) : Rat := p.both + p.n+p.f+p.g+p.e+p.l

def second (p : Table) : Rat := p.both + p.m+p.j+p.k+p.e+p.l

end Table

/-- Additive coordinates. The two parallel masses and common double-pair
defect have no direct effect on the sign of the Rayleigh difference. -/
structure Coordinates where
  m : Rat
  n : Rat
  P : Rat
  p : Profile

namespace Coordinates

def join (v w : Coordinates) : Coordinates :=
  ⟨v.m+w.m, v.n+w.n, v.P+w.P, v.p.join w.p⟩

def empty : Coordinates := ⟨0,0,0,Profile.empty⟩

def tree (a b x y z w : Rat) : Rat :=
  a*b*(x+y+z+w) + a*(x+z)*(y+w) + b*(x+y)*(z+w)
  + x*y*z+x*y*w+x*z*w+y*z*w

def eval (v : Coordinates) : Table :=
  let p := v.p
  ⟨v.m,v.n,p.x,p.y,p.z,p.w,
   p.x*p.y+v.n*(p.x+p.y)+p.f+v.P,
   p.z*p.w+v.n*(p.z+p.w)+p.g+v.P,
   p.x*p.z+v.m*(p.x+p.z)+p.j+v.P,
   p.y*p.w+v.m*(p.y+p.w)+p.k+v.P,
   v.m*v.n-v.P-p.L, p.x*p.w-v.P, p.y*p.z-v.P,
   tree v.m v.n p.x p.y p.z p.w +
     p.f*(v.m+p.z+p.w)+p.g*(v.m+p.x+p.y)+p.j*(v.n+p.y+p.w)+p.k*(v.n+p.x+p.z)
      + p.K₂-v.P-p.L*p.S⟩

theorem eval_empty : empty.eval = Table.empty := by
  simp [eval, empty, Profile.empty, Profile.S, Table.empty, tree]
  grind

set_option maxHeartbeats 3000000 in
theorem eval_join (v w : Coordinates) :
    (v.join w).eval = v.eval.join w.eval := by
  simp only [join, eval, Profile.S, Profile.join, Table.join, Table.cross, tree,
    Table.mk.injEq]
  repeat' apply And.intro
  all_goals grind only

theorem eval_both (v : Coordinates) : v.eval.both = v.p.u := by
  simp only [Table.both, eval, Profile.u, Profile.S]
  grind only

theorem eval_first (v : Coordinates) : v.eval.first = v.p.A + v.n*v.p.u := by
  unfold Table.first
  rw [eval_both]
  simp only [eval, Profile.A, Profile.u, Profile.S]
  grind only

theorem eval_second (v : Coordinates) : v.eval.second = v.p.B + v.m*v.p.u := by
  unfold Table.second
  rw [eval_both]
  simp only [eval, Profile.B, Profile.u, Profile.S]
  grind only

theorem eval_all (v : Coordinates) :
    v.eval.all = v.p.n + v.m*v.p.A + v.n*v.p.B + v.m*v.n*v.p.u := by
  simp only [Table.all, eval, Profile.S, Profile.u, Profile.A, Profile.B, Profile.n, tree]
  grind only

end Coordinates

structure Piece where
  m : Rat
  n : Rat
  P : Rat
  atom : Atom

def Piece.coordinates (v : Piece) : Coordinates := ⟨v.m,v.n,v.P,v.atom.toProfile⟩

def glue : List Piece → Table
 | [] => Table.empty
 | v :: vs => v.coordinates.eval.join (glue vs)

def combine : List Piece → Coordinates
 | [] => Coordinates.empty
 | v :: vs => v.coordinates.join (combine vs)

theorem glue_eq (vs : List Piece) : glue vs = (combine vs).eval := by
  induction vs with
  | nil => exact Coordinates.eval_empty.symm
  | cons v vs ih => rw [glue, combine, ih, Coordinates.eval_join]

theorem combine_eq (vs : List Piece) : (combine vs).p = assemble (vs.map Piece.atom) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change v.atom.toProfile.join (combine vs).p =
           v.atom.toProfile.join (assemble (vs.map Piece.atom))
    rw [ih]

theorem glued_rayleigh (vs : List Piece) (h : ∀ v ∈ vs, v.atom.Admissible) :
    (glue vs).all * (glue vs).both ≤ (glue vs).first * (glue vs).second := by
  have hv : ∀ a ∈ vs.map Piece.atom, a.Admissible := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact h v hv
  rw [glue_eq, Coordinates.eval_all, Coordinates.eval_both, Coordinates.eval_first,
      Coordinates.eval_second, combine_eq]
  exact rayleigh_translated _ hv (combine vs).m (combine vs).n

end ForestGluing
