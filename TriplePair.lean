import Std

/-! The cofactor of the three-vertex signed Laplacian. The five variables
a,b,c,p,q have exponents packed in base 16. The total degree is at most
nine, so addition of exponents cannot cause a carry. -/
namespace TriplePair
open Lean.Grind Std
abbrev Poly := List (Nat × Int)

def mergeAux : Nat → Poly → Poly → Poly
  | _, [], q => q
  | _, p, [] => p
  | 0, p, q => p ++ q
  | n+1, (i,x)::p, (j,y)::q =>
    if i < j then (i,x) :: mergeAux n p ((j,y)::q)
    else if j < i then (j,y) :: mergeAux n ((i,x)::p) q
    else if x+y == 0 then mergeAux n p q
    else (i,x+y) :: mergeAux n p q

def merge (p q : Poly) := mergeAux (p.length + q.length) p q
def product : Poly → Poly → Poly
  | [], _ => []
  | (i,x)::p, q => merge (q.map (fun z => (i+z.1,x*z.2))) (product p q)
def diff (p q : Poly) := merge p (q.map (fun z => (z.1,-z.2)))
local infixl:65 " +ₚ " => merge
local infixl:65 " -ₚ " => diff
local infixl:70 " *ₚ " => product
def one : Poly := [(0,1)]
def a : Poly := [(1,1)]
def b : Poly := [(16,1)]
def c : Poly := [(256,1)]
def p : Poly := [(4096,1)]
def q : Poly := [(65536,1)]

def U := (one +ₚ a) *ₚ (one +ₚ b) *ₚ (one +ₚ c)
    +ₚ p *ₚ (one +ₚ a +ₚ c) *ₚ (one +ₚ b)
    +ₚ q *ₚ (one +ₚ b +ₚ c) *ₚ (one +ₚ a)
    +ₚ p *ₚ q *ₚ (one +ₚ a +ₚ b +ₚ c)
def V := (one +ₚ a +ₚ b) *ₚ (one +ₚ c)
    +ₚ (p +ₚ q) *ₚ (one +ₚ a +ₚ b +ₚ c)
def d := one +ₚ c +ₚ p +ₚ q
def L := U *ₚ d -ₚ V *ₚ p *ₚ q
def M := U *ₚ (p +ₚ q) -ₚ V *ₚ p *ₚ (one +ₚ b +ₚ q)
def N := U *ₚ (p +ₚ q) -ₚ V *ₚ q *ₚ (one +ₚ a +ₚ p)
def P := a *ₚ b *ₚ d *ₚ d +ₚ (a *ₚ p +ₚ b *ₚ q) *ₚ (one +ₚ p +ₚ q) +ₚ p *ₚ q
def r := a *ₚ q -ₚ b *ₚ p
def residual := a *ₚ L *ₚ M +ₚ b *ₚ L *ₚ N +ₚ c *ₚ M *ₚ N -ₚ r *ₚ r *ₚ P

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
theorem coefficients : residual.length = 286 ∧ residual.all (fun z => z.2 > 0)
    ∧ residual.contains (65537,1) ∧ residual.contains (4112,1) := by decide +kernel

theorem diagonalAB : (b *ₚ L +ₚ c *ₚ M) =
    (one +ₚ a) *ₚ (b *ₚ (one +ₚ b) *ₚ d *ₚ d
       +ₚ [(0,2)] *ₚ b *ₚ c *ₚ q *ₚ d +ₚ c *ₚ (one +ₚ c) *ₚ q *ₚ (one +ₚ q)) := by
  decide +kernel

theorem diagonalC : (a *ₚ M +ₚ b *ₚ N) =
    (one +ₚ c) *ₚ (r *ₚ r +ₚ a *ₚ q *ₚ (one +ₚ a +ₚ q)
       +ₚ b *ₚ p *ₚ (one +ₚ b +ₚ p)) := by
  decide +kernel

theorem cofactor {K : Type} [CommRing K] (x y z l m n : K) :
    (x*y*l+x*z*m)*(x*y*l+y*z*n)-(x*y*l)^2 =
      x*y*z*(x*l*m+y*l*n+z*m*n) := by grind only

end TriplePair
