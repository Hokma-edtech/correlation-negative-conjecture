import Std

/-! Compatibility of terminal pairs in three-terminal gluing.
States 0, 1/2/3, 4 mean discrete, one pair, and connected.
The three possible direct edges have states 1/2/3. -/
namespace ContactCone
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

abbrev Pair := Nat × Nat
def pairs : List Pair :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def accept (i j : Nat) : Int :=
  if i == 0 || j == 0 || (i != 4 && j != 4 && i != j) then 1 else 0

def gluing (h i j : Nat) : Int :=
  if h == 0 then accept i j
  else if i == 0 then accept h j
  else if j == 0 then accept h i
  else 0

def entry (h k : Nat) (x y : Pair) : Int :=
  gluing h x.1 y.2 * gluing k x.2 y.1 -
  gluing h x.1 y.1 * gluing k x.2 y.2

/-- The two distinct direct edges together have state 4. -/
def coefficient (d x y : Pair) : Int :=
  let h := d.1
  let k := d.2
  if h == k then entry h k x y
  else if h == 0 then entry h k x y + entry k h x y
  else entry h k x y + entry k h x y + entry 0 4 x y + entry 4 0 x y

def powers : List Pair :=
  [(0,0),(0,1),(0,2),(0,3),(1,1),(2,2),(3,3),(1,2),(1,3),(2,3)]

structure Atom where
  p : Pair
  q : Pair
  sign : Int

def single (p : Pair) : Atom := ⟨p,(0,4),0⟩
def edge (p : Pair) (s : Int) : Atom := ⟨(0,4),p,s⟩

def rays : List Atom :=
  [single (0,1),single (0,2),single (0,3),single (0,4),
   single (1,4),single (2,4),single (3,4),
   edge (1,2) (-1),edge (1,2) 1,edge (1,3) (-1),edge (1,3) 1,
   edge (2,3) (-1),edge (2,3) 1]

def pairing (d : Pair) (x y : Atom) : Int :=
  coefficient d x.p y.p + x.sign * coefficient d x.q y.p +
  y.sign * coefficient d x.p y.q + x.sign*y.sign * coefficient d x.q y.q

def good (d : Pair) : Bool :=
  rays.all fun x => rays.all fun y => decide (0 ≤ pairing d x y)

theorem count : powers.length * rays.length * rays.length = 1690 := by decide +kernel
theorem checked : powers.all good = true := by decide +kernel

theorem nonnegative {d : Pair} {x y : Atom} (hd : d ∈ powers)
    (hx : x ∈ rays) (hy : y ∈ rays) : 0 ≤ pairing d x y := by
  have h := List.all_eq_true.mp checked d hd
  unfold good at h
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy)

def mix (f : Atom → Int) : List (Atom × Nat) → Int
  | [] => 0
  | (x,a)::l => a*f x + mix f l

theorem mix_nonneg (f : Atom → Int) (l : List (Atom × Nat))
    (hl : ∀ p ∈ l, p.1 ∈ rays) (hf : ∀ x ∈ rays, 0 ≤ f x) : 0 ≤ mix f l := by
  induction l with
  | nil => simp [mix]
  | cons p l ih =>
    obtain ⟨x,a⟩ := p
    rw [mix]
    exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg a)
      (hf x (hl (x,a) (by simp)))) (ih (fun p hp => hl p (by simp [hp])))

theorem mixture {d : Pair} (hd : d ∈ powers) (l r : List (Atom × Nat))
    (hl : ∀ p ∈ l, p.1 ∈ rays) (hr : ∀ p ∈ r, p.1 ∈ rays) :
    0 ≤ mix (fun x => mix (pairing d x) r) l :=
  mix_nonneg _ l hl (fun _ hx => mix_nonneg _ r hr (fun _ hy => nonnegative hd hx hy))

end ContactCone
