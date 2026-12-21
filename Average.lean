import Std

/-!
# Averaging three-terminal directions

Coordinates are ordered with the distinguished positive coordinate first.
The last two coordinates may be exchanged on each side before averaging.
The four atoms are the three coordinate vectors and a direction on Q = 0.
-/
namespace Average
open Lean.Grind Std
set_option maxHeartbeats 1800000

inductive Atom where
  | first | second | third | curve
open Atom

structure Mix (R : Type) where
  a : R
  b : R
  c : R
  t : R

structure Vec (R : Type) where
  x : R
  y : R
  z : R

variable {R : Type} [CommRing R]

def Mix.avg (m : Mix R) (f : Atom → R) : R :=
  (1-m.t)*(m.a*f first + m.b*f second + m.c*f third) + m.t*f curve

def Mix.both (m n : Mix R) (f : Atom → Atom → R) : R :=
  m.avg fun i => n.avg (f i)

def Mix.vec (m : Mix R) (i : Atom) : Vec R :=
  match i with
  | first  => ⟨1,0,0⟩
  | second => ⟨0,1,0⟩
  | third  => ⟨0,0,1⟩
  | curve  => ⟨m.a, 1-m.a, -m.a*(1-m.a)⟩

def Mix.mean (m : Mix R) : Vec R :=
  ⟨m.avg (fun i => (m.vec i).x), m.avg (fun i => (m.vec i).y),
   m.avg (fun i => (m.vec i).z)⟩

def rank (x y z : R) : Vec R := ⟨-y*z,-x*z,-x*y⟩
def pair (u v : Vec R) := u.x*(v.y+v.z)+u.y*(v.x+v.z)+u.z*(v.x+v.y)
def gain (p v : Vec R) := 1+pair p v

theorem axis_atoms (m : Mix R) :
    m.vec first = rank 0 1 (-1) ∧ m.vec second = rank 1 0 (-1) ∧
    m.vec third = rank 1 (-1) 0 := by
  simp only [Mix.vec, rank, Vec.mk.injEq]
  grind

theorem curved_atom (m : Mix R) :
    m.vec curve = rank (m.a-1) (-m.a) 1 ∧ m.a-1-m.a+1=0 ∧
    m.a*(1-m.a)+m.a*(-m.a*(1-m.a))+(1-m.a)*(-m.a*(1-m.a))=0 := by
  simp only [Mix.vec, rank, Vec.mk.injEq]
  grind

theorem mean_formula (m : Mix R) :
    m.mean = ⟨m.a,(1-m.t)*m.b+m.t*(1-m.a),(1-m.t)*m.c-m.t*m.a*(1-m.a)⟩ := by
  simp only [Mix.mean, Mix.avg, Mix.vec, Vec.mk.injEq]
  grind

theorem mean_pair (m : Mix R) (v : Vec R) :
    m.avg (fun i => pair (m.vec i) v) = pair m.mean v := by
  unfold Mix.mean pair Mix.avg
  grind only

theorem mean_gain (m : Mix R) (v : Vec R) (h : m.a+m.b+m.c=1) :
    m.avg (fun i => gain v (m.vec i)) = gain v m.mean := by
  unfold gain Mix.mean pair Mix.avg
  grind only

theorem mean_both (m n : Mix R) :
    m.both n (fun i j => pair (m.vec i) (n.vec j)) = pair m.mean n.mean := by
  have eq : ∀ u v : Vec R, pair u v = pair v u := by
    intros u v
    unfold pair
    grind only
  have fn : (fun i => n.avg (fun j => pair (m.vec i) (n.vec j))) =
            (fun i => pair (m.vec i) n.mean) := by
    funext i
    have flip : (fun j => pair (m.vec i) (n.vec j)) =
                (fun j => pair (n.vec j) (m.vec i)) := funext fun _ => eq _ _
    rw [flip, mean_pair, eq]
  unfold Mix.both
  rw [fn, mean_pair]

theorem both_swap (m n : Mix R) (f : Atom → Atom → R) :
    m.both n f = n.both m (fun j i => f i j) := by
  unfold Mix.both Mix.avg
  grind only

theorem both_linear (m n : Mix R) (f g : Atom → R)
    (l : R) (k : Atom → Atom → R) :
    m.both n (fun i j => f i*g j-l*k i j) =
    m.avg f * n.avg g - l * m.both n k := by
  unfold Mix.both Mix.avg
  grind only

variable [LE R] [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R]

def Mix.ok (m : Mix R) : Prop :=
  0 ≤ m.a ∧ 0 ≤ m.b ∧ 0 ≤ m.c ∧ m.a+m.b+m.c=1 ∧ 0 ≤ m.t ∧ m.t ≤ 1

theorem positive_mix (a b c : R) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : a+b+c=1) :
    ∃ m : Mix R, m.ok ∧ m.mean = ⟨a,b,c⟩ ∧ m.t=0 := by
  refine ⟨⟨a,b,c,0⟩, ?_⟩
  rw [mean_formula]
  simp only [Mix.ok, Vec.mk.injEq]
  have : (0:R) ≤ 1 := OrderedRing.zero_le_one
  grind

private theorem cancel {x y : R} (hx : 0 < x) (h : 0 ≤ x*y) : 0 ≤ y := by
  by_cases hy : 0 ≤ y
  · exact hy
  · have := OrderedRing.mul_pos hx (show 0 < -y by grind)
    grind

section Field
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
  [OrderedRing K] [LawfulOrderLT K]

theorem signed_mix (a b s : K) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < s) (h : a+b=1) (hq : 0 ≤ a*b-a*s-b*s) :
    ∃ m : Mix K, m.ok ∧ m.mean = ⟨a,b,-s⟩ ∧ m.a+m.b=1 := by
  have hab := OrderedRing.mul_pos ha hb
  let t := (a*b)⁻¹*s
  have inv := Field.mul_inv_cancel (show a*b ≠ 0 by grind)
  have eq : a*b*t = s := by unfold t; grind only
  have ub : s ≤ a*b := by
    have : a*s+b*s=s := by grind only
    grind
  have tl := cancel hab (show 0 ≤ a*b*t by grind)
  have tu := cancel hab (show 0 ≤ a*b*(1-t) by grind)
  refine ⟨⟨a,b,0,t⟩, ?_⟩
  rw [mean_formula]
  simp only [Mix.ok, Vec.mk.injEq]
  grind
end Field

omit [LT R] [IsLinearOrder R] [OrderedRing R] [LawfulOrderLT R] in
theorem avg_const {m : Mix R} (hm : m.ok) (x : R) :
    m.avg (fun _ => x) = x := by
  have h := hm.2.2.2.1
  unfold Mix.avg
  grind only

theorem avg_mono {m : Mix R} (hm : m.ok) {f g : Atom → R}
    (h : ∀ i, f i ≤ g i) : m.avg f ≤ m.avg g := by
  obtain ⟨ha,hb,hc,_,ht,ht'⟩ := hm
  have h1 := OrderedRing.mul_nonneg ha (show 0 ≤ g first-f first by have := h first; grind)
  have h2 := OrderedRing.mul_nonneg hb (show 0 ≤ g second-f second by have := h second; grind)
  have h3 := OrderedRing.mul_nonneg hc (show 0 ≤ g third-f third by have := h third; grind)
  have h4 := OrderedRing.mul_nonneg ht (show 0 ≤ g curve-f curve by have := h curve; grind)
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-m.t by grind)
    (show 0 ≤ m.a*(g first-f first)+m.b*(g second-f second)+m.c*(g third-f third) by grind)
  unfold Mix.avg
  grind

theorem both_mono {m n : Mix R} (hm : m.ok) (hn : n.ok)
    {f g : Atom → Atom → R} (h : ∀ i j, f i j ≤ g i j) :
    m.both n f ≤ m.both n g := by
  exact avg_mono hm fun i => avg_mono hn (h i)

/-- The distinguished axis gets the full allowance. The curved atom
only needs the allowance multiplied by the pairing and the squared
first coordinate. The condition on the curved atom is vacuous when
the direction is a mixture of the three axes. -/
def allowance (m : Mix R) (r : R) (k f : Atom → R) : Prop :=
  (∀ i, 0 ≤ f i) ∧ r ≤ f first ∧
  (0 < m.t → r*m.a^2*k curve ≤ f curve)

theorem interpolate {m : Mix R} (hm : m.ok) (r : R) (hr : 0 ≤ r)
    (k f : Atom → R) (hk : ∀ i, k i ≤ 1) (hf : allowance m r k f) :
    r*m.a^2*m.avg k ≤ m.avg f := by
  obtain ⟨ha,hb,hc,hs,ht,ht'⟩ := hm
  obtain ⟨hf,hx,hq⟩ := hf
  let u := m.a*k first+m.b*k second+m.c*k third
  have hx1 := OrderedRing.mul_nonneg ha (show 0 ≤ 1-k first by have := hk first; grind)
  have hx2 := OrderedRing.mul_nonneg hb (show 0 ≤ 1-k second by have := hk second; grind)
  have hx3 := OrderedRing.mul_nonneg hc (show 0 ≤ 1-k third by have := hk third; grind)
  have hu : 0 ≤ 1-u := by unfold u; grind
  have h1 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hr ha)
    (show 0 ≤ 1-m.a by grind)
  have h2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hr ha) ha) hu
  have h3 := OrderedRing.mul_nonneg ha (show 0 ≤ f first-r by grind)
  have h4 := OrderedRing.mul_nonneg hb (hf second)
  have h5 := OrderedRing.mul_nonneg hc (hf third)
  have h6 := OrderedRing.mul_nonneg (show 0 ≤ 1-m.t by grind)
    (show 0 ≤ m.a*f first+m.b*f second+m.c*f third-r*m.a^2*u by grind)
  have h7 : 0 ≤ m.t*(f curve-r*m.a^2*k curve) := by
    by_cases hp : 0 < m.t
    · exact OrderedRing.mul_nonneg ht (show 0 ≤ f curve-r*m.a^2*k curve by
        have := hq hp
        grind)
    · have : m.t=0 := by grind
      grind
  unfold Mix.avg
  unfold u at *
  grind

theorem average_left {m n : Mix R} (hm : m.ok) (hn : n.ok)
    (r : R) (hr : 0 ≤ r) (k f : Atom → Atom → R)
    (hk : ∀ i j, k i j ≤ 1)
    (hf : ∀ j, allowance m r (fun i => k i j) (fun i => f i j)) :
    r*m.a^2*m.both n k ≤ m.both n f := by
  have h := avg_mono hn (fun j =>
    interpolate hm r hr (fun i => k i j) (fun i => f i j) (fun i => hk i j) (hf j))
  rw [both_swap m n k, both_swap m n f]
  change n.avg (fun j => r*m.a^2*m.avg (fun i => k i j)) ≤
    n.avg (fun j => m.avg (fun i => f i j)) at h
  unfold Mix.both
  have eq : ∀ (u : Atom → R), n.avg (fun j => r*m.a^2*u j) = r*m.a^2*n.avg u := by
    intro u
    unfold Mix.avg
    grind only
  rw [eq] at h
  exact h

theorem allocation {m n : Mix R} (hm : m.ok) (hn : n.ok)
    (r s l : R) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (f g : Atom → R) (k u v : Atom → Atom → R)
    (hk : ∀ i j, 0 ≤ k i j ∧ k i j ≤ 1)
    (hu : ∀ j, allowance m r (fun i => k i j) (fun i => u i j))
    (hv : ∀ i, allowance n s (k i) (v i))
    (hp : ∀ i j, u i j + v i j ≤ f i*g j - l*k i j) :
    0 ≤ m.both n k ∧ m.both n k ≤ 1 ∧
    (r*m.a^2+s*n.a^2)*m.both n k ≤ m.avg f*n.avg g-l*m.both n k := by
  have hc : ∀ x : R, m.both n (fun _ _ => x) = x := by
    intro x
    unfold Mix.both
    simp only [avg_const hm, avg_const hn]
  have h0 := both_mono hm hn (fun i j => (hk i j).1)
  have h1 := both_mono hm hn (fun i j => (hk i j).2)
  rw [hc] at h0 h1
  refine ⟨h0,h1,?_⟩
  have h2 := average_left hm hn r hr k u (fun i j => (hk i j).2) hu
  have h3 := average_left hn hm s hs (fun j i => k i j) (fun j i => v i j)
    (fun j i => (hk i j).2) hv
  rw [← both_swap m n k, ← both_swap m n v] at h3
  have h4 := both_mono hm hn (f:=fun i j => u i j+v i j)
    (g:=fun i j => f i*g j-l*k i j) hp
  have add : m.both n (fun i j => u i j + v i j) = m.both n u + m.both n v := by
    unfold Mix.both Mix.avg
    grind only
  rw [add,both_linear] at h4
  grind

/-- The last comparison after normalizing the positive masses H and H'. -/
theorem residual (f g l k r s d e u v : R)
    (hf : 1 ≤ f) (hg : 1 ≤ g) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hs : u ≤ d+r) (ht : v ≤ e+s)
    (ha : (r+s)*k ≤ f*g-l*k) :
    0 ≤ (f+d)*(g+e)-(l+u+v)*k := by
  have h1 := OrderedRing.mul_nonneg hd (show 0 ≤ g-k by grind)
  have h2 := OrderedRing.mul_nonneg he (show 0 ≤ f-k by grind)
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ d+r-u by grind) hk
  have h4 := OrderedRing.mul_nonneg (show 0 ≤ e+s-v by grind) hk
  have h5 := OrderedRing.mul_nonneg hd he
  grind

/-- The gain associated with a nonnegative triple of terminal activities. -/
theorem unit_gain (p v : Vec R) (hx : 0 ≤ p.x) (hy : 0 ≤ p.y)
    (hz : 0 ≤ p.z) (ha : 0 ≤ v.y+v.z) (hb : 0 ≤ v.x+v.z)
    (hc : 0 ≤ v.x+v.y) : 1 ≤ gain p v := by
  have h1 := OrderedRing.mul_nonneg hx ha
  have h2 := OrderedRing.mul_nonneg hy hb
  have h3 := OrderedRing.mul_nonneg hz hc
  unfold gain pair
  grind

/-- Combine the atom estimates with the residual bounds on the two sides.
The indices on the two sides need not refer to the same pivot position. -/
theorem comparison {m n : Mix R} (hm : m.ok) (hn : n.ok)
    (r s l : R) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (f g : Atom → R) (k u v : Atom → Atom → R)
    (hk : ∀ i j, 0 ≤ k i j ∧ k i j ≤ 1)
    (hu : ∀ j, allowance m r (fun i => k i j) (fun i => u i j))
    (hv : ∀ i, allowance n s (k i) (v i))
    (hp : ∀ i j, u i j + v i j ≤ f i*g j - l*k i j)
    (hf : 1 ≤ m.avg f) (hg : 1 ≤ n.avg g)
    (d e U V H K : R) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hU : U ≤ d+r*m.a^2) (hV : V ≤ e+s*n.a^2)
    (hH : 0 ≤ H) (hK : 0 ≤ K) :
    0 ≤ (H*m.avg f+H*d)*(K*n.avg g+K*e)-(l+U+V)*(H*K*m.both n k) := by
  obtain ⟨h0,h1,h2⟩ := allocation hm hn r s l hr hs f g k u v hk hu hv hp
  have test := residual (m.avg f) (n.avg g) l (m.both n k) (r*m.a^2) (s*n.a^2)
    d e U V hf hg h0 h1 hd he hU hV h2
  have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hH hK) test
  grind

/-- A single linear coefficient at least one suffices in the shared
maximum case, and gives the full allowance for a coordinate vector. -/
theorem shared_charge (k r a value : R)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hk : k ≤ 1) (h : r ≤ value) :
    r*a^2*k ≤ value := by
  have hra := OrderedRing.mul_nonneg hr ha
  have h0 := OrderedRing.mul_nonneg hr (show 0 ≤ 1-a by grind)
  have h1 := OrderedRing.mul_nonneg hra (show 0 ≤ 1-a by grind)
  have h2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hra ha)
    (show 0 ≤ 1-k by grind)
  grind

/-- In the two different maximum positions, bound the appropriate
two linear coefficients and apply the harmonic mean estimate. -/
theorem split_charge (r k a x y q b c : R)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : k*a^2*(1-q)^2 ≤ b) (hc : k*a^2*q^2 ≤ c)
    (h : r ≤ x*(1-q)^2+y*q^2) :
    r*a^2*k ≤ b*x+c*y := by
  have h1 := OrderedRing.mul_nonneg hx (show 0 ≤ b-k*a^2*(1-q)^2 by grind)
  have h2 := OrderedRing.mul_nonneg hy (show 0 ≤ c-k*a^2*q^2 by grind)
  have h3 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hk
    (OrderedRing.mul_nonneg ha ha)) (show 0 ≤ x*(1-q)^2+y*q^2-r by grind)
  grind

/-- Combine the disjoint linear charges assigned to both sides. -/
theorem disjoint_charge (x y z p q r h i j a b c t u : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hh : 0 ≤ h) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (ht : t ≤ a*x+b*y+c*z) (hu : u ≤ a*p+b*q+c*r) :
    t+u ≤ a*(x+p+h)+b*(y+q+i)+c*(z+r+j) := by
  have h1 := OrderedRing.mul_nonneg ha hh
  have h2 := OrderedRing.mul_nonneg hb hi
  have h3 := OrderedRing.mul_nonneg hc hj
  grind

end Average
