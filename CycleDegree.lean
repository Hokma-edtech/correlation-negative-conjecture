import Std

/-!
# Endpoint counting for the cycle remainder

An edge list represents a monomial, repeating an edge once for
each unit of its exponent. Either orientation is allowed. The list U
contains the distinct unmarked vertices. The induction at the end
takes the degree bound and the deletion and contraction implications
as hypotheses.
-/
namespace CycleDegree
abbrev Edge := Nat × Nat

def internal (U : List Nat) (e : Edge) : Prop := e.1 ∈ U ∧ e.2 ∈ U
def touches (x : Nat) (e : Edge) : Prop := e.1=x ∨ e.2=x
def meets (e f : Edge) : Prop := touches e.1 f ∨ touches e.2 f
def joins (a b : Nat) (e : Edge) : Prop :=
  (e.1=a ∧ e.2=b) ∨ (e.1=b ∧ e.2=a)

def intersecting (U : List Nat) (E : List Edge) : Prop :=
  ∀ e ∈ E, internal U e → ∀ f ∈ E, internal U f → meets e f

def star (U : List Nat) (E : List Edge) (x : Nat) : Prop :=
  ∀ e ∈ E, internal U e → touches x e

def triangle (U : List Nat) (E : List Edge) (a b c : Nat) : Prop :=
  ∀ e ∈ E, internal U e → joins a b e ∨ joins b c e ∨ joins a c e

def exponent (E : List Edge) (a b : Nat) := E.count (a,b) + E.count (b,a)

def degree (x : Nat) : List Edge → Nat
  | [] => 0
  | e :: E => degree x E + (if e.1=x then 1 else 0) + (if e.2=x then 1 else 0)

def degreeSum (E : List Edge) : List Nat → Nat
  | [] => 0
  | x :: U => degree x E + degreeSum E U

def internalCount (U : List Nat) : List Edge → Nat
  | [] => 0
  | e :: E => internalCount U E + (if e.1 ∈ U ∧ e.2 ∈ U then 1 else 0)

theorem add_edge (U : List Nat) (E : List Edge) (e : Edge) (hu : U.Nodup) :
    degreeSum (e::E) U = degreeSum E U +
       (if e.1 ∈ U then 1 else 0) + (if e.2 ∈ U then 1 else 0) := by
  induction U with
  | nil => simp [degreeSum]
  | cons x U ih =>
    obtain ⟨hx,hu⟩ := List.nodup_cons.mp hu
    simp only [degreeSum, degree, ih hu, List.mem_cons]
    grind

theorem count_bound (U : List Nat) (E : List Edge) (hu : U.Nodup) :
    degreeSum E U ≤ E.length + internalCount U E := by
  induction E with
  | nil =>
    have h : degreeSum [] U = 0 := by
      clear hu
      induction U <;> simp_all [degreeSum,degree]
    simp [h]
  | cons e E ih =>
    rw [add_edge U E e hu, List.length_cons, internalCount]
    grind

theorem minimum_degree (U : List Nat) (E : List Edge)
    (h : ∀ x ∈ U, 3 ≤ degree x E) : 3*U.length ≤ degreeSum E U := by
  induction U with
  | nil => simp [degreeSum]
  | cons x U ih =>
    have hx := h x (by simp)
    have hU := ih fun y hy => h y (by simp [hy])
    rw [degreeSum, List.length_cons]
    omega

theorem no_internal (U : List Nat) (E : List Edge)
    (h : ∀ e ∈ E, ¬internal U e) : internalCount U E=0 := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    have hx := h e (by simp)
    have hE := ih fun f hf => h f (by simp [hf])
    unfold internal at hx
    simp [internalCount,hE,hx]

theorem triangle_count (U : List Nat) (E : List Edge) (a b c : Nat)
    (h : triangle U E a b c) :
    internalCount U E ≤ exponent E a b + exponent E b c + exponent E a c := by
  induction E with
  | nil => simp [internalCount]
  | cons e E ih =>
    have hr := ih fun f hf => h f (by simp [hf])
    have hf := h e (by simp)
    unfold exponent at *
    simp only [internalCount, List.count_cons, beq_iff_eq]
    by_cases he : internal U e
    · specialize hf he
      unfold joins at hf
      unfold internal at he
      rcases e with ⟨p,q⟩
      simp only [Prod.mk.injEq] at *
      grind
    · unfold internal at he
      rw [ite_eq_right he]
      omega

private theorem miss (U : List Nat) (E : List Edge) (x : Nat)
    (h : ¬star U E x) :
    ∃ e ∈ E, internal U e ∧ ¬touches x e := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro e he hi
  exact Classical.byContradiction fun ht => hn ⟨e,he,hi,ht⟩

private theorem other (U : List Nat) (a b : Nat) (e : Edge)
    (hi : internal U e) (hb : touches b e) (ha : ¬touches a e)
    (hne : e.1 ≠ e.2) :
    ∃ c ∈ U, a ≠ c ∧ b ≠ c ∧ joins b c e := by
  unfold internal at hi
  unfold touches at hb ha
  rcases hb with h | h
  · exact ⟨e.2,hi.2,by grind,by grind,Or.inl ⟨h,rfl⟩⟩
  · exact ⟨e.1,hi.1,by grind,by grind,Or.inr ⟨rfl,h⟩⟩

private theorem forced (a b c : Nat) (e f g : Edge)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hf : joins b c f) (hg : touches a g) (hgb : ¬touches b g)
    (hgf : meets f g) (h₁ : touches a e ∨ touches b e)
    (h₂ : meets f e) (h₃ : meets g e) :
    joins a b e ∨ joins b c e ∨ joins a c e := by
  unfold meets at hgf h₂ h₃
  unfold joins at hf ⊢
  unfold touches at *
  grind

/-- A pairwise intersecting family of loopless internal edges is
covered by a star or by the three pairs of a triangle. -/
theorem classification (U : List Nat) (E : List Edge)
    (h : intersecting U E) (hne : ∀ e ∈ E, internal U e → e.1 ≠ e.2) :
    (∃ x, star U E x) ∨
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ triangle U E a b c := by
  by_cases hs : ∃ x, star U E x
  · exact Or.inl hs
  right
  have ns : ∀ x, ¬star U E x := fun x h => hs ⟨x,h⟩
  obtain ⟨⟨a,b⟩,he,hi,_⟩ := miss U E 0 (ns 0)
  have hab : a ≠ b := hne _ he hi
  have h₁ : ∀ p ∈ E, internal U p → touches a p ∨ touches b p := h _ he hi
  obtain ⟨f,hf,hfi,hfa⟩ := miss U E a (ns a)
  obtain ⟨g,hg,hgi,hgb⟩ := miss U E b (ns b)
  have hfb := (h₁ f hf hfi).resolve_left hfa
  have hga := (h₁ g hg hgi).resolve_right hgb
  obtain ⟨c,hc,hac,hbc,hfc⟩ := other U a b f hfi hfb hfa (hne f hf hfi)
  refine ⟨a,hi.1,b,hi.2,c,hc,hab,hac,hbc,?_⟩
  intro p hp hpi
  exact forced a b c p f g hab hac hbc hfc hga hgb (h f hf hfi g hg hgi)
    (h₁ p hp hpi) (h f hf hfi p hp hpi) (h g hg hgi p hp hpi)

theorem independent_bound (n : Nat) (U : List Nat) (E : List Edge)
    (hn : 10 ≤ n) (hu : U.Nodup) (hsize : n-5 ≤ U.length)
    (ht : E.length ≤ 2*n-6) (hi : ∀ e ∈ E, ¬internal U e)
    (hmin : ∀ x ∈ U, 3 ≤ degree x E) : False := by
  have h1 := count_bound U E hu
  have h2 := minimum_degree U E hmin
  rw [no_internal U E hi] at h1
  omega

theorem star_bound (n : Nat) (U : List Nat) (E : List Edge) (x : Nat)
    (hn : 10 ≤ n) (hu : U.Nodup) (hsize : U.length=n-4)
    (ht : E.length ≤ 2*n-6) (hs : star U E x)
    (hmin : ∀ i ∈ U, 3 ≤ degree i E) : False := by
  have he : n-5 ≤ (U.erase x).length := by
    rw [List.length_erase]
    split <;> omega
  apply independent_bound n (U.erase x) E hn (List.Nodup.erase x hu) he ht
  · intro e h hi
    have ht' := hs e h ⟨List.mem_of_mem_erase hi.1, List.mem_of_mem_erase hi.2⟩
    have hm : x ∉ U.erase x := hu.not_mem_erase
    unfold touches at ht'
    unfold internal at hi
    grind
  · exact fun i h => hmin i (List.mem_of_mem_erase h)

theorem triangle_bound (n : Nat) (U : List Nat) (E : List Edge) (a b c : Nat)
    (hn : 10 ≤ n) (hu : U.Nodup) (hsize : U.length=n-4)
    (ht : E.length ≤ 2*n-6) (htri : triangle U E a b c)
    (hab : exponent E a b ≤ 1) (hbc : exponent E b c ≤ 1) (hac : exponent E a c ≤ 1)
    (hmin : ∀ i ∈ U, 3 ≤ degree i E) : False := by
  have h1 := count_bound U E hu
  have h2 := minimum_degree U E hmin
  have h3 := triangle_count U E a b c htri
  omega

theorem obstruction (n : Nat) (U : List Nat) (E : List Edge)
    (hn : 10 ≤ n) (hu : U.Nodup) (hsize : U.length=n-4)
    (ht : E.length ≤ 2*n-6) (hi : intersecting U E)
    (hne : ∀ e ∈ E, internal U e → e.1 ≠ e.2)
    (hmin : ∀ i ∈ U, 3 ≤ degree i E)
    (hm : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → exponent E a b ≤ 1) : False := by
  rcases classification U E hi hne with ⟨x,hx⟩ | ⟨a,ha,b,hb,c,hc,hab,hac,hbc,htri⟩
  · exact star_bound n U E x hn hu hsize ht hx hmin
  · exact triangle_bound n U E a b c hn hu hsize ht htri
      (hm a ha b hb hab) (hm b hb c hc hbc) (hm a ha c hc hac) hmin

/-- C records the presence of a nonzero coefficient. A low degree or
a repeated internal edge would produce a nonzero coefficient one order
lower. The base cases, degree bound, deletion and contraction are inputs. -/
theorem all_orders (C : Nat → List Nat → List Edge → Prop)
    (base : ∀ n, n ≤ 9 → ∀ U E, ¬C n U E)
    (data : ∀ n U E, C n U E → U.Nodup ∧ U.length=n-4 ∧ E.length ≤ 2*n-6 ∧
      intersecting U E ∧ (∀ e ∈ E, internal U e → e.1 ≠ e.2))
    (deletion : ∀ n U E, 10 ≤ n → C n U E → ∀ i ∈ U, degree i E ≤ 2 →
      ∃ U' E', C (n-1) U' E')
    (contraction : ∀ n U E, 10 ≤ n → C n U E →
      ∀ a ∈ U, ∀ b ∈ U, a ≠ b → 2 ≤ exponent E a b → ∃ U' E', C (n-1) U' E') :
    ∀ n U E, ¬C n U E := by
  intro n
  induction n with
  | zero => exact base 0 (by decide)
  | succ n ih =>
    by_cases hs : n+1 ≤ 9
    · exact base (n+1) hs
    intro U E h
    obtain ⟨hu,hsize,ht,hi,hne⟩ := data _ _ _ h
    have hn : 10 ≤ n+1 := by omega
    apply obstruction (n+1) U E hn hu hsize ht hi hne
    · intro i hit
      by_cases hlow : degree i E ≤ 2
      · obtain ⟨U',E',h'⟩ := deletion _ _ _ hn h i hit hlow
        exact False.elim (ih U' E' h')
      · omega
    · intro a ha b hb hab
      by_cases hhigh : 2 ≤ exponent E a b
      · obtain ⟨U',E',h'⟩ := contraction _ _ _ hn h a ha b hb hab hhigh
        exact False.elim (ih U' E' h')
      · omega

/-- At order nine the connected degree count forces a single excess
incidence once the four marked endpoints and five unmarked vertices
meet their respective minima. -/
theorem order_nine (d p r : Nat)
    (hd : d ≤ 2*9-6) (hp : 4*2 ≤ p) (hr : 5*3 ≤ r) (he : p+r=2*d) :
    d=12 ∧ ((p=9 ∧ r=15) ∨ (p=8 ∧ r=16)) := by omega

section Top
open Lean.Grind Std
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1800000

/- In the following algebra T is the grounded determinant, x and y
are the two diagonal transfer entries, and v is their mixed entry.
The variables i,j denote diagonal entries of the inverse matrix. -/
theorem transfer_current (T x y v : R) :
    T*x*(T*y)-T*(T*(x*y-v^2))=(T*v)^2 := by grind only

def shift (T i x u : R) := T*(i*x-u^2)
def mixed (T i x y v u a : R) := T*(i*(x*y-v^2)-u^2*y-x*a^2+2*v*u*a)
def transfer_shift (T i v u a : R) := T*(i*v-u*a)

/-- Cancellation in the two diagonal derivatives at a background edge.
Here u,w are the entries of the first response and a,b of the second. -/
theorem bracket (T i j x y v u w a b : R) :
    shift T i x u * shift T j y b + shift T j x w * shift T i y a -
    T*i*mixed T j x y v w b - T*j*mixed T i x y v u a -
    2*transfer_shift T i v u a * transfer_shift T j v w b =
      T^2*(u*b-w*a)^2 := by
  unfold shift mixed transfer_shift
  grind only

/-- i,j,k stand for the entries K22,K33,K23. -/
def energy (i j k u w : R) := j*u^2+i*w^2-2*k*u*w

theorem diagonal_correction (T x i j k u w : R) :
    T*(T*(x*(i*j-k^2)-j*u^2-i*w^2+2*k*u*w))-T*x*(T*(i*j-k^2)) =
      -T^2*energy i j k u w := by
  unfold energy
  grind only

/-- Contributions of both orientations of an edge to the current sum. -/
theorem divergence_term (a b u w v z : R) :
    a*(v*(u-w)-u*(v-z))+b*(z*(w-u)-w*(z-v)) =
      (a-b)*(u*z-w*v) := by grind only

theorem current_correction (i j k u w : R) :
    (u-w)*((i+j)*(u-w)-u*(i-k)-w*(k-j)) =
      energy i j k u w-(-u*(u*k-w*i)+w*(u*j-w*k)) := by
  unfold energy
  grind only

def weighted : List (R × R × R) → R
  | [] => 0
  | (t,a,b) :: xs => t*(a-b)^2 + weighted xs

def moments : List (R × R × R) → R × R × R
  | [] => (0,0,0)
  | (t,a,b) :: xs =>
    let (p,q,r) := moments xs
    (t*a^2+p,t*a*b+q,t*b^2+r)

theorem square_sum (terms : List (R × R × R)) :
    weighted terms=(moments terms).1-2*(moments terms).2.1+(moments terms).2.2 := by
  induction terms with
  | nil => simp [weighted,moments]; grind only
  | cons x terms ih =>
    rcases x with ⟨t,a,b⟩
    simp only [weighted,moments]
    grind only

/-- The two highest degrees cancel once the determinant derivative
and the weighted current identities have been supplied. -/
theorem top_cancellation (T v B LB Bstar h J cross W rem : R)
    (terms : List (R × R × R)) (hb : B=T*v) (hs : Bstar=LB-T*h)
    (he : v*h=J-cross) (hm : moments terms=(J,cross,W))
    (hr : rem=2*B*LB-T^2*J+T^2*W) :
    rem=2*B*Bstar+T^2*weighted terms := by
  rw [square_sum,hm]
  simp only
  grind only

end Top
end CycleDegree
