import Crossing
import LayerCone

/-!
# A chain of five-state forest transfers

We use columns to evaluate the vector of partial forest masses. Each
operation acts on the columns by pullback. The two marked edges are
tested first and last. The file proves the sign for any finite sequence
of rank-one crossings and single within-layer edges, allowing zeros.
-/
namespace LayerTransfer
open Lean.Grind Std LayerCone LayerCone.Part LayerCone.Pair

variable {R : Type} [Field R]

/-- The five old partitions index the three coefficients P,Q,R. -/
def rows (x y z h : R) : Part → Crossing.Triple R
  | discrete => Crossing.row x y z h
  | pair p => Crossing.row (x+y) z 0 h
  | pair q => Crossing.row (x+z) y 0 h
  | pair r => Crossing.row (y+z) x 0 h
  | triple => Crossing.row (x+y+z) 0 0 h

def minors (v : Form R) (m : Part → Crossing.Triple R) : Crossing.Triple R :=
  let s := fun i => (m i).a
  let t := fun i => (m i).b
  let u := fun i => (m i).d
  ⟨v s t, v s u, v t u⟩

theorem minors_A (m : Part → Crossing.Triple R) (i : Pair) :
    minors (A i) m = Crossing.wedge (m discrete) (m (pair i)) := by
  dsimp only [minors, A, wedge, Crossing.wedge]
  congr 1 <;> grind only

theorem minors_B (m : Part → Crossing.Triple R) (i j : Pair) :
    minors (B i j) m = Crossing.plus (Crossing.wedge (m discrete) (m triple))
      (Crossing.wedge (m (pair i)) (m (pair j))) := by
  dsimp only [minors, B, plus, Crossing.plus, wedge, Crossing.wedge]
  congr 1 <;> grind only

theorem minors_C (m : Part → Crossing.Triple R) (i : Pair) :
    minors (C i) m = Crossing.minus
      (Crossing.plus (Crossing.wedge (m (pair i.next)) (m triple))
        (Crossing.wedge (m (pair i.next.next)) (m triple)))
      (Crossing.wedge (m (pair i)) (m triple)) := by
  dsimp only [minors, C, X, Crossing.plus, Crossing.minus, wedge, Crossing.wedge]
  congr 1 <;> grind only

theorem minors_D (m : Part → Crossing.Triple R) (i : Pair) :
    minors (D i) m = Crossing.minus (Crossing.wedge (m discrete) (m triple))
      (Crossing.wedge (m (pair i)) (m triple)) := by
  dsimp only [minors, D, X, Crossing.minus, wedge, Crossing.wedge]
  congr 1 <;> grind only

theorem swap12 (x y z h : R) :
    Crossing.row y x z h = Crossing.row x y z h := by
  dsimp only [Crossing.row]
  congr 1 <;> grind only

theorem swap23 (x y z h : R) :
    Crossing.row x z y h = Crossing.row x y z h := by
  dsimp only [Crossing.row]
  congr 1 <;> grind only

theorem cyclic (x y z h : R) :
    Crossing.row y z x h = Crossing.row x y z h := by
  rw [swap23 y x z h, swap12]

theorem cyclic' (x y z h : R) :
    Crossing.row z x y h = Crossing.row x y z h := by
  rw [swap12 x z y h, swap23]

theorem swap13 (x y z h : R) :
    Crossing.row z y x h = Crossing.row x y z h := by
  rw [swap12 y z x h, cyclic]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem positive_A (x y z h : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hh : 0 ≤ h) (i : Pair) :
    Crossing.Nonnegative h (minors (A i) (rows x y z h)) := by
  cases i
  · have eq : minors (A p) (rows x y z h) =
        Crossing.ray0 x y z h := by
      rw [minors_A]
      rfl
    rw [eq]
    exact Crossing.nonnegative0 x y z h hx hy hz hh
  · have eq : minors (A q) (rows x y z h) =
        Crossing.ray0 z x y h := by
      rw [minors_A]
      dsimp only [rows, Crossing.ray0]
      rw [cyclic' x y z h,
          show z+x = x+z by grind only]
    rw [eq]
    exact Crossing.nonnegative0 z x y h hz hx hy hh
  · have eq : minors (A r) (rows x y z h) =
        Crossing.ray0 y z x h := by
      rw [minors_A]
      dsimp only [rows, Crossing.ray0]
      rw [cyclic x y z h]
    rw [eq]
    exact Crossing.nonnegative0 y z x h hy hz hx hh

theorem positive_B (x y z h : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hh : 0 ≤ h) (i j : Pair) (hne : i ≠ j) :
    Crossing.Nonnegative h (minors (B i j) (rows x y z h)) := by
  cases i <;> cases j
  · exact (hne rfl).elim
  · have eq : minors (B p q) (rows x y z h) =
        Crossing.ray3 x y z h := by
      rw [minors_B]
      rfl
    rw [eq]
    exact Crossing.nonnegative3 x y z h hx hy hz hh
  · have eq : minors (B p r) (rows x y z h) =
        Crossing.ray3 y x z h := by
      rw [minors_B]
      dsimp only [rows, Crossing.ray3]
      rw [swap12 x y z h,
          show y+x+z = x+y+z by grind only,
          show y+x = x+y by grind only]
    rw [eq]
    exact Crossing.nonnegative3 y x z h hy hx hz hh
  · have eq : minors (B q p) (rows x y z h) =
        Crossing.ray3 x z y h := by
      rw [minors_B]
      dsimp only [rows, Crossing.ray3]
      rw [swap23 x y z h,
          show x+z+y = x+y+z by grind only]
    rw [eq]
    exact Crossing.nonnegative3 x z y h hx hz hy hh
  · exact (hne rfl).elim
  · have eq : minors (B q r) (rows x y z h) =
        Crossing.ray3 z x y h := by
      rw [minors_B]
      dsimp only [rows, Crossing.ray3]
      rw [cyclic' x y z h,
          show z+x+y = x+y+z by grind only,
          show z+x = x+z by grind only,
          show z+y = y+z by grind only]
    rw [eq]
    exact Crossing.nonnegative3 z x y h hz hx hy hh
  · have eq : minors (B r p) (rows x y z h) =
        Crossing.ray3 y z x h := by
      rw [minors_B]
      dsimp only [rows, Crossing.ray3]
      rw [cyclic x y z h,
          show y+z+x = x+y+z by grind only,
          show y+x = x+y by grind only]
    rw [eq]
    exact Crossing.nonnegative3 y z x h hy hz hx hh
  · have eq : minors (B r q) (rows x y z h) =
        Crossing.ray3 z y x h := by
      rw [minors_B]
      dsimp only [rows, Crossing.ray3]
      rw [swap13 x y z h,
          show z+y+x = x+y+z by grind only,
          show z+y = y+z by grind only,
          show z+x = x+z by grind only]
    rw [eq]
    exact Crossing.nonnegative3 z y x h hz hy hx hh
  · exact (hne rfl).elim

theorem positive_C (x y z h : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hh : 0 ≤ h) (i : Pair) :
    Crossing.Nonnegative h (minors (C i) (rows x y z h)) := by
  cases i
  · have eq : minors (C p) (rows x y z h) =
        Crossing.ray9 x y z h := by
      rw [minors_C]
      rfl
    rw [eq]
    exact Crossing.nonnegative9 x y z h hx hy hz hh
  · have eq : minors (C q) (rows x y z h) =
        Crossing.ray9 z x y h := by
      rw [minors_C]
      dsimp only [rows, Crossing.ray9, Pair.next]
      rw [show z+x+y = x+y+z by grind only,
          show z+x = x+z by grind only,
          show z+y = y+z by grind only]
    rw [eq]
    exact Crossing.nonnegative9 z x y h hz hx hy hh
  · have eq : minors (C r) (rows x y z h) =
        Crossing.ray9 y z x h := by
      rw [minors_C]
      dsimp only [rows, Crossing.ray9, Pair.next]
      rw [show y+z+x = x+y+z by grind only,
          show y+x = x+y by grind only,
          show z+x = x+z by grind only]
    rw [eq]
    exact Crossing.nonnegative9 y z x h hy hz hx hh

theorem positive_D (x y z h : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hh : 0 ≤ h) (i : Pair) :
    Crossing.Nonnegative h (minors (D i) (rows x y z h)) := by
  cases i
  · have eq : minors (D p) (rows x y z h) =
        Crossing.ray12 x y z h := by
      rw [minors_D]
      rfl
    rw [eq]
    exact Crossing.nonnegative12 x y z h hx hy hz hh
  · have eq : minors (D q) (rows x y z h) =
        Crossing.ray12 z x y h := by
      rw [minors_D]
      dsimp only [rows, Crossing.ray12]
      rw [cyclic' x y z h,
          show z+x+y = x+y+z by grind only,
          show z+x = x+z by grind only]
    rw [eq]
    exact Crossing.nonnegative12 z x y h hz hx hy hh
  · have eq : minors (D r) (rows x y z h) =
        Crossing.ray12 y z x h := by
      rw [minors_D]
      dsimp only [rows, Crossing.ray12]
      rw [cyclic x y z h,
          show y+z+x = x+y+z by grind only]
    rw [eq]
    exact Crossing.nonnegative12 y z x h hy hz hx hh


theorem positive_minors (x y z h : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hh : 0 ≤ h) {v : Form R} (hv : Cone v) :
    Crossing.Nonnegative h (minors v (rows x y z h)) := by
  induction hv with
  | a i => exact positive_A x y z h hx hy hz hh i
  | b i j hne => exact positive_B x y z h hx hy hz hh i j hne
  | c i => exact positive_C x y z h hx hy hz hh i
  | d i => exact positive_D x y z h hx hy hz hh i
  | add _ _ hu hw =>
    simp only [Crossing.Nonnegative, Crossing.test, minors, plus] at hu hw ⊢
    grind
  | @smul s u hs _ hu =>
    obtain ⟨ha,hb,hd⟩ := hu
    have h1 := OrderedRing.mul_nonneg hs ha
    have h2 := OrderedRing.mul_nonneg hs hb
    have h3 := OrderedRing.mul_nonneg hs hd
    simp only [Crossing.Nonnegative, Crossing.test, minors, scale] at h1 h2 h3 ⊢
    grind

/-- The unscaled three-column pullback. -/
def combine (m : Part → Crossing.Triple R) (a b c : R) : Column R :=
  fun i => a*(m i).a + b*(m i).b + c*(m i).d

theorem expansion {v : Form R} (hv : Cone v) (m : Part → Crossing.Triple R)
    (a b c x y z : R) :
    v (combine m a b c) (combine m x y z) =
      (minors v m).a * (a*y-b*x) + (minors v m).b * (a*z-c*x) +
      (minors v m).d * (b*z-c*y) := by
  induction hv with
  | a i => dsimp only [minors, A, wedge, combine]; grind only
  | b i j h => dsimp only [minors, B, plus, wedge, combine]; grind only
  | c i => dsimp only [minors, C, X, wedge, combine]; grind only
  | d i => dsimp only [minors, D, X, wedge, combine]; grind only
  | add _ _ hu hw =>
    dsimp only [minors, plus] at hu hw ⊢
    grind only
  | smul _ _ hu =>
    dsimp only [minors, scale] at hu ⊢
    grind only

def E : Form R := wedge discrete triple

def weighted (a b c : R) (g : Pair → Form R) : Form R :=
  plus (plus (scale a (g p)) (scale b (g q))) (scale c (g r))

def image (a b c d : R) (n : Crossing.Triple R) : Form R :=
  plus (scale n.a (weighted a b c A))
    (scale d (plus (scale n.b E) (scale n.d (weighted a b c X))))

/-- Pullback of an actual test column, including the three target pair
products a,b,c and the triple product d. -/
def pull (a b c d : R) (m : Part → Crossing.Triple R) (f : Column R) : Column R :=
  combine m (f discrete) (a*f (pair p)+b*f (pair q)+c*f (pair r)) (d*f triple)

theorem image_eq {v : Form R} (hv : Cone v) (a b c d : R)
    (m : Part → Crossing.Triple R) :
    (fun f g => v (pull a b c d m f) (pull a b c d m g)) = image a b c d (minors v m) := by
  funext f g
  unfold pull
  rw [expansion hv]
  dsimp only [image, weighted, plus, scale, E, X, A, wedge]
  grind only

theorem E_mem : Cone (E (R := R)) := by
  have eq : E (R := R) = plus (D p) (X p) := by
    funext f g
    unfold E plus D
    grind only
  rw [eq]
  exact Cone.add (Cone.d _) (X_mem _)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem weighted_mem {g : Pair → Form R} (hg : ∀ i, Cone (g i)) (a b c : R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Cone (weighted a b c g) :=
  Cone.add (Cone.add (Cone.smul ha (hg p)) (Cone.smul hb (hg q))) (Cone.smul hc (hg r))

theorem image_mem (a b c d h : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hs : a+b+c ≤ h^2) {n : Crossing.Triple R}
    (hn : Crossing.Nonnegative h n) : Cone (image a b c d n) := by
  simp only [Crossing.Nonnegative, Crossing.test] at hn
  refine Cone.add (Cone.smul hn.1 (weighted_mem Cone.a a b c ha hb hc)) (Cone.smul hd ?_)
  by_cases hp : 0 ≤ n.d
  · exact Cone.add (Cone.smul hn.2.1 E_mem)
      (Cone.smul hp (weighted_mem X_mem a b c ha hb hc))
  have hm : 0 ≤ -n.d := by grind
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ h^2-(a+b+c) by grind) hm
  have h2 : 0 ≤ n.b + (a+b+c)*n.d := by grind
  have eq : plus (scale n.b E) (scale n.d (weighted a b c X)) =
      plus (scale (n.b + (a+b+c)*n.d) E) (scale (-n.d) (weighted a b c D)) := by
    funext f g
    dsimp only [plus, scale, weighted, E, D]
    grind only
  rw [eq]
  exact Cone.add (Cone.smul h2 E_mem) (Cone.smul hm (weighted_mem Cone.d a b c ha hb hc))

/-- A crossing has weights (x,y,z) times (u,v,w) transposed. -/
def crossing (x y z u v w : R) : Column R → Column R :=
  pull (u*v) (u*w) (v*w) (u*v*w) (rows x y z (u+v+w))

theorem crossing_mem (x y z u v w : R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    {f : Form R} (hf : Cone f) :
    Cone (fun a b => f (crossing x y z u v w a) (crossing x y z u v w b)) := by
  have h1 := OrderedRing.mul_nonneg hu hv
  have h2 := OrderedRing.mul_nonneg hu hw
  have h3 := OrderedRing.mul_nonneg hv hw
  have h4 := OrderedRing.mul_nonneg h1 hw
  have h5 : u*v+u*w+v*w ≤ (u+v+w)^2 := by
    have hu2 : 0 ≤ u^2 := OrderedRing.sq_nonneg
    have hv2 : 0 ≤ v^2 := OrderedRing.sq_nonneg
    have hw2 : 0 ≤ w^2 := OrderedRing.sq_nonneg
    grind
  unfold crossing
  rw [image_eq hf]
  exact image_mem _ _ _ _ _ h1 h2 h3 h4 h5
    (positive_minors _ _ _ _ hx hy hz (by grind) hf)

inductive Op (R : Type) where
  | edge (s : R) (i : Pair)
  | cross (x y z u v w : R)

def Op.valid : Op R → Prop
  | .edge s _ => 0 ≤ s
  | .cross x y z u v w => 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w

def Op.apply : Op R → Column R → Column R
  | .edge s i => LayerCone.insert s i
  | .cross x y z u v w => crossing x y z u v w

theorem op_mem (o : Op R) (ho : o.valid) {f : Form R} (hf : Cone f) :
    Cone (fun a b => f (o.apply a) (o.apply b)) := by
  cases o with
  | edge s i => exact invariant _ ho i hf
  | cross x y z u v w =>
    obtain ⟨hx,hy,hz,hu,hv,hw⟩ := ho
    exact crossing_mem x y z u v w hx hy hz hu hv hw hf

/-- Operations are listed in chronological order. Columns pull back in
the reverse order. -/
def run : List (Op R) → Column R → Column R
  | [], a => a
  | o :: os, a => o.apply (run os a)

theorem run_mem (os : List (Op R)) (h : ∀ o ∈ os, o.valid) {f : Form R} (hf : Cone f) :
    Cone (fun a b => f (run os a) (run os b)) := by
  induction os generalizing f with
  | nil => exact hf
  | cons o os ih =>
    exact ih (fun e he => h e (by simp [he])) (op_mem o (h o (by simp)) hf)

/-- The table has rows indexed by whether the first mark is included,
and columns indexed by whether the last mark is included. The marks'
own weights are omitted from the table. -/
structure Table (R : Type) where
  neither : R
  first : R
  last : R
  both : R

def table (os : List (Op R)) (i j : Pair) : Table R :=
  let u := run os (J discrete)
  let v := run os (J (pair j))
  ⟨u discrete, u (pair i), v discrete, v (pair i)⟩

theorem table_sign (os : List (Op R)) (h : ∀ o ∈ os, o.valid) (i j : Pair) :
    let t := table os i j
    t.neither*t.both ≤ t.first*t.last := by
  have h1 := terminal (run_mem os h (Cone.a i)) j
  dsimp only [A, wedge] at h1
  dsimp only [table]
  grind

/-- The four unnormalized masses are, respectively, all forests,
those containing each of the marks, and those containing both. -/
def total (t : Table R) (s w : R) := t.neither + s*t.first + w*t.last + s*w*t.both
def firstMass (t : Table R) (s w : R) := s*t.first + s*w*t.both
def lastMass (t : Table R) (s w : R) := w*t.last + s*w*t.both
def bothMass (t : Table R) (s w : R) := s*w*t.both

theorem chain_sign (os : List (Op R)) (h : ∀ o ∈ os, o.valid) (i j : Pair)
    (s w : R) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    let t := table os i j
    bothMass t s w * total t s w ≤ firstMass t s w * lastMass t s w := by
  intro t
  have h1 : t.neither*t.both ≤ t.first*t.last := table_sign os h i j
  have h2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hs hw)
    (show 0 ≤ t.first*t.last-t.neither*t.both by grind)
  unfold bothMass total firstMass lastMass
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Positive expansions of the crossing row by the choices of old
blocks incident to the new nontrivial component. -/
theorem row_expansion (x y z h : R) :
    let a := 1+x*h
    let b := 1+y*h
    let c := 1+z*h
    Crossing.row x y z h =
    ⟨a*b*c, x^2*b*c+y^2*a*c+z^2*a*b,
     x^3*b*c+y^3*a*c+z^3*a*b+2*h*(x^2*y^2*c+x^2*z^2*b+y^2*z^2*a)⟩ := by
  dsimp only [Crossing.row]
  congr 1 <;> grind only

private theorem add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by grind

private theorem pow_nonneg {a : R} {n : Nat} (ha : 0 ≤ a) : 0 ≤ a^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_nonneg ih ha

def GoodRow (t : Crossing.Triple R) := 0 < t.a ∧ 0 ≤ t.b ∧ 0 ≤ t.d

theorem row_good (x y z h : R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hh : 0 ≤ h) :
    GoodRow (Crossing.row x y z h) := by
  have hp : (0 : R) < 1 := OrderedRing.zero_lt_one
  have ha : 0 < 1+x*h := by have := OrderedRing.mul_nonneg hx hh; grind
  have hb : 0 < 1+y*h := by have := OrderedRing.mul_nonneg hy hh; grind
  have hc : 0 < 1+z*h := by have := OrderedRing.mul_nonneg hz hh; grind
  have ha' : 0 ≤ 1+x*h := by grind
  have hb' : 0 ≤ 1+y*h := by grind
  have hc' : 0 ≤ 1+z*h := by grind
  rw [row_expansion]
  refine ⟨OrderedRing.mul_pos (OrderedRing.mul_pos ha hb) hc, ?_, ?_⟩
  all_goals repeat' first
    | assumption
    | apply add_nonneg
    | apply OrderedRing.mul_nonneg
    | apply pow_nonneg
    | exact OrderedRing.ofNat_nonneg _

def Good (f : Column R) := (∀ i, 0 ≤ f i) ∧ 0 < f discrete

theorem op_good (o : Op R) (ho : o.valid) {f : Column R} (hf : Good f) :
    Good (o.apply f) := by
  obtain ⟨hn,hp⟩ := hf
  cases o with
  | edge s i =>
    have hs : 0 ≤ s := ho
    have h1 := OrderedRing.mul_nonneg hs (hn (pair i))
    have h2 := OrderedRing.mul_nonneg hs (hn triple)
    constructor
    · intro j
      have := hn j
      cases j with
      | discrete => dsimp only [Op.apply, LayerCone.insert]; grind
      | pair k => dsimp only [Op.apply, LayerCone.insert]; split <;> grind
      | triple => exact hn _
    · dsimp only [Op.apply, LayerCone.insert]; grind
  | cross x y z u v w =>
    obtain ⟨hx,hy,hz,hu,hv,hw⟩ := ho
    have h1 := OrderedRing.mul_nonneg hu hv
    have h2 := OrderedRing.mul_nonneg hu hw
    have h3 := OrderedRing.mul_nonneg hv hw
    have h4 := OrderedRing.mul_nonneg h1 hw
    have h5 : 0 ≤ u*v*f (pair p)+u*w*f (pair q)+v*w*f (pair r) :=
      add_nonneg (add_nonneg (OrderedRing.mul_nonneg h1 (hn _))
        (OrderedRing.mul_nonneg h2 (hn _))) (OrderedRing.mul_nonneg h3 (hn _))
    have h6 := OrderedRing.mul_nonneg h4 (hn triple)
    have allpos (i : Part) : 0 < crossing x y z u v w f i := by
      have hg : GoodRow (rows x y z (u+v+w) i) := by
        cases i with
        | discrete => exact row_good _ _ _ _ hx hy hz (by grind)
        | pair k => cases k <;> apply row_good <;> grind
        | triple => apply row_good <;> grind
      have hu1 := OrderedRing.mul_pos hp hg.1
      have hu2 := OrderedRing.mul_nonneg h5 hg.2.1
      have hu3 := OrderedRing.mul_nonneg h6 hg.2.2
      dsimp only [crossing, pull, combine]
      grind
    exact ⟨fun i => by have := allpos i; dsimp only [Op.apply]; grind, allpos discrete⟩

theorem run_good (os : List (Op R)) (h : ∀ o ∈ os, o.valid) (j : Part) :
    Good (run os (J j)) := by
  induction os with
  | nil =>
    have hp : (0 : R) < 1 := OrderedRing.zero_lt_one
    cases j <;> constructor
    all_goals first
      | exact hp
      | intro i
        cases i <;> simp only [run, J] <;> try split
        all_goals grind
  | cons o os ih =>
    exact op_good o (h o (by simp)) (ih (fun e he => h e (by simp [he])))

theorem total_positive (os : List (Op R)) (h : ∀ o ∈ os, o.valid) (i j : Pair)
    (s w : R) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    0 < total (table os i j) s w := by
  have h1 := (run_good os h discrete).2
  have h2 := OrderedRing.mul_nonneg hs ((run_good os h discrete).1 (pair i))
  have h3 := OrderedRing.mul_nonneg hw ((run_good os h (pair j)).1 discrete)
  have h4 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hs hw)
    ((run_good os h (pair j)).1 (pair i))
  dsimp only [total, table]
  grind

theorem probabilities (os : List (Op R)) (h : ∀ o ∈ os, o.valid) (i j : Pair)
    (s w : R) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    let t := table os i j
    let Z := total t s w
    bothMass t s w / Z ≤ (firstMass t s w / Z) * (lastMass t s w / Z) := by
  intro t Z
  have hZ : 0 < Z := total_positive os h i j s w hs hw
  have h1 : bothMass t s w * Z ≤ firstMass t s w * lastMass t s w :=
    chain_sign os h i j s w hs hw
  have h2 : bothMass t s w / Z * Z = bothMass t s w := Field.div_mul_cancel (by grind)
  have h3 : firstMass t s w / Z * Z = firstMass t s w := Field.div_mul_cancel (by grind)
  have h4 : lastMass t s w / Z * Z = lastMass t s w := Field.div_mul_cancel (by grind)
  by_cases hg : bothMass t s w / Z ≤ (firstMass t s w / Z) * (lastMass t s w / Z)
  · exact hg
  have hp := OrderedRing.mul_pos (OrderedRing.mul_pos hZ hZ)
    (show 0 < bothMass t s w / Z - (firstMass t s w / Z) * (lastMass t s w / Z) by grind)
  rw [← h2, ← h3, ← h4] at h1
  grind

end LayerTransfer
