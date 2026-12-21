import LayerTransfer

/-! Unrestricted three-terminal pieces along a chain of rank-one cuts.
The normalized input for a piece is three pair masses and a defect between
zero and their minimum. Relating this table to an actual graph is a
separate mathematical argument. -/
namespace DecoratedChain
open Lean.Grind Std LayerCone LayerCone.Pair LayerCone.Part LayerTransfer

variable {R : Type} [Field R]

def G (i : Pair) : Form R := fun x y =>
  B i.next i x y + B i.next.next i x y - X i x y

def glue (t : Pair → R) (d : R) (f : Column R) : Column R
  | discrete => f discrete + t p*f (pair p) + t q*f (pair q) + t r*f (pair r) +
      (t p*t q + t p*t r + t q*t r + d)*f triple
  | pair i => f (pair i) + (t i.next+t i.next.next)*f triple
  | triple => f triple

def addTable (t : Pair → R) (d : R) (v : Form R) : Form R :=
  fun f g => v (glue t d f) (glue t d g)

/-- Resolve the extra triple coefficient into the three additional generators. -/
theorem table_A (t : Pair → R) (d : R) (i : Pair) :
    let j := i.next
    let k := i.next.next
    addTable t d (A i) = plus (A i)
      (plus (scale (t j-d) (B j i)) (plus (scale (t k-d) (B k i))
      (plus (scale d (G i)) (plus (scale ((t j)^2) (X j))
      (plus (scale ((t k)^2) (X k)) (scale (t j*t k) (C i))))))) := by
  intro j k
  funext x y
  dsimp only [j,k]
  cases i <;> dsimp only [addTable, glue, A, B, C, G, X, scale, plus, wedge, Pair.next]
  all_goals grind only

theorem table_B (t : Pair → R) (d : R) (i j : Pair) (h : i ≠ j) :
    addTable t d (B i j) =
      plus (B i j) (plus (scale (2*t i) (X i))
        (scale (if j = i.next then t i.next.next else t i.next) (C j))) := by
  funext x y
  cases i <;> cases j <;> simp_all [addTable,glue,B,C,X,scale,plus,wedge,Pair.next]
  all_goals grind only

theorem table_C (t : Pair → R) (d : R) (i : Pair) :
    addTable t d (C i) = C i := by
  funext x y
  dsimp only [addTable,glue,C,X,wedge]
  grind only

theorem table_D (t : Pair → R) (d : R) (i : Pair) :
    addTable t d (D i) = plus (D i) (weighted (t p) (t q) (t r) X) := by
  funext x y
  dsimp only [addTable,glue,D,X,wedge,weighted,plus,scale]
  grind only

theorem table_G (t : Pair → R) (d : R) (i : Pair) :
    let j := i.next
    let k := i.next.next
    addTable t d (G i) = plus (G i)
      (plus (scale (2*t j) (X j)) (plus (scale (2*t k) (X k)) (scale (t j+t k) (C i)))) := by
  intro j k
  funext x y
  dsimp only [j,k]
  cases i <;> dsimp only [addTable, glue, B, C, G, X, scale, plus, wedge, Pair.next]
  all_goals grind only

set_option maxHeartbeats 1200000 in
theorem G_formula (x y z h : R) :
    let s := x+y
    let l := s+z
    Crossing.test h (minors (G p) (rows x y z h)) =
      ⟨2*x*y*(4+h*(2*s+5*z)+2*h^2*z*l),
       2*x*y*(3*(2*s+z)+2*h*l*(2*s+3*z)+4*h^2*z*l^2),
       2*x*y*(3*(2*s+z)+2*h*l*(2*s+3*z)+h^2*l^2*(2*s+3*z)+2*h^3*z*l^3)⟩ := by
  dsimp only [Crossing.test, minors,G,B,X,wedge,rows,Crossing.row,Pair.next,plus]
  congr 1 <;> grind only

theorem image_G (a b c d : R) (m : Part → Crossing.Triple R) (i : Pair) :
    (fun f g => G i (pull a b c d m f) (pull a b c d m g)) =
      image a b c d (minors (G i) m) := by
  funext f g
  dsimp only [G,B,X,wedge,pull,combine,plus,scale,image,E,minors,A,weighted]
  grind only

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem add_nn {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ u+v := by grind

private theorem power_nn {u : R} {n : Nat} (hu : 0 ≤ u) : 0 ≤ u^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
  | succ n ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_nonneg ih hu

theorem G_nonnegative (x y z h : R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hh : 0 ≤ h) :
    Crossing.Nonnegative h (minors (G p) (rows x y z h)) := by
  unfold Crossing.Nonnegative
  rw [G_formula]
  refine ⟨?_, ?_, ?_⟩
  all_goals repeat' first
    | assumption
    | apply add_nn
    | apply OrderedRing.mul_nonneg
    | apply power_nn
    | exact OrderedRing.ofNat_nonneg _

theorem positive_G (x y z h : R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hh : 0 ≤ h) (i : Pair) :
    Crossing.Nonnegative h (minors (G i) (rows x y z h)) := by
  cases i
  · exact G_nonnegative x y z h hx hy hz hh
  · have eq : minors (G q) (rows x y z h) = minors (G p) (rows z x y h) := by
      dsimp only [minors,G,B,X,wedge,plus,rows,Pair.next]
      rw [cyclic' x y z h, show z+x+y = x+y+z by grind only,
        show z+x = x+z by grind only,show z+y = y+z by grind only]
    rw [eq]
    exact G_nonnegative z x y h hz hx hy hh
  · have eq : minors (G r) (rows x y z h) = minors (G p) (rows y z x h) := by
      dsimp only [minors,G,B,X,wedge,plus,rows,Pair.next]
      rw [cyclic x y z h,show y+z+x = x+y+z by grind only,
        show y+x = x+y by grind only,show z+x=x+z by grind only]
    rw [eq]
    exact G_nonnegative y z x h hy hz hx hh

inductive Wide : Form R → Prop where
  | base {u : Form R} : Cone u → Wide u
  | g (i : Pair) : Wide (G i)
  | add {u v : Form R} : Wide u → Wide v → Wide (plus u v)
  | smul {s : R} {u : Form R} : 0 ≤ s → Wide u → Wide (scale s u)

theorem decorated (t : Pair → R) (d : R) (hd : 0 ≤ d) (ht : ∀ i, d ≤ t i)
    {v : Form R} (hv : Wide v) : Wide (addTable t d v) := by
  have hn : ∀ i, 0 ≤ t i := fun i => by have := ht i; grind
  induction hv with
  | base hc =>
    induction hc with
    | a i =>
      rw [table_A]
      have h1 : i.next ≠ i := by cases i <;> decide
      have h2 : i.next.next ≠ i := by cases i <;> decide
      have h3 : 0 ≤ t i.next-d := by have := ht i.next; grind
      have h4 : 0 ≤ t i.next.next-d := by have := ht i.next.next; grind
      exact Wide.add (.base (.a _)) (.add (.base (.smul h3 (.b _ _ h1)))
        (.add (.base (.smul h4 (.b _ _ h2))) (.add (.smul hd (.g _))
          (.base (.add (.smul OrderedRing.sq_nonneg (X_mem _))
            (.add (.smul OrderedRing.sq_nonneg (X_mem _))
              (.smul (OrderedRing.mul_nonneg (hn _) (hn _)) (.c _))))))))
    | b i j hij =>
      rw [table_B t d i j hij]
      have h1 : 0 ≤ 2*t i := by have := hn i; grind
      have h2 : 0 ≤ (if j=i.next then t i.next.next else t i.next) := by split <;> apply hn
      exact Wide.base (.add (.b _ _ hij) (.add (.smul h1 (X_mem _)) (.smul h2 (.c _))))
    | c i => rw [table_C]; exact .base (.c _)
    | d i =>
      rw [table_D]
      exact Wide.base (.add (.d _) (weighted_mem X_mem _ _ _ (hn _) (hn _) (hn _)))
    | add _ _ hu hw => exact .add hu hw
    | smul h _ hu => exact .smul h hu
  | g i =>
    rw [table_G]
    have h1 : 0 ≤ 2*t i.next := by have := hn i.next; grind
    have h2 : 0 ≤ 2*t i.next.next := by have := hn i.next.next; grind
    exact Wide.add (.g _) (.base (.add (.smul h1 (X_mem _))
      (.add (.smul h2 (X_mem _)) (.smul (add_nn (hn _) (hn _)) (.c _)))))
  | add _ _ hu hw => exact .add hu hw
  | smul h _ hu => exact .smul h hu

theorem transfer (x y z u v w : R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    {f : Form R} (hf : Wide f) :
    Cone (fun a b => f (crossing x y z u v w a) (crossing x y z u v w b)) := by
  induction hf with
  | base hf => exact crossing_mem x y z u v w hx hy hz hu hv hw hf
  | g i =>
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
    rw [image_G]
    exact image_mem _ _ _ _ _ h1 h2 h3 h4 h5
      (positive_G _ _ _ _ hx hy hz (by grind) i)
  | add _ _ hu hw => exact .add hu hw
  | smul h _ hu => exact .smul h hu

theorem terminal_sign {v : Form R} (hv : Wide v) (j : Pair) :
    v (J discrete) (J (pair j)) ≤ 0 := by
  have hp : (0 : R) < 1 := OrderedRing.zero_lt_one
  induction hv with
  | base hv => exact terminal hv j
  | g i => cases i <;> cases j <;> simp [G, B, X, plus, wedge, J, Pair.next] <;> grind
  | add _ _ hu hw => unfold plus; grind
  | @smul s v h _ hu =>
    have h1 := OrderedRing.mul_nonneg h (show 0 ≤ -v (J discrete) (J (pair j)) by grind)
    unfold scale
    grind

inductive Step (R : Type) where
  | cell (t : Pair → R) (d : R)
  | link (x y z u v w : R)

def Step.valid : Step R → Prop
  | .cell t d => 0 ≤ d ∧ ∀ i, d ≤ t i
  | .link x y z u v w => 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w

def Step.pull : Step R → Column R → Column R
  | .cell t d => glue t d
  | .link x y z u v w => crossing x y z u v w

def chain : List (Step R) → Column R → Column R
  | [], a => a
  | o :: os, a => o.pull (chain os a)

theorem chain_invariant (os : List (Step R)) (h : ∀ o ∈ os, o.valid)
    {f : Form R} (hf : Wide f) : Wide (fun a b => f (chain os a) (chain os b)) := by
  induction os generalizing f with
  | nil => exact hf
  | cons o os ih =>
    have hv := h o (by simp)
    apply ih (fun e he => h e (by simp [he])) (f := fun a b => f (o.pull a) (o.pull b))
    cases o with
    | cell t d => exact decorated t d hv.1 hv.2 hf
    | link x y z u v w =>
      obtain ⟨hx,hy,hz,hu,hv,hw⟩ := hv
      exact Wide.base (transfer x y z u v w hx hy hz hu hv hw hf)

def masses (os : List (Step R)) (i j : Pair) : Table R :=
  let u := chain os (J discrete)
  let v := chain os (J (pair j))
  ⟨u discrete,u (pair i),v discrete,v (pair i)⟩

theorem rayleigh (os : List (Step R)) (h : ∀ o ∈ os, o.valid) (i j : Pair) :
    let t := masses os i j
    t.neither*t.both ≤ t.first*t.last := by
  have h1 := terminal_sign (chain_invariant os h (.base (.a i))) j
  dsimp only [A,wedge] at h1
  dsimp only [masses]
  grind

theorem edge_sign (os : List (Step R)) (h : ∀ o ∈ os, o.valid) (i j : Pair)
    (s w : R) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    let t := masses os i j
    bothMass t s w * total t s w ≤ firstMass t s w * lastMass t s w := by
  intro t
  have h1 : t.neither*t.both ≤ t.first*t.last := rayleigh os h i j
  have h2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hs hw)
    (show 0 ≤ t.first*t.last - t.neither*t.both by grind)
  unfold bothMass total firstMass lastMass
  grind

end DecoratedChain
