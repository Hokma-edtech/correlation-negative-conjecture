import Std

/-!
# Pairwise separation at a stationary ratio

A cell records two inclusion probabilities and the joint probability
in one conditional law. The graph supplies the single-edge signs,
stationarity, the boundary comparison and the Hessian Gram matrix.
The separation theorem constructs both boundary comparisons explicitly.
-/

namespace PairGeometry
open Lean.Grind Std

structure Cell (K : Type) where
  i : K
  j : K
  ij : K

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def valid (x : Cell K) : Prop := x.i ≤ 1 ∧ 0 ≤ x.ij ∧ x.ij < x.j

def value (x : Cell K) (h U V : K) : K :=
  U*(1-h*x.i)+V*(x.j-h*x.ij)

def face (h U V : K) : Prop :=
  0 < h ∧ h ≤ 1 ∧ 0 ≤ U ∧ 0 < V ∧ (h = 1 ∨ U = 0)

def boundary (n a b u : Cell K) (d : K) : Prop :=
  ∀ h U V : K, face h U V →
  (1+d)*value n h U V*value u h U V ≤ value a h U V*value b h U V

def contrast (n a b u : Cell K) := n.ij+u.ij-a.ij-b.ij

/-- Deletion is a strict comparison, so neither first variation is zero. -/
theorem single (n a b u : K) (hs : a+b=n+u) (ha : a ≤ n) (hb : b ≤ n)
    (hd : (1-n)*(1-u) < (1-a)*(1-b)) : 0 < n-a ∧ 0 < n-b := by
  have he : (1-a)*(1-b)-(1-n)*(1-u)=(n-a)*(n-b) := by grind
  have : 0 < (n-a)*(n-b) := by grind
  grind

theorem hessian (n a b u : Cell K)
    (hi : a.i+b.i=n.i+u.i) (hj : a.j+b.j=n.j+u.j) :
    a.ij+b.ij+a.i*b.j+a.j*b.i-(n.ij+u.ij+n.i*u.j+n.j*u.i) =
    (n.i-a.i)*(n.j-b.j)+(n.i-b.i)*(n.j-a.j)-contrast n a b u := by
  unfold contrast
  grind

/-- xi and yj are the squared norms and z is the inner product. -/
theorem distance (p q r s xi yj z G : K)
    (hi : p*xi=q) (hj : r*yj=s) (hg : 2*p*r*z=p*s+q*r-G) :
    G=p*r*(xi+yj-2*z) := by grind

theorem lower (x : Cell K) (hx : valid x) {h U V : K} (hf : face h U V) :
    0 < value x h U V ∧ h*V*(x.j-x.ij) ≤ value x h U V := by
  obtain ⟨hi,hij,hj⟩ := hx
  obtain ⟨hh,h1,hu,hv,_⟩ := hf
  have hs := OrderedRing.mul_nonneg (show 0 ≤ h by grind) (show 0 ≤ 1-x.i by grind)
  have h0 := OrderedRing.mul_nonneg hu (show 0 ≤ 1-h*x.i by grind)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ 1-h by grind)
    (show 0 ≤ V*x.j by
      have := OrderedRing.mul_pos hv (show 0 < x.j by grind)
      grind)
  have h3 := OrderedRing.mul_pos (OrderedRing.mul_pos hh hv)
    (show 0 < x.j-x.ij by grind)
  unfold value
  grind

/-- Either suppress the first edge or force the second. -/
theorem equalize (x y : Cell K) (hi : 0 < x.i-y.i) (hj : 0 < x.j-y.j) :
    ∃ h U V : K, face h U V ∧ value x h U V = value y h U V := by
  let p := x.i-y.i
  let q := x.j-y.j
  let r := x.ij-y.ij
  suffices ∃ h : K, 0 < h ∧ h ≤ 1 ∧ 0 ≤ q-h*r ∧ (h=1 ∨ q-h*r=0) by
    obtain ⟨h,hh,h1,hu,hf⟩ := this
    refine ⟨h,q-h*r,h*p,⟨hh,h1,hu,OrderedRing.mul_pos hh hi,hf⟩,?_⟩
    unfold value
    dsimp [p,q,r]
    grind only
  have hq : 0 < q := hj
  by_cases hle : r ≤ q
  · exact ⟨1,by grind,by grind,by grind,by grind⟩
  · let h := q/r
    have he : h*r=q := Field.div_mul_cancel (by grind)
    have hr : 0 < r := by grind
    have hh : 0 < h := by
      by_cases hm : 0 < h
      · exact hm
      · have := OrderedRing.mul_nonneg (show 0 ≤ -h by grind) (show 0 ≤ r by grind)
        grind
    have h1 : h ≤ 1 := by
      by_cases hm : h ≤ 1
      · exact hm
      · have := OrderedRing.mul_pos (show 0 < h-1 by grind) hr
        grind
    exact ⟨h,hh,h1,by grind,by grind⟩

theorem step (n a b u : Cell K) (d : K) (hd : 0 < d)
    (hn : valid n) (hu : valid u)
    (hi : a.i+b.i=n.i+u.i) (hj : a.j+b.j=n.j+u.j)
    (hb : boundary n a b u d)
    (he : ∃ h U V : K, face h U V ∧ value n h U V = value a h U V) :
    d*(u.j-u.ij) ≤ contrast n a b u := by
  obtain ⟨h,U,V,hf,he⟩ := he
  have h0 := hb h U V hf
  have h1 := (lower n hn hf).1
  have h2 := (lower u hu hf).2
  have hv : 0 < h*V := OrderedRing.mul_pos hf.1 hf.2.2.2.1
  have h3 : value a h U V+value b h U V-value n h U V-value u h U V =
      h*V*contrast n a b u := by
    unfold value contrast
    grind
  have h4 : d*value u h U V ≤ h*V*contrast n a b u := by
    by_cases hle : d*value u h U V ≤ h*V*contrast n a b u
    · exact hle
    · have := OrderedRing.mul_pos h1
        (show 0 < d*value u h U V-h*V*contrast n a b u by grind)
      have eq : value n h U V*(d*value u h U V-h*V*contrast n a b u) =
          (1+d)*value n h U V*value u h U V-value a h U V*value b h U V := by grind
      grind
  have h5 := OrderedRing.mul_nonneg (show 0 ≤ d by grind)
    (show 0 ≤ value u h U V-h*V*(u.j-u.ij) by grind)
  by_cases hle : d*(u.j-u.ij) ≤ contrast n a b u
  · exact hle
  · have := OrderedRing.mul_pos hv
      (show 0 < d*(u.j-u.ij)-contrast n a b u by grind)
    grind

/-- Both comparisons for a fixed ordering of the two background edges. -/
theorem separation (n a b u : Cell K) (d : K) (hd : 0 < d)
    (hn : valid n) (hu : valid u)
    (hi : a.i+b.i=n.i+u.i) (hj : a.j+b.j=n.j+u.j)
    (hp : 0 < n.i-a.i) (hq : 0 < n.j-a.j)
    (hb : boundary n a b u d) :
    d*(n.j-n.ij) ≤ contrast n a b u ∧
    d*(u.j-u.ij) ≤ contrast n a b u ∧ 0 < contrast n a b u := by
  have h1 := step n a b u d hd hn hu hi hj hb (equalize n a hp hq)
  have hx : boundary u b a n d := by
    intro h U V hf
    have := hb h U V hf
    grind
  have he : ∃ h U V : K, face h U V ∧ value u h U V = value b h U V := by
    obtain ⟨h,U,V,hf,he⟩ := equalize b u (by grind) (by grind)
    exact ⟨h,U,V,hf,he.symm⟩
  have h2 := step u b a n d hd hu hn (by grind) (by grind) hx he
  have h3 := OrderedRing.mul_pos hd (show 0 < u.j-u.ij by
    have := hu.2.2
    grind)
  have : contrast n a b u = contrast u b a n := by unfold contrast; grind only
  grind

end PairGeometry
