import MarkedTriangle
/-!
# A second promotion of a terminal

The cut inequality for a weighted quadratic form on the full cube
follows from its values on binary cuts and its singleton bounds.
The graph supplies those bounds, the cycle-tree counts, and the
boundary comparison in the radial step.
-/
namespace Promotion
open Lean.Grind Std
variable {K : Type} [CommRing K]
variable {ι : Type}

/-- The pair at distance w along the path. P is the product of the
unscaled path activities. -/
theorem cycle (P w y : K) :
    P*(w+y*w*(1-w))*P-P*(1+y)*(P*w*(1-w)) = P^2*w^2 := by grind only

/-- The forgotten vertex joins i, joins j, joins neither, or joins h
outside the pair. h denotes the sum of all remaining pair masses at l. -/
theorem forget (a x y h t p : K) :
    a+(a*x+a*y+x*y+t)+(a*h+p) =
      a*(1+x+y+h)+x*y+(t+p) := by grind only

/-- Product formula for the contribution of new pair terms. -/
theorem cross_term (x y u v : K) :
    x*y*(u-v)^2 = x*(y*v^2)+y*(x*u^2)-2*(x*u)*(y*v) := by grind only

/-- The coordinates R and C in the article have denominators 2 and 4. -/
theorem centered (x u v b : K) :
    4*(x*v-u^2+b) = 4*(1+x)*v+(4*(b+u-v)+1)-(2*u+1)^2 := by grind only

def energy (pairs : List (ι × ι × K)) (q : ι → K) : K :=
  (pairs.map fun (i,j,b) => b*(q i-q j)^2).sum

def loss (marks : List (ι × K)) (q : ι → K) : K :=
  (marks.map fun (i,x) => x*q i*(1-q i)).sum

def mass (marks : List (ι × K)) (v : ι → K) : K :=
  (marks.map fun (i,x) => x*(v i)^2).sum

def translate (q v : ι → K) (t : K) : ι → K := fun i => q i+t*v i

theorem round_energy (p : List (ι × ι × K)) (q v : ι → K) (t : K) :
    (1-t)*energy p (translate q v (-t))+t*energy p (translate q v (1-t)) =
      energy p q+t*(1-t)*energy p v := by
  unfold energy
  induction p with
  | nil => simp <;> grind only
  | cons x xs ih =>
    obtain ⟨i,j,b⟩ := x
    simp only [List.map_cons, List.sum_cons]
    unfold translate at *
    grind only

theorem round_loss (m : List (ι × K)) (q v : ι → K) (t : K) :
    (1-t)*loss m (translate q v (-t))+t*loss m (translate q v (1-t)) =
      loss m q-t*(1-t)*mass m v := by
  unfold loss mass
  induction m with
  | nil => simp <;> grind only
  | cons x xs ih =>
    obtain ⟨i,b⟩ := x
    simp only [List.map_cons, List.sum_cons]
    unfold translate at *
    grind only

def binary (x : K) : Prop := x=0 ∨ x=1

theorem binary_loss (m : List (ι × K)) (q : ι → K) (h : ∀ i, binary (q i)) :
    loss m q = 0 := by
  unfold loss
  induction m with
  | nil => simp <;> grind only
  | cons x xs ih =>
    obtain ⟨i,b⟩ := x
    simp only [List.map_cons, List.sum_cons, ih]
    rcases h i with hi|hi <;> simp [hi] <;> grind only

/-- e,u,v,x,c are derivatives of E₀,U,V,X,C respectively.
R and S here are the unscaled shifted coordinates. -/
theorem radial (e u v x c C R S r : K) :
    ((r*R+r*S)^2*(e+v)+(r*R+r*S)*(c-2*(r*R)*u)-(C-(r*R)^2)*x) =
      MarkedTriangle.F ((R+S)^2*(e+v)-2*R*(R+S)*u+R^2*x)
        ((R+S)*c) (C*x) r := by
  unfold MarkedTriangle.F
  grind only

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable [DecidableEq ι]
def basis (i : ι) : ι → K := fun j => if j=i then 1 else 0

/-- Induction on the coordinates yet to be rounded. The list may
contain repetitions and may omit coordinates that are already binary. -/
theorem cut_bound (p : List (ι × ι × K)) (m : List (ι × K))
    (hcut : ∀ u : ι → K, (∀ i, binary (u i)) → 0 ≤ energy p u)
    (hsingle : ∀ i : ι, energy p (basis i) ≤ mass m (basis i))
    (indices : List ι) (q : ι → K) (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1)
    (hfin : ∀ j ∉ indices, binary (q j)) : 0 ≤ energy p q + loss m q := by
  induction indices generalizing q with
  | nil =>
    have hall : ∀ j, binary (q j) := fun j => hfin j (by simp)
    rw [binary_loss m q hall]
    have := hcut q hall
    grind
  | cons i xs ih =>
    have step (r : K) (hr : binary r) :
        0 ≤ energy p (translate q (basis i) (r-q i)) +
            loss m (translate q (basis i) (r-q i)) := by
      apply ih
      · intro j
        by_cases h : j=i
        · subst j
          simp [translate,basis]
          rcases hr with hh|hh <;> grind
        · simp [translate,basis,h]
          have := hq j
          grind
      · intro j hj
        by_cases h : j=i
        · subst j
          simp [translate,basis]
          unfold binary at *
          grind
        · simp [translate,basis,h]
          have hb := hfin j (by simp [h,hj])
          rw [show q j+(r-q i)*0=q j by grind]
          exact hb
    have h0 := step 0 (Or.inl rfl)
    rw [show (0:K)-q i = -q i by grind] at h0
    have h1 := step 1 (Or.inr rfl)
    have ht := hq i
    have hm : 0 ≤ 1-q i := by grind
    have hl := OrderedRing.mul_nonneg hm h0
    have hu := OrderedRing.mul_nonneg ht.1 h1
    have hd := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ht.1 hm)
      (show 0 ≤ mass m (basis i)-energy p (basis i) by have := hsingle i; grind)
    have he := round_energy p q (basis i) (q i)
    have hf := round_loss m q (basis i) (q i)
    grind

theorem promoted (e u v x c C R S r : K) (hx : 0 ≤ x) (hc : 0 ≤ C)
    (hr : 0 < r) (hr' : r < 1)
    (hdel : 0 ≤ (r*R+r*S)^2*(e+v)+(r*R+r*S)*(c-2*(r*R)*u)-(C-(r*R)^2)*x)
    (hbad : (R+S)^2*(e+v)+(R+S)*(c-2*R*u)-(C-R^2)*x < 0) :
    (R+S)^2*(e+v)-2*R*(R+S)*u+R^2*x < 0 := by
  rw [radial] at hdel
  have h1 := radial e u v x c C R S 1
  rw [show (1:K)*R=R by grind,show (1:K)*S=S by grind] at h1
  rw [h1] at hbad
  exact (MarkedTriangle.obstruction _ _ _ r (OrderedRing.mul_nonneg hc hx)
    hr hr' hdel hbad).1

theorem edge_count (m k : Nat) (h : k+2 ≤ m) :
    (m-k-1)+k < m ∧ (m-k-2)+(k+1) < m := by omega

end Promotion
