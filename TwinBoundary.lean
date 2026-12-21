import Std

/-!
After a local replacement both traversals use the original
vertex set as their ambient type. Removed vertices are absent from all
reduced regions. Inputs include harmonic extension, exterior locality
and the support bound for solutions with arbitrary boundary source.
-/
namespace TwinBoundary

variable {V F : Type} [Zero F]

structure Region (V : Type) where
  inside : V → Prop
  boundary : V → Prop

def Region.has (R : Region V) (x : V) := R.inside x ∨ R.boundary x

/-- Local conditions with original and reduced Laplacians L and M,
and common ground o. -/
structure Step (L M : (V → F) → V → F) (o : V) (R T : Region V) : Prop where
  ground : ¬ R.has o
  nesting : ∀ x, R.has x → T.inside x
  refill : ∀ u : V → F, ∃ v : V → F, (∀ x, ¬ R.inside x → v x = u x) ∧
    (∀ x, R.inside x → L v x = 0)
  locality : ∀ u v : V → F, (∀ x, ¬ R.inside x → v x = u x) →
    ∀ x, ¬ R.has x → L v x = M u x
  span : ∀ v, v o = 0 → (∀ x, ¬ R.boundary x → L v x = 0) →
    ∀ x, v x ≠ 0 → T.inside x

/-- Growth of the interior and boundary for the reduced traversal. -/
structure Growth (M : (V → F) → V → F) (o : V)
    (adj : V → V → Prop) (A B : Region V) : Prop where
  growth : ∀ x, B.inside x → A.has x ∨
    ∃ u, u o = 0 ∧ (∀ y, ¬ A.boundary y → M u y = 0) ∧ u x ≠ 0
  neighbour : ∀ y, B.boundary y → ∃ x, B.inside x ∧ adj x y

variable {L M : (V → F) → V → F} {o : V} {R T A B : Region V}
  {adj : V → V → Prop}

theorem localize (h : Step L M o R T) (u : V → F) (h0 : u o = 0)
    (hu : ∀ x, ¬ R.has x → M u x = 0) :
    ∀ x, u x ≠ 0 → T.inside x := by
  obtain ⟨v, hv, hil⟩ := h.refill u
  have hvo : v o = 0 := (hv o (fun ho => h.ground (Or.inl ho))).trans h0
  have hvL : ∀ x, ¬ R.boundary x → L v x = 0 := by
    intro x hx
    by_cases hi : R.inside x
    · exact hil x hi
    · have he : ¬ R.has x := fun a => a.elim hi hx
      exact (h.locality u v hv x he).trans (hu x he)
  intro x hx
  by_cases hxi : R.inside x
  · exact h.nesting x (Or.inl hxi)
  · exact h.span v hvo hvL x (by rw [hv x hxi]; exact hx)

theorem advance (h : Step L M o R T) (g : Growth M o adj A B)
    (hc : ∀ x y, T.inside x → adj x y → T.has y)
    (hsub : ∀ x, A.has x → R.has x) :
    ∀ x, B.has x → T.has x := by
  have hb : ∀ x, B.inside x → T.inside x := by
    intro x hx
    rcases g.growth x hx with ha | ⟨u, h0, hu, hu'⟩
    · exact h.nesting x (hsub x ha)
    · apply localize h u h0 _ x hu'
      intro y hy
      exact hu y (fun a => hy (hsub y (Or.inr a)))
  intro y hy
  rcases hy with hi | he
  · exact Or.inl (hb y hi)
  · obtain ⟨x,hx,hxy⟩ := g.neighbour y he
    exact hc x y (hb x hx) hxy

/-- Stopping cannot occur before the original order minus one.
The reduced f-voltage is zero on each old region before detection. -/
theorem order (k m : Nat) (old small : Nat → Region V)
    (L M : (V → F) → V → F) (o : V) (adj : V → V → Prop) (f : V → F)
    (start : ∀ x, (small 0).has x → (old 1).has x)
    (step : ∀ j, 1 ≤ j → j < k → Step L M o (old j) (old (j+1)))
    (grow : ∀ j, j < m → Growth M o adj (small j) (small (j+1)))
    (close : ∀ j, 2 ≤ j → j < k → ∀ x y, (old j).inside x → adj x y → (old j).has y)
    (flat : ∀ j, 1 ≤ j → j < k → ∀ x, (old j).has x → f x = 0)
    (stop : ∃ x y, (small m).boundary x ∧ (small m).boundary y ∧ f x ≠ f y) :
    k ≤ m+1 := by
  by_cases h : k ≤ m+1
  · exact h
  have sub : ∀ j, j ≤ m → ∀ x, (small j).has x → (old (j+1)).has x := by
    intro j
    induction j with
    | zero => exact fun _ => start
    | succ j ih =>
      intro hj
      exact advance (step (j+1) (by omega) (by omega)) (grow j (by omega))
        (close (j+2) (by omega) (by omega)) (ih (by omega))
  obtain ⟨x,y,hx,hy,hne⟩ := stop
  have he := flat (m+1) (by omega) (by omega)
  exact False.elim (hne ((he x (sub m (by omega) x (Or.inr hx))).trans
    (he y (sub m (by omega) y (Or.inr hy))).symm))

theorem excess (n k m : Nat) (hn : n ≤ 2*k+6) (ho : k ≤ m+1) :
    n-2 ≤ 2*m+6 := by omega

/-- Sizes of the two supports d≤f and the intervening boundaries b. -/
theorem cases_left (n k d f b : Nat)
    (hn : n = 2*k+6) (he : 8 ≤ n) (hd : 3 ≤ d) (hf : d ≤ f)
    (hb : 3*(k-1) ≤ b) (ht : 2 ≤ k → d+b+f ≤ n) :
    (n=8 ∧ k=1) ∨
    (n=10 ∧ k=2 ∧ d=3 ∧ ((f=3 ∧ n-d-f=4) ∨ (f=4 ∧ n-d-f=3))) ∨
    (n=12 ∧ k=3 ∧ d=3 ∧ f=3 ∧ b=6) := by omega

/-- In a minimum violation each end consumes at least seven
vertices including its first interface when the ends are disjoint. -/
theorem range (d k n : Nat) (hk : 3 ≤ k) (hn : n ≤ 2*k+d)
    (a b t : Nat) (ha : 7 ≤ a) (hb : 7 ≤ b)
    (ht : 3*(k-3) ≤ t) (hs : a+b+t ≤ n) :
    3*k+5 ≤ n ∧ k+5 ≤ d ∧ n+10 ≤ 3*d := by omega

theorem frontier (n k a b t : Nat) (hn : n = 2*k+6) (h : 8 ≤ n)
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hs : 2 ≤ k → a+b+t ≤ n)
    (ht : 2 ≤ k → 3 ≤ t) (hc : 2 ≤ k → a = 3 ∨ b = 3 → 4 ≤ t)
    (hl : 3 ≤ k → 3*k+5 ≤ n) (hh : k = 1 → 4 ≤ a ∧ 4 ≤ b) :
    (n=8 ∧ k=1 ∧ 4 ≤ a ∧ 4 ≤ b) ∨
    (n=10 ∧ k=2 ∧ a=3 ∧ b=3 ∧ t=4) := by omega

end TwinBoundary
