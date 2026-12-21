import Std

/-!
# The boundary Ward identity

This module takes the cofactor relation, its diagonal derivative and the
vanishing of a mixed derivative with a repeated index as hypotheses. It
checks the reduction from block indices to terminal indices for any
partition, including the mixed derivative term. The final lemma contracts
the numerator of the gradient of a quotient at zero fugacity.
-/
namespace BoundaryWard
open Lean.Grind Std
variable {R : Type} [CommRing R] {I B K : Type}

def total (xs : List I) (f : I → R) := (xs.map f).sum

def grid (xs : List I) (ys : List K) (f : I → K → R) :=
  total xs (fun x => total ys (f x))

private theorem add_sum (xs : List I) (f g : I → R) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]; grind only
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih]
    grind only

private theorem mul_sum (xs : List I) (r : R) (f : I → R) :
    total xs (fun x => r * f x) = r * total xs f := by
  induction xs with
  | nil => simp [total]; grind only
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [ih]
    grind only

private theorem sum_zero (xs : List I) (f : I → R) (h : ∀ x ∈ xs, f x = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hp := ih (fun y hy => h y (by simp [hy]))
    have hx := h x (by simp)
    simp only [total, List.map_cons, List.sum_cons] at *
    rw [hp, hx]
    grind only

private theorem swap (xs : List I) (ys : List K) (f : I → K → R) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change (0 : R) = total ys (fun _ => 0)
    exact (sum_zero ys _ (by simp)).symm
  | cons x xs ih =>
    change total ys (f x) + total xs (fun z => total ys (f z)) =
      total ys (fun y => f x y + total xs (fun z => f z y))
    rw [add_sum, ih]

private theorem swap_grid (xs : List I) (ys : List K) (f : I → K → K → R) :
    total xs (fun x => grid ys ys (f x)) =
      grid ys ys (fun y z => total xs (fun x => f x y z)) := by
  unfold grid
  rw [swap]
  exact congrArg (total ys) (funext fun y => swap xs ys (fun x z => f x y z))

private theorem grid_mul (xs : List I) (r : R) (f : I → I → R) :
    grid xs xs (fun x y => r * f x y) = r * grid xs xs f := by
  unfold grid
  simp only [mul_sum]

private theorem grid_add (xs : List I) (f g : I → I → R) :
    grid xs xs (fun x y => f x y + g x y) = grid xs xs f + grid xs xs g := by
  unfold grid
  simp only [add_sum]

variable [DecidableEq B]
def delta (i j : B) : R := if i = j then 1 else 0

private theorem select (bs : List B) (hn : bs.Nodup) (b : B) (hb : b ∈ bs)
    (f : B → R) : total bs (fun c => delta b c * f c) = f b := by
  induction bs with
  | nil => simp at hb
  | cons c bs ih =>
    have ⟨hc, hbs⟩ := List.nodup_cons.mp hn
    change delta b c * f c + total bs (fun d => delta b d * f d) = f b
    by_cases he : b = c
    · subst c
      have hz : total bs (fun d => delta b d * f d) = 0 := by
        apply sum_zero
        intro d hd
        have hd' : b ≠ d := by intro eq; exact hc (eq ▸ hd)
        simp only [delta, ite_eq_right hd']
        grind only
      rw [hz, delta, ite_eq_left rfl]
      grind only
    · rw [ih hbs ((List.mem_cons.mp hb).resolve_left he), delta, ite_eq_right he]
      grind only

/-- Block matrix tI + C X Cᵀ for the assignment π of terminals to blocks. -/
def blockMatrix (xs : List I) (π : I → B) (X : I → I → R) (t : R) (b c : B) :=
  t * delta b c + grid xs xs (fun j k => X j k * delta (π j) b * delta (π k) c)

theorem pullback (xs : List I) (bs : List B) (hn : bs.Nodup) (full : ∀ b, b ∈ bs)
    (π : I → B) (X : I → I → R) (t : R) (f : B → B → R) :
    grid bs bs (fun b c => blockMatrix xs π X t b c * f b c) =
      t * total bs (fun b => f b b) + grid xs xs (fun j k => X j k * f (π j) (π k)) := by
  have row (b : B) :
      total bs (fun c => blockMatrix xs π X t b c * f b c) =
        t * f b b + grid xs xs (fun j k => X j k * delta (π j) b * f b (π k)) := by
    have hc (c : B) :
        blockMatrix xs π X t b c * f b c = t * (delta b c * f b c) +
        grid xs xs (fun j k => (X j k * delta (π j) b) * (delta (π k) c * f b c)) := by
      have hh : grid xs xs (fun j k => (X j k * delta (π j) b) * (delta (π k) c * f b c)) =
          f b c * grid xs xs (fun j k => X j k * delta (π j) b * delta (π k) c) := by
        rw [← grid_mul]
        apply congrArg (grid xs xs)
        funext j k
        grind only
      rw [hh]
      unfold blockMatrix
      grind only
    simp only [hc, add_sum, mul_sum, swap_grid, select bs hn _ (full _)]
  change total bs _ = _
  simp only [row, add_sum, mul_sum, swap_grid]
  apply congrArg (fun z => t * total bs (fun b => f b b) + z)
  apply congrArg (grid xs xs)
  funext j k
  have hh (b : B) : X j k * delta (π j) b * f b (π k) =
      X j k * (delta (π j) b * f b (π k)) := by grind only
  simp only [hh, mul_sum, select bs hn _ (full _)]

/-- A row of M X 1 = P 1 − t diag M + t (∑ Xⱼₖ Dᵢₖ ∂ⱼⱼ P)ᵢ. -/
def Ward (xs : List I) (X : I → I → R) (t P d : R) (m : I → R)
    (n : I → I → R) : Prop :=
  grid xs xs (fun j k => X j k * m k) =
    P - t * d + t * grid xs xs (fun j k => X j k * n j k)

/-- M c = adj(Q)ₐ꜀ and N b c = Dₐ꜀ ∂ᵦᵦ det Q on block indices.
The three hypotheses are the usual cofactor identity, its derivative in
the diagonal entry Qᵦᵦ, and vanishing of a repeated-column derivative. -/
theorem block_ward (xs : List I) (bs : List B) (hn : bs.Nodup) (full : ∀ b, b ∈ bs)
    (π : I → B) (X : I → I → R) (t P : R) (i : I) (M : B → R) (N : B → B → R)
    (cofactor : ∀ b, total bs (fun c => blockMatrix xs π X t b c * M c) =
      delta (π i) b * P)
    (dcofactor : ∀ b, total bs (fun c => blockMatrix xs π X t b c * N b c) + M b =
      delta (π i) b * M b)
    (repeated : ∀ b, N b b = 0) :
    Ward xs X t P (M (π i)) (fun k => M (π k)) (fun j k => N (π j) (π k)) := by
  have h1 : grid bs bs (fun b c => blockMatrix xs π X t b c * M c) = P := by
    change total bs _ = _
    simp only [cofactor, select bs hn _ (full _)]
  have h2 : grid bs bs (fun b c => blockMatrix xs π X t b c * N b c) + total bs M =
      M (π i) := by
    unfold grid
    rw [← add_sum]
    simp only [dcofactor, select bs hn _ (full _)]
  rw [pullback xs bs hn full π X t (fun _ c => M c)] at h1
  rw [pullback xs bs hn full π X t N,
      sum_zero bs (fun b => N b b) (fun b _ => repeated b)] at h2
  unfold Ward
  grind only

theorem linear (xs : List I) (X : I → I → R) (t P Q d e a b : R)
    (m m' : I → R) (n n' : I → I → R)
    (hP : Ward xs X t P d m n) (hQ : Ward xs X t Q e m' n') :
    Ward xs X t (a*P+b*Q) (a*d+b*e) (fun k => a*m k+b*m' k)
      (fun j k => a*n j k+b*n' j k) := by
  have hm (j k : I) : X j k * (a*m k+b*m' k) =
      a * (X j k * m k) + b * (X j k * m' k) := by grind only
  have hh (j k : I) : X j k * (a*n j k+b*n' j k) =
      a * (X j k * n j k) + b * (X j k * n' j k) := by grind only
  unfold Ward at *
  simp only [hm, hh, grid_add, grid_mul, hP, hQ]
  grind only

theorem zero_fugacity (xs : List I) (X : I → I → R) (P d : R) (m : I → R)
    (n : I → I → R) (hP : Ward xs X 0 P d m n) :
    grid xs xs (fun j k => X j k * m k) = P := by
  unfold Ward at hP
  grind only

/-- The numerator P ∇A − A ∇P annihilates X 1, row by row. -/
theorem quotient (xs : List I) (X : I → I → R) (A P d e : R)
    (m m' : I → R) (n n' : I → I → R)
    (hA : Ward xs X 0 A d m n) (hP : Ward xs X 0 P e m' n') :
    grid xs xs (fun j k => X j k * (P*m k - A*m' k)) = 0 := by
  have h := zero_fugacity xs X _ _ _ _ (linear xs X 0 A P d e P (-A) m m' n n' hA hP)
  have hh (k : I) : P*m k - A*m' k = P*m k + (-A)*m' k := by grind only
  simp only [hh, h]
  grind only

end BoundaryWard
