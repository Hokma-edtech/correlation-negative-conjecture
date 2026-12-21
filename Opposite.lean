import DirectPair

/-!
# An obstruction to monotone elimination of opposite direct edges

The graph is written after suppressing three two-edge paths and
dividing out their common factors. The shift raises the one-block
mass only. The shifted counts have no assumed graphical realization.
-/
namespace Opposite
open ForestReduction ForestMixture DirectPair

def background : List (Step Nat) :=
  [⟨0,4,1,3⟩, ⟨1,4,1,3⟩, ⟨2,5,1,3⟩, ⟨3,5,1,3⟩, ⟨4,5,1,1⟩,
   ⟨0,2,1,11⟩, ⟨1,3,1,11⟩, ⟨1,2,1,1106⟩]
def actual (i j k l : Nat) := pair ⟨0,1,1⟩ ⟨2,3,1⟩ background id i j k l

def base : Masses := ⟨12438396,933474,933474,70034⟩
def x : Masses := ⟨925236,834,69406,62⟩
def y : Masses := ⟨1767542,69406,69406,62⟩
def z : Masses := ⟨11214,834,834,62⟩
def w : Masses := ⟨925236,69406,834,62⟩

def yx : Table := ⟨base,y,x,⟨69406,62,0,0⟩⟩
def zx : Table := ⟨base,z,x,⟨834,0,62,0⟩⟩
def xw : Table := ⟨base,x,w,⟨68796,62,62,0⟩⟩
def yz : Table := ⟨base,y,z,⟨1588,62,62,0⟩⟩
def yw : Table := ⟨base,y,w,⟨69406,0,62,0⟩⟩
def zw : Table := ⟨base,z,w,⟨834,62,0,0⟩⟩

set_option maxHeartbeats 5000000 in
theorem counts : actual 0 3 0 2 = yx ∧ actual 1 2 0 2 = zx ∧
    actual 0 2 1 3 = xw ∧ actual 0 3 1 2 = yz ∧
    actual 0 3 1 3 = yw ∧ actual 1 2 1 3 = zw := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Adding to the connected mass modifies only the unforced total. -/
def shift (T : Table) : Table :=
  { T with a := { T.a with n := T.a.n + 3724 } }

theorem correction (T : Table) (p q r s : Nat) :
    ((shift T).value p q r s).delta = (T.value p q r s).delta -
      3724*(p : Int)*r*(T.value p q r s).u := by
  unfold Masses.delta Table.value shift Masses.mix
  simp only [Int.natCast_mul, Int.natCast_add]
  grind only

private theorem via (T : Table) (a b c d e f g h k : Int)
    (ha : 0 ≤ T.a.delta ∧ 0 ≤ T.b.delta ∧ T.a.Mixed T.b)
    (hc : 0 ≤ T.c.delta ∧ 0 ≤ T.d.delta ∧ T.c.Mixed T.d)
    (hv : T.a.delta = a ∧ T.a.middle T.b = b ∧ T.b.delta = c ∧
           T.a.middle T.c = d ∧ T.a.middle T.d + T.b.middle T.c = e ∧
           T.b.middle T.d = f ∧ T.c.delta = g ∧ T.c.middle T.d = h ∧ T.d.delta = k)
    (h₁ : ∀ p q : Int, 0 ≤ p → 0 ≤ q →
      Disc (form a b c p q) (form d e f p q) (form g h k p q)) :
    T.Test := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hv
  exact ⟨ha,hc,fun p q hn => (h₁ p q (by omega) (by omega)).resolve_left (by unfold Table.mid at hn; omega)⟩

private theorem quad (p q a b c : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) :
    0 ≤ form a b c p q := by
  obtain ⟨ha,hb,hc⟩ := h
  exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg ha hp) hp)
    (Int.mul_nonneg (Int.mul_nonneg hb hp) hq)) (Int.mul_nonneg (Int.mul_nonneg hc hq) hq)

private theorem test_y (T : Table) (ht : T = yx ∨ T = yw) : (shift T).Test := by
  apply via _ 2276596 5017945020 4707605232
    (-2175704) (-94779212) 0 519972 0 0
    (by rcases ht with rfl|rfl <;> unfold Masses.Mixed Disc <;> decide)
    (by rcases ht with rfl|rfl <;> unfold Masses.Mixed Disc <;> decide)
    (by rcases ht with rfl|rfl <;> decide)
  intro p q hp hq
  right
  apply Int.sub_nonneg.mp
  have h := Int.mul_nonneg (Int.mul_nonneg hp hp)
    (quad p q 1376805632 10024340610427264 808192603433072 hp hq (by decide))
  unfold form at h ⊢
  exact Int.le_trans h (Int.le_of_eq (by grind only))

private theorem test_z (T : Table) (ht : T = zx ∨ T = zw) : (shift T).Test := by
  apply via _ 2276596 261916 288
    (-2175704) (-12708) 0 519972 0 0
    (by rcases ht with rfl|rfl <;> unfold Masses.Mixed Disc <;> decide)
    (by rcases ht with rfl|rfl <;> unfold Masses.Mixed Disc <;> decide)
    (by rcases ht with rfl|rfl <;> decide)
  intro p q hp hq
  right
  apply Int.sub_nonneg.mp
  have h := Int.mul_nonneg (Int.mul_nonneg hp hp)
    (quad p q 1376805632 489458252544 437514480 hp hq (by decide))
  unfold form at h ⊢
  exact Int.le_trans h (Int.le_of_eq (by grind only))

private theorem test_yz : (shift yz).Test := by
  apply via _ 2276596 5017945020 4707605232
    261916 10023120 8507888 288 4960 3844
    (by unfold Masses.Mixed Disc; decide) (by unfold Masses.Mixed Disc; decide) (by decide)
  intro p q hp hq
  exact Or.inl (quad p q _ _ _ hp hq (by decide))

theorem five (T : Table)
    (ht : (T = yx ∨ T = yw) ∨ (T = zx ∨ T = zw) ∨ T = yz) (p q r s : Nat) :
    0 ≤ ((shift T).value p q r s).delta := by
  apply (shift T).iff_test.mpr
  rcases ht with hy | hz | rfl
  · exact test_y T hy
  · exact test_z T hz
  · exact test_yz

theorem bound (T : Table)
    (ht : (T = yx ∨ T = yw) ∨ (T = zx ∨ T = zw) ∨ T = yz) (p q r s : Nat) :
    3724*(p : Int)*r*(T.value p q r s).u ≤ (T.value p q r s).delta := by
  apply Int.sub_nonneg.mp
  rw [← correction]
  exact five T ht p q r s

theorem witness :
    ((shift xw).value 1 1 1 1).delta = -1128 ∧
    (xw.value 1 1 1 1).u = 70158 ∧
    (xw.value 1 1 1 1).delta = 3724*70158-1128 := by decide

end Opposite
