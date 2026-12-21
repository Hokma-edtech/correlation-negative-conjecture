import DirectPair

/-!
# Six exact certificates for a fixed eight-vertex background

The four-count inputs (n,A,B,u) are computed independently from forests
by DirectPairCheck.py. Here all six families are proved for arbitrary
homogeneous weights. The two cones used below are q ≤ p and p ≤ q.
-/
namespace EightVertices
open ForestMixture DirectPair

def base : Masses := ⟨132908384, 23178172, 19444652, 3373974⟩
def x : Masses := ⟨21230092, 2786508, 2262640, 271134⟩
def y : Masses := ⟨18832176, 2563040, 2262640, 271134⟩
def z : Masses := ⟨21456084, 2786508, 2500044, 271134⟩
def w : Masses := ⟨21568364, 2563040, 2500044, 271134⟩

def xy : Table := ⟨base,x,y,⟨2262640,271134,0,0⟩⟩
def xz : Table := ⟨base,x,z,⟨2786508,0,271134,0⟩⟩
def xw : Table := ⟨base,x,w,⟨3428934,271134,271134,0⟩⟩
def yz : Table := ⟨base,y,z,⟨3038190,271134,271134,0⟩⟩
def yw : Table := ⟨base,y,w,⟨2563040,0,271134,0⟩⟩
def zw : Table := ⟨base,z,w,⟨2500044,271134,0,0⟩⟩

private theorem cones (T : Table)
    (ha : 0 ≤ T.a.delta ∧ 0 ≤ T.b.delta ∧ T.a.Mixed T.b)
    (hc : 0 ≤ T.c.delta ∧ 0 ≤ T.d.delta ∧ T.c.Mixed T.d)
    (h₁ : ∀ p q : Int, 0 ≤ p → 0 ≤ q →
        Disc (T.low (q+p) q) (T.mid (q+p) q) (T.high (q+p) q))
    (h₂ : ∀ p q : Int, 0 ≤ p → 0 ≤ q →
        Disc (T.low p (p+q)) (T.mid p (p+q)) (T.high p (p+q))) :
    T.Test := by
  refine ⟨ha,hc,?_⟩
  intro p q hb
  have hd : Disc (T.low p q) (T.mid p q) (T.high p q) := by
    by_cases h : q ≤ p
    · have := h₁ ((p : Int)-q) q (by omega) (by omega)
      rwa [show (q : Int)+(p-q)=p by omega] at this
    · have := h₂ p ((q : Int)-p) (by omega) (by omega)
      rwa [show (p : Int)+(q-p)=q by omega] at this
  exact hd.resolve_left (by omega)


private theorem via (T : Table) (a b c d e f g h k : Int)
    (ha : 0 ≤ T.a.delta ∧ 0 ≤ T.b.delta ∧ T.a.Mixed T.b)
    (hc : 0 ≤ T.c.delta ∧ 0 ≤ T.d.delta ∧ T.c.Mixed T.d)
    (hv : T.a.delta = a ∧ T.a.middle T.b = b ∧ T.b.delta = c ∧
           T.a.middle T.c = d ∧ T.a.middle T.d + T.b.middle T.c = e ∧
           T.b.middle T.d = f ∧ T.c.delta = g ∧ T.c.middle T.d = h ∧ T.d.delta = k)
    (h₁ : ∀ p q : Int, 0 ≤ p → 0 ≤ q →
      Disc (form a b c (q+p) q) (form d e f (q+p) q) (form g h k (q+p) q))
    (h₂ : ∀ p q : Int, 0 ≤ p → 0 ≤ q →
      Disc (form a b c p (p+q)) (form d e f p (p+q)) (form g h k p (p+q))) :
    T.Test := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hv
  exact cones T ha hc h₁ h₂


private theorem quad (p q a b c : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) :
    0 ≤ a*(p*p) + b*(p*q) + c*(q*q) := by
  obtain ⟨ha,hb,hc⟩ := h
  exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg ha (Int.mul_nonneg hp hp))
    (Int.mul_nonneg hb (Int.mul_nonneg hp hq))) (Int.mul_nonneg hc (Int.mul_nonneg hq hq))

private theorem quart (p q a b c d e : Int) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e) :
    0 ≤ (a*(p*p)+b*(p*q)+c*(q*q))*(p*p)+(d*(p*q)+e*(q*q))*(q*q) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  exact Int.add_nonneg (Int.mul_nonneg (quad p q a b c hp hq ⟨ha,hb,hc⟩) (Int.mul_nonneg hp hp))
    (Int.mul_nonneg (Int.add_nonneg (Int.mul_nonneg hd (Int.mul_nonneg hp hq))
       (Int.mul_nonneg he (Int.mul_nonneg hq hq))) (Int.mul_nonneg hq hq))

theorem test_xy : xy.Test := by
  apply via _ 2262056538128 (-1039222763768) 548664696792
    2706025981280 (-1120123941184) 0 693193618016 0 0
    (by unfold Masses.Mixed Disc; decide) (by unfold Masses.Mixed Disc; decide) (by decide)
  · intro p q hp hq
    left
    have h := quad p q 2706025981280 4291928021376 1585902040096 hp hq (by decide)
    unfold form
    exact Int.le_trans h (Int.le_of_eq (by grind only))
  · intro p q hp hq
    right
    have h := quart p q 2396880457330015142208512 3713930266779632708887552 266645821374015343096832
      0 0 hp hq (by decide)
    unfold form
    apply Int.sub_nonneg.mp
    exact Int.le_trans h (Int.le_of_eq (by grind only))

theorem test_xz : xz.Test := by
  apply via _ 2262056538128 (-1039222763768) 548664696792
    3700876849512 (-1419631631856) 0 1148918727096 0 0
    (by unfold Masses.Mixed Disc; decide) (by unfold Masses.Mixed Disc; decide) (by decide)
  · intro p q hp hq
    left
    have h := quad p q 3700876849512 5982122067168 2281245217656 hp hq (by decide)
    unfold form
    exact Int.le_trans h (Int.le_of_eq (by grind only))
  · intro p q hp hq
    right
    have h := quart p q 2937151331035492852804032 6744094922665515169276416 506130609996980224699392
      0 0 hp hq (by decide)
    unfold form
    apply Int.sub_nonneg.mp
    exact Int.le_trans h (Int.le_of_eq (by grind only))

theorem test_xw : xw.Test := by
  apply via _ 2262056538128 (-1039222763768) 548664696792
    (-1023210444344) 1148875461548 439295102676 559795968984 443073626100 73513645956
    (by unfold Masses.Mixed Disc; decide) (by unfold Masses.Mixed Disc; decide) (by decide)
  · intro p q hp hq
    right
    have h := quart p q 4018200913217179284097472 20105905910913002584435264 35839500544887450325753328
      27091503491801806538581824 7308065126449154838697920 hp hq (by decide)
    unfold form
    apply Int.sub_nonneg.mp
    exact Int.le_trans h (Int.le_of_eq (by grind only))
  · intro p q hp hq
    left
    have h := quad p q 564960119880 2027465666900 439295102676 hp hq (by decide)
    unfold form
    exact Int.le_trans h (Int.le_of_eq (by grind only))

theorem test_yz : yz.Test := by
  apply via _ 2262056538128 2706025981280 693193618016
    3700876849512 3094782843396 484649313660 1148918727096 609607382508 73513645956
    (by unfold Masses.Mixed Disc; decide) (by unfold Masses.Mixed Disc; decide) (by decide)
  · intro p q hp hq
    left
    have h := quad p q 3700876849512 10496536542420 7280309006568 hp hq (by decide)
    unfold form
    exact Int.le_trans h (Int.le_of_eq (by grind only))
  · intro p q hp hq
    left
    have h := quad p q 7280309006568 4064081470716 484649313660 hp hq (by decide)
    unfold form
    exact Int.le_trans h (Int.le_of_eq (by grind only))

theorem test_yw : yw.Test := by
  apply via _ 2262056538128 2706025981280 693193618016
    (-1023210444344) (-1110250246912) 0 559795968984 0 0
    (by unfold Masses.Mixed Disc; decide) (by unfold Masses.Mixed Disc; decide) (by decide)
  · intro p q hp hq
    right
    have h := quart p q 4018200913217179284097472 19860054101063058847136512 35790489185481109789751936
      28073619720641760174484224 8124983723006529947771328 hp hq (by decide)
    unfold form
    apply Int.sub_nonneg.mp
    exact Int.le_trans h (Int.le_of_eq (by grind only))
  · intro p q hp hq
    right
    have h := quart p q 8124983723006529947771328 4426315171384359616601088 319532361595008952927232
      0 0 hp hq (by decide)
    unfold form
    apply Int.sub_nonneg.mp
    exact Int.le_trans h (Int.le_of_eq (by grind only))

theorem test_zw : zw.Test := by
  apply via _ 2262056538128 3700876849512 1148918727096
    (-1023210444344) (-1454262483408) 0 559795968984 0 0
    (by unfold Masses.Mixed Disc; decide) (by unfold Masses.Mixed Disc; decide) (by decide)
  · intro p q hp hq
    right
    have h := quart p q 4018200913217179284097472 21383714297439392671644416 40499698330841375540615808
      32921057422233290202688256 9786872475614128049619392 hp hq (by decide)
    unfold form
    apply Int.sub_nonneg.mp
    exact Int.le_trans h (Int.le_of_eq (by grind only))
  · intro p q hp hq
    right
    have h := quart p q 9786872475614128049619392 6226432480223221995789312 457760917826273230267392
      0 0 hp hq (by decide)
    unfold form
    apply Int.sub_nonneg.mp
    exact Int.le_trans h (Int.le_of_eq (by grind only))


theorem all_six (T : Table) (h : T = xy ∨ T = xz ∨ T = xw ∨ T = yz ∨ T = yw ∨ T = zw)
    (p q r s : Nat) : 0 ≤ (T.value p q r s).delta := by
  have ht : T.Test := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact test_xy
    · exact test_xz
    · exact test_xw
    · exact test_yz
    · exact test_yw
    · exact test_zw
  exact T.iff_test.mpr ht p q r s

end EightVertices
