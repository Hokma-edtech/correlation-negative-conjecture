import FourCapFamily

/-! Coefficient certificates for the shifted comparison. Rows index u,
columns index λ. The common rational scale 2(2+u) is followed by
integer clearing factors 3670016 for U and 114688 for V. -/
namespace ShiftTables
open FourCapFamily

def n : Table := [[14680064, 159809536, 324728832, 156836832, 16979328], [7340032, 86900736, 234640384, 117225472, 10653696], [0, 3670016, 37830656, 21340160, 1671168]]
def x : Table := [[0, 0, 229376, 6842368, 4409664, 665856], [0, 0, 344064, 5785600, 3439856, 375360], [0, 0, 114688, 1182208, 666880, 52224]]
def y : Table := [[0, 0, 58720256, 144593920, 73125024, 8323200], [0, 0, 29360128, 104726528, 54802944, 5137536], [0, 0, 0, 16908288, 10039296, 792576]]
def z : Table := [[0, 0, 28672, 587968, 782986, 263568], [0, 0, 14336, 307648, 525184, 193664], [0, 0, 0, 7168, 73216, 34816]]
def r : Table := [[0, 0, 0, 0, 3400800, 2439594, 465936], [0, 0, 0, 0, 2757280, 1863301, 281224], [0, 0, 0, 0, 528608, 349040, 42368]]
def m : Table := [[458752, 4994048, 10025920, 1331712], [229376, 2715648, 7156896, 750720], [0, 114688, 1124864, 104448]]
def X : Table := [[0, 0, 14336, 281216, 52224], [0, 0, 14336, 210912, 26112], [0, 0, 3584, 35152, 3264]]
def Y : Table := [[0, 0, 1835008, 4658496, 652800], [0, 0, 917504, 3343008, 361344], [0, 0, 0, 528384, 49536]]
def Z : Table := [[0, 0, 896, 18416, 20672], [0, 0, 448, 9614, 13872], [0, 0, 0, 224, 2176]]
def R : Table := [[0, 0, 0, 0, 139376, 36544], [0, 0, 0, 0, 102726, 19728], [0, 0, 0, 0, 16519, 2648]]

def a := sub (mul n X) (mul x m)
def b := sub (mul n Y) (mul y m)
def c := sub (mul n Z) (mul z m)
def d := sub (mul n R) (mul r m)
def e := sub (mul x Y) (mul y X)
def f := sub (mul x Z) (mul z X)
def g := sub (mul x R) (mul r X)
def q := add (mul a b) (mul (add a b) c)
def N := add (mul a (add d c)) (add (mul e (add a c)) (mul f (add a b)))
def T := add (mul a N) (mul (add a b) (add (mul a g) (mul e f)))

def F := add (add a b) (add c d)
def L := add (add n r) (add x (add y z))
def A1 := add n (add y z)
def A2 := add n (add z x)
def A3 := add n (add x y)
def B1 := add b c
def B2 := add c a
def B3 := add a b

def mix (X Y Z U : Table) := sub (mul X Y) (mul Z U)

def I1 := mix F (add n x) a L
def C1 := mix F A1 B1 L
def J11 := add (mix B1 (add n x) a A1) (mul n F)
def J21 := mix B2 (add n x) a A2
def M21 := add (mix B2 A1 B1 A2) (mul n F)
def J31 := mix B3 (add n x) a A3
def M31 := add (mix B3 A1 B1 A3) (mul n F)
def I2 := mix F (add n y) b L
def C2 := mix F A2 B2 L
def J12 := mix B1 (add n y) b A1
def M12 := add (mix B1 A2 B2 A1) (mul n F)
def J22 := add (mix B2 (add n y) b A2) (mul n F)
def J32 := mix B3 (add n y) b A3
def M32 := add (mix B3 A2 B2 A3) (mul n F)
def I3 := mix F (add n z) c L
def C3 := mix F A3 B3 L
def J13 := mix B1 (add n z) c A1
def M13 := add (mix B1 A3 B3 A1) (mul n F)
def J23 := mix B2 (add n z) c A2
def M23 := add (mix B2 A3 B3 A2) (mul n F)
def J33 := add (mix B3 (add n z) c A3) (mul n F)

def clear (num den : FourCap.Poly) : Nat → FourCap.Poly → FourCap.Poly × FourCap.Poly
  | 0, p => ([p.headD 0],[1])
  | k+1, p =>
    let (s,h) := clear num den k p.tail
    let g := FourCap.mul den h
    (FourCap.add (g.map (fun i => p.headD 0 * i)) (FourCap.mul num s),g)

def degree (p : Table) : Nat :=
  (p.map (fun l => (l.reverse.dropWhile (· == 0)).length)).foldl max 0 - 1

def transform (p : Table) (num den : FourCap.Poly) : Table :=
  p.map (fun l => (clear num den (degree p) l).1)

def upper (p : Table) (count : Nat) : Bool :=
  let a := transform p [2,1] [1]
  positive a count && decide ((a.headD []).headD 0 > 0)

def lower (p : Table) (count : Nat) : Bool :=
  let a := transform p [0,2] [1,1]
  positive a count && (a.headD []).any (· > 0)

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

theorem upperSigns :
    upper a 32 ∧
    upper b 32 ∧
    upper (neg c) 32 ∧
    upper (neg e) 36 ∧
    upper (neg f) 36 ∧
    upper (add a c) 32 ∧
    upper (add b c) 32 ∧
    upper q 104 ∧
    upper N 111 ∧
    upper T 239 := by decide +kernel

theorem lowerForm :
    lower q 66 := by decide +kernel

theorem lower1 :
    lower B1 19 ∧
    lower (sub F B1) 26 ∧
    lower I1 63 ∧
    lower C1 68 ∧
    lower (sub (add M21 M31) (mul n B1)) 62 ∧
    lower J11 57 ∧
    lower M21 62 ∧
    lower (sub (mul (mul n C2) q) (mul B3 (mul J21 J21))) 320 ∧
    lower (sub M12 (add J21 J21)) 57 ∧
    lower (sub J11 J21) 57 ∧
    lower M31 62 ∧
    lower J31 57 := by decide +kernel

theorem lower2 :
    lower B2 22 ∧
    lower (sub F B2) 23 ∧
    lower I2 68 ∧
    lower C2 63 ∧
    lower (sub (add M32 M12) (mul n B2)) 57 ∧
    lower M12 57 ∧
    lower (sub (mul (mul n C1) q) (mul B3 (mul J12 J12))) 332 ∧
    lower (sub M21 (add J12 J12)) 62 ∧
    lower (sub J22 J12) 62 ∧
    lower J22 62 ∧
    lower M32 62 ∧
    lower J32 62 := by decide +kernel

theorem lower3 :
    lower B3 22 ∧
    lower (sub F B3) 21 ∧
    lower I3 68 ∧
    lower C3 60 ∧
    lower (sub (add M13 M23) (mul n B3)) 53 ∧
    lower M13 57 ∧
    lower J13 57 ∧
    lower M23 62 ∧
    lower J23 62 ∧
    lower J33 62 := by decide +kernel

end ShiftTables
