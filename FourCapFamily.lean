import FourCap

/-! The two-variable extension in Proposition 10.9.
Each row lists coefficients of ascending powers of λ. Successive rows
correspond to ascending powers of u = w - 2. Both tables include w - 1. -/
namespace FourCapFamily

abbrev Table := List FourCap.Poly
def add : Table → Table → Table
  | [], b => b
  | a, [] => a
  | x::a, y::b => FourCap.add x y :: add a b

def neg (p : Table) := p.map FourCap.neg
def sub (p q : Table) := add p (neg q)
def mul : Table → Table → Table
  | [], _ => []
  | x::a, b => add (b.map (FourCap.mul x)) ([] :: mul a b)

def positive (p : Table) (count : Nat) := FourCap.positive p.flatten count

def n : Table :=
   [ [1, 41, 522, 2704, 5408],
    [1, 41, 522, 2704, 5408],
    [0, 2, 70, 520, 1352] ]
def x : Table :=
   [ [0, 0, 68, 1200, 7336, 17472],
    [0, 0, 68, 1200, 7336, 17472],
    [0, 0, 0, 144, 1320, 4368] ]
def y : Table :=
   [ [0, 0, 55, 1187, 7934, 20176],
    [0, 0, 59, 1327, 8974, 22880],
    [0, 0, 5, 319, 2620, 7748],
    [0, 0, 1, 35, 260, 676] ]
def z : Table :=
   [ [0, 0, 16, 384, 2936, 7488],
    [0, 0, 16, 384, 2936, 7488],
    [0, 0, 0, 40, 536, 1872] ]
def r : Table :=
   [ [0, 0, 0, 204, 5008, 39224, 117312],
    [0, 0, 0, 204, 5376, 42936, 129792],
    [0, 0, 0, 0, 1036, 11024, 41808],
    [0, 0, 0, 0, 92, 928, 3120] ]
def m : Table :=
   [ [1, 41, 450, 1456],
    [1, 41, 450, 1456],
    [0, 2, 70, 364] ]
def X : Table :=
   [ [0, 0, 80, 1232, 4704],
    [0, 0, 80, 1232, 4704],
    [0, 0, 0, 168, 1176] ]
def Y : Table :=
   [ [0, 0, 64, 1252, 5432],
    [0, 0, 68, 1392, 6160],
    [0, 0, 5, 343, 2086],
    [0, 0, 1, 35, 182] ]
def Z : Table :=
   [ [0, 0, 16, 376, 2016],
    [0, 0, 16, 376, 2016],
    [0, 0, 0, 40, 504] ]
def R : Table :=
   [ [0, 0, 0, 240, 5824, 31584],
    [0, 0, 0, 240, 6240, 34944],
    [0, 0, 0, 0, 1192, 11256],
    [0, 0, 0, 0, 104, 840] ]
def a := sub (mul n X) (mul x m)
def b := sub (mul n Y) (mul y m)
def c := sub (mul n Z) (mul z m)
def d := sub (mul n R) (mul r m)
def e := sub (mul x Y) (mul y X)
def f := sub (mul x Z) (mul z X)
def g := sub (mul x R) (mul r X)

def Q := add (mul a b) (mul (add a b) c)
def N := add (mul a (add d c)) (add (mul e (add a c)) (mul f (add a b)))
def E := add (mul a g) (mul e f)
def T := add (mul a N) (mul (add a b) E)
def L := add (mul x (add b c)) (mul y c)



set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem rates : positive a 27 ∧ positive b 27 ∧
    positive (neg e) 29 ∧ positive (neg f) 22 ∧
    positive (add a c) 27 ∧ positive (add b c) 27 := by decide +kernel

def adj : Table := [[], [], [], [], [0,0,0,0,0,64,-256,9984]]

theorem remainder_c : positive (sub (neg c) adj) 19 := by decide +kernel

theorem quadratic : positive Q 89 ∧ positive N 89 := by decide +kernel

theorem comparison : positive T 200 := by decide +kernel

open Lean.Grind Std
theorem adjacent {K : Type} [CommRing K] (t : K) :
    64*t^5 - 256*t^6 + 9984*t^7 = 64*t^5*((1-2*t)^2+152*t^2) := by
  grind only

/-- The opposite side in the last example. Coordinates are the discrete
state, the pairs 13,23,12, then the connected state. -/
structure States where
  d : Table
  p : Table
  q : Table
  r : Table
  h : Table

def other : States :=
  ⟨[[1,35,260,676]], [[0,0,72,660,2184]], [[0,0,72,660,2184]],
   [[0,0,20,268,936]], [[0,0,0,288,3192,13104]]⟩

def otherMark : States :=
  ⟨[[1,35,182]], [[0,0,84,588]], [[0,0,84,588]], [[0,0,20,252]],
   [[0,0,0,336,3528]]⟩

def join (s t : States) : Table :=
  add (mul s.d (add t.d (add t.p (add t.q (add t.r t.h)))))
  (add (mul s.p (add t.d (add t.q t.r)))
  (add (mul s.q (add t.d (add t.p t.r)))
  (add (mul s.r (add t.d (add t.p t.q))) (mul s.h t.d))))

def delta : Table :=
  let left : States := ⟨n,x,y,z,r⟩
  let marked : States := ⟨m,X,Y,Z,R⟩
  sub (mul (join marked other) (join left otherMark))
      (mul (join left other) (join marked otherMark))

def leading : List Int := [1827668643840,3732464885760,2900567734272,1037640314880,
                157750624512,6096849408,112529664]

theorem degree : delta.all (fun p => (p.drop 15).all (· == 0)) ∧
    FourCap.positive (FourCap.sub (delta.map (fun p => p[14]?.getD 0)) leading) 0 := by
  decide +kernel

end FourCapFamily
