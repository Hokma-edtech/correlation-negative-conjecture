import TripleBridge

/-! The counts and probe identities for a single collection of exterior
forests. Separate collections can be used for deletion and contraction
of the opposite mark. -/
namespace TripleTable
open Lean.Grind TripleCount
variable {K : Type} [CommRing K]

structure Row (K : Type) where
  N : K
  M : K
  U : K
  D : K
  E : K
  X : K
  Y : K
  A : K
  B : K
  Q : K

def rows (r s : K) (L : List (K × List (TripleCount.Contact K))) :
    List (K × List (ShiftIdentity.Part K)) :=
  L.map fun a => (a.1, a.2.map (TripleBridge.merge r s))

def tab (r s p q h : K) (L : List (K × List (TripleCount.Contact K))) : Row K :=
  let v := rows r s L
  { N := mass (N r s p q) L
    M := ShiftIdentity.mass (ShiftIdentity.A 1 (p+q)) v
    U := ShiftIdentity.mass ShiftIdentity.T v
    D := ShiftIdentity.mass ShiftIdentity.D v
    E := ShiftIdentity.mass ShiftIdentity.E v
    X := mass (B r s p q Contact.x) L
    Y := ShiftIdentity.mass (ShiftIdentity.B 1 (p+q)) v
    A := ShiftIdentity.mass (ShiftIdentity.A (1+s) 0) v
    B := ShiftIdentity.mass (ShiftIdentity.A (1+s) h) v
    Q := ShiftIdentity.mass (ShiftIdentity.B (1+s) h) v }

theorem compatible (r s p q : K) (L : List (K × List (Contact K))) :
    let v := rows r s L
    ShiftIdentity.mass ShiftIdentity.T v = mass (U r s) L ∧
    ShiftIdentity.mass ShiftIdentity.D v = mass (D r s Contact.y) L ∧
    ShiftIdentity.mass ShiftIdentity.E v = mass (E r s) L ∧
    ShiftIdentity.mass (ShiftIdentity.A 1 (p+q)) v = mass (M r s p q) L ∧
    ShiftIdentity.mass (ShiftIdentity.B 1 (p+q)) v = mass (B r s p q Contact.y) L := by
  induction L with
  | nil => simp only [rows, List.map_nil, ShiftIdentity.mass, mass, and_self]
  | cons a L ih =>
    obtain ⟨w,l⟩ := a
    obtain ⟨_,a,b,c,d,e⟩ := TripleBridge.compatible r s p q l
    obtain ⟨u,v,x,y,z⟩ := ih
    unfold rows at *
    simp only [List.map_cons, ShiftIdentity.mass, mass, a,b,c,d,e,u,v,x,y,z,and_self]

theorem fixed_total (r s y : K) (L : List (K × List (Contact K)))
    (hy : ∀ a ∈ L, total Contact.y a.2 = y) :
    ∀ v ∈ rows r s L, ShiftIdentity.total v.2 = y := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  exact (TripleBridge.compatible r s 0 0 a.2).1.trans (hy a ha)

theorem linked (u h : K) (L : List (K × List (ShiftIdentity.Part K))) :
    ShiftIdentity.mass (ShiftIdentity.A u h) L =
      ShiftIdentity.mass (ShiftIdentity.A u 0) L + h*ShiftIdentity.mass ShiftIdentity.T L ∧
    ShiftIdentity.mass (ShiftIdentity.B u h) L =
      ShiftIdentity.mass (ShiftIdentity.B u 0) L + h*ShiftIdentity.mass ShiftIdentity.D L := by
  induction L with
  | nil => simp only [ShiftIdentity.mass]; grind only
  | cons a L ih =>
    obtain ⟨w,l⟩ := a
    obtain ⟨e,f⟩ := ShiftIdentity.add_link u h l
    simp only [ShiftIdentity.mass, e, f, ih.1, ih.2]
    grind only

theorem identities (r s p q h x y e : K) (L : List (K × List (TripleCount.Contact K)))
    (hx : ∀ a ∈ L, total (m r s) a.2 = x)
    (hy : ∀ a ∈ L, total Contact.y a.2 = y)
    (he : r*p-q=s*(p+q+y+e)) :
    let t := tab r s p q h L
    let k := (1+s)^2*(p+q)+(1+s)*s*y-s^2
    (1+r)^2*t.N + r*(1+r)*t.X + s*(1+s)*t.Y + (r^2*p+q+s^2*(1-e)^2)*t.U +
      2*s^2*(e-1)*t.D + s^2*t.E = TripleCount.multiplier r s p q x y e * t.M ∧
    t.A+k*t.U=(1+s)^2*t.M+s*(1+s)*(t.D-2*t.U) ∧
    t.B=t.A+h*t.U ∧
    (1+s)^2*t.Y-2*s*(1+s)*t.D+s*(1+s)*t.E=t.Q+(k-h)*t.D := by
  dsimp only [tab]
  obtain ⟨a,b,c,d,f⟩ := compatible r s p q L
  obtain ⟨u,v⟩ := ShiftIdentity.aggregate s (p+q) y (rows r s L) (fixed_total r s y L hy)
  obtain ⟨w,z⟩ := linked (1+s) h (rows r s L)
  have hk : ShiftIdentity.kappa s (p+q) y = (1+s)^2*(p+q)+(1+s)*s*y-s^2 := by
    unfold ShiftIdentity.kappa
    grind only
  rw [hk] at u v
  refine ⟨?_,?_,w,?_⟩
  · rw [a,b,c,d,f]
    exact TripleCount.aggregate r s p q x y e L hx hy he
  · rw [u, show (1+s)*s=s*(1+s) by grind only]
  · rw [v,z]
    grind only

end TripleTable
