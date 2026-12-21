import TripleCount
import ShiftIdentity

/-! Agreement of the three-centre and two-centre enumerations. -/
namespace TripleBridge
open Lean.Grind TripleCount
variable {K : Type} [CommRing K]

def merge (r s : K) (i : Contact K) : ShiftIdentity.Part K :=
  ⟨m r s i, i.y⟩

theorem compatible (r s p q : K) (l : List (Contact K)) :
    let v := l.map (merge r s)
    ShiftIdentity.total v = total Contact.y l ∧
    ShiftIdentity.T v = U r s l ∧
    ShiftIdentity.D v = D r s Contact.y l ∧
    ShiftIdentity.E v = E r s l ∧
    ShiftIdentity.A 1 (p+q) v = M r s p q l ∧
    ShiftIdentity.B 1 (p+q) v = B r s p q Contact.y l := by
  induction l with
  | nil =>
    simp only [List.map_nil, ShiftIdentity.total, ShiftIdentity.T, ShiftIdentity.D,
      ShiftIdentity.E, ShiftIdentity.A, ShiftIdentity.B, total, U, D, E, M, B]
    grind only
  | cons i l ih =>
    dsimp only at ih ⊢
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := ih
    simp only [List.map_cons, ShiftIdentity.total, ShiftIdentity.T, ShiftIdentity.D,
      ShiftIdentity.E, ShiftIdentity.A, ShiftIdentity.B, total, U, D, E, M, B,
      ha, hb, hc, hd, he, hf]
    unfold merge h
    grind only

theorem shift (r s p q : K) (l : List (Contact K)) :
    let v := l.map (merge r s)
    let k := ShiftIdentity.kappa s (p+q) (total Contact.y l)
    ShiftIdentity.A (1+s) 0 v + k*U r s l =
      (1+s)^2*M r s p q l + (1+s)*s*(D r s Contact.y l-2*U r s l) ∧
    (1+s)^2*B r s p q Contact.y l - 2*s*(1+s)*D r s Contact.y l + s*(1+s)*E r s l =
      ShiftIdentity.B (1+s) 0 v + k*D r s Contact.y l := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := compatible r s p q l
  have a := ShiftIdentity.shift s (p+q) (l.map (merge r s))
  have b := ShiftIdentity.shift_probe s (p+q) (l.map (merge r s))
  rw [ha, hb, hc, he] at a
  rw [ha, hc, hd, hf] at b
  exact ⟨a,b⟩

end TripleBridge
