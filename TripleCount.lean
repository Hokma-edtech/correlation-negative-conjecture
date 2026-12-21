import Std

/-!
# Enumeration with three centres and a marked pair

Each entry in the list describes one exterior tree. The five possible
partitions of the centres give the states N, M, AC, BC and U. The
initial values include the unmarked edges ac and bc with weights p,q.
The edge ab is absent in N and contracted in M.
-/
namespace TripleCount
open Lean.Grind
set_option maxHeartbeats 4000000

variable {K : Type} [CommRing K]

structure Contact (K : Type) where
  x : K
  y : K

def b (r s : K) (i : Contact K) := r*i.x+s*i.y
def m (r s : K) (i : Contact K) := i.x+b r s i
def h (r s : K) (i : Contact K) := 1+m r s i+i.y

def total (f : Contact K → K) : List (Contact K) → K
  | [] => 0
  | i :: l => f i+total f l

def U (r s : K) : List (Contact K) → K
  | [] => 1
  | i :: l => h r s i*U r s l

def M (r s p q : K) : List (Contact K) → K
  | [] => 1+p+q
  | i :: l => h r s i*M r s p q l + m r s i*i.y*U r s l

def AC (r s q : K) : List (Contact K) → K
  | [] => 1+q
  | i :: l => h r s i*AC r s q l + (i.x+i.y)*b r s i*U r s l

def BC (r s p : K) : List (Contact K) → K
  | [] => 1+p
  | i :: l => h r s i*BC r s p l + i.x*(b r s i+i.y)*U r s l

/-- A tree with two attachments identifies the corresponding pair.
Three attachments identify all three vertices. -/
def N (r s p q : K) : List (Contact K) → K
  | [] => (1+p)*(1+q)
  | i :: l => h r s i*N r s p q l + i.x*b r s i*M r s p q l +
      i.x*i.y*AC r s q l + b r s i*i.y*BC r s p l + i.x*b r s i*i.y*U r s l

/-- Derivative of U in the direction f added to the merged row. -/
def D (r s : K) (f : Contact K → K) : List (Contact K) → K
  | [] => 0
  | i :: l => h r s i*D r s f l + f i*U r s l

/-- Second derivative of U in the direction Y. -/
def E (r s : K) : List (Contact K) → K
  | [] => 0
  | i :: l => h r s i*E r s l + 2*i.y*D r s Contact.y l

/-- Derivative of M in the direction f added to the merged row. -/
def B (r s p q : K) (f : Contact K → K) : List (Contact K) → K
  | [] => 0
  | i :: l => h r s i*B r s p q f l + f i*M r s p q l +
      m r s i*i.y*D r s f l + f i*i.y*U r s l

def ca (r s p q x y : K) :=
  (1+r)^2*(1+q)+r*x+s*(1+r-s)*y-(r-s)^2*(1+p+q)

def cb (r s p q x y : K) :=
  (1+r)^2*(1+p)+r*x-s*(s+1+r)*y-(1+s)^2*(1+p+q)

theorem eliminate_ac (r s p q : K) (l : List (Contact K)) :
    (1+r)^2*AC r s q l =
    ca r s p q (total (m r s) l) (total Contact.y l)*U r s l -
    r*(1+r)*D r s Contact.x l - s*(1+2*r-s)*D r s Contact.y l +
    (r-s)^2*M r s p q l := by
  induction l with
  | nil => simp only [AC, ca, total, U, D, M]; grind only
  | cons i l ih =>
    simp only [AC, total, U, D, M]
    have := congrArg (fun t => h r s i*t) ih
    unfold ca h m b at *
    clear ih
    grind only

theorem eliminate_bc (r s p q : K) (l : List (Contact K)) :
    (1+r)^2*BC r s p l =
    cb r s p q (total (m r s) l) (total Contact.y l)*U r s l -
    r*(1+r)*D r s Contact.x l + s*(1+s)*D r s Contact.y l +
    (1+s)^2*M r s p q l := by
  induction l with
  | nil => simp only [BC, cb, total, U, D, M]; grind only
  | cons i l ih =>
    simp only [BC, total, U, D, M]
    have := congrArg (fun t => h r s i*t) ih
    unfold cb h m b at *
    clear ih
    grind only

def defect (r s p q y : K) := r*p-q-s*(p+q+y)

def factor (r s p q x y d : K) :=
  (1+r)^2+r*(x+p+q)+(r-1)*(s*(p+q)+d)-s^2*(p+q+y-1)-2*s*d

def correction (r s p q d u v w dx dy : K) :=
  r*(1+r)*dx+s*(1+s)*dy+(r^2*p+q+(s-d)^2)*u+2*s*(d-s)*v+s^2*w

theorem step (r s p q : K) (l : List (Contact K)) (i : Contact K) :
    (1+r)^2*N r s p q (i :: l) =
      h r s i*((1+r)^2*N r s p q l) + i.x*b r s i*(1+r)^2*M r s p q l +
      i.x*i.y*((1+r)^2*AC r s q l) + b r s i*i.y*((1+r)^2*BC r s p l) +
      i.x*b r s i*i.y*(1+r)^2*U r s l := by
  rw [N]
  grind only

theorem enumerate (r s p q : K) (l : List (Contact K)) :
    (1+r)^2*N r s p q l =
      factor r s p q (total (m r s) l) (total Contact.y l)
        (defect r s p q (total Contact.y l))*M r s p q l -
      correction r s p q (defect r s p q (total Contact.y l))
        (U r s l) (D r s Contact.y l) (E r s l)
        (B r s p q Contact.x l) (B r s p q Contact.y l) := by
  induction l with
  | nil =>
    simp only [N, M, total, U, D, E, B, factor, correction, defect]
    grind only
  | cons i l ih =>
    rw [step, ih, eliminate_ac r s p q l, eliminate_bc r s p q l]
    clear ih
    simp only [M, total, U, D, E, B]
    unfold ca cb factor correction defect h m b
    grind only

/-- The common multiplier only uses the two row totals and the fixed
activities. The parameter e is defined by rp-q = s(p+q+y+e). -/
def multiplier (r s p q x y e : K) :=
  (1+r)^2+r*(x+p+q)+(r-1)*s*(p+q+e)-s^2*(p+q+y-1+2*e)

theorem identity (r s p q x y e : K) (l : List (Contact K))
    (hx : total (m r s) l = x) (hy : total Contact.y l = y)
    (he : r*p-q=s*(p+q+y+e)) :
    (1+r)^2*N r s p q l + r*(1+r)*B r s p q Contact.x l +
    s*(1+s)*B r s p q Contact.y l + (r^2*p+q+s^2*(1-e)^2)*U r s l +
    2*s^2*(e-1)*D r s Contact.y l + s^2*E r s l =
    multiplier r s p q x y e * M r s p q l := by
  have hd : defect r s p q y = s*e := by unfold defect; rw [he]; grind only
  rw [enumerate, hx, hy, hd]
  unfold factor correction multiplier
  grind only

/-- A weighted list of exterior forests, with each forest represented
by the contact totals on its component trees. -/
def mass (f : List (Contact K) → K) : List (K × List (Contact K)) → K
  | [] => 0
  | (w,l) :: rest => w*f l+mass f rest

theorem aggregate (r s p q x y e : K) (L : List (K × List (Contact K)))
    (hx : ∀ a ∈ L, total (m r s) a.2 = x)
    (hy : ∀ a ∈ L, total Contact.y a.2 = y)
    (he : r*p-q=s*(p+q+y+e)) :
    (1+r)^2*mass (N r s p q) L +
      r*(1+r)*mass (B r s p q Contact.x) L + s*(1+s)*mass (B r s p q Contact.y) L +
      (r^2*p+q+s^2*(1-e)^2)*mass (U r s) L +
      2*s^2*(e-1)*mass (D r s Contact.y) L + s^2*mass (E r s) L =
      multiplier r s p q x y e * mass (M r s p q) L := by
  induction L with
  | nil => simp only [mass]; grind only
  | cons a L ih =>
    obtain ⟨w,l⟩ := a
    have hl := identity r s p q x y e l
      (hx _ List.mem_cons_self) (hy _ List.mem_cons_self) he
    have h₁ := congrArg (fun t => w*t) hl
    have h₂ := ih (fun a h => hx _ (List.mem_cons_of_mem _ h))
      (fun a h => hy _ (List.mem_cons_of_mem _ h))
    clear hl ih he
    simp only [mass]

    calc
      _ = w*((1+r)^2*N r s p q l + r*(1+r)*B r s p q Contact.x l +
          s*(1+s)*B r s p q Contact.y l + (r^2*p+q+s^2*(1-e)^2)*U r s l +
          2*s^2*(e-1)*D r s Contact.y l + s^2*E r s l) +
          ((1+r)^2*mass (N r s p q) L +
          r*(1+r)*mass (B r s p q Contact.x) L + s*(1+s)*mass (B r s p q Contact.y) L +
          (r^2*p+q+s^2*(1-e)^2)*mass (U r s) L +
          2*s^2*(e-1)*mass (D r s Contact.y) L + s^2*mass (E r s) L) := by
            clear h₁ h₂
            grind only
      _ = _ := by rw [h₁,h₂]; grind only

end TripleCount
