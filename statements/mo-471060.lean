import Mathlib

namespace OMA.S_mo_471060
open FirstOrder FirstOrder.Language

abbrev Sig := FirstOrder.Language.{0,0}

structure Model (L : Sig) where
  D : Type
  inhabitedD : Nonempty D
  interp : L.Structure D

instance {L : Sig} (M : Model L) : L.Structure M.D := M.interp

-- n individual variables and a stack of bound relation variables by arity.
-- top reads the newest relation, pop weakens past it to read older ones.
inductive Form (L : Sig) : ℕ → List ℕ → Type
  | eq {n r} (a b : L.Term (Fin n)) : Form L n r
  | atom {n r k} (p : L.Relations k) (t : Fin k → L.Term (Fin n)) : Form L n r
  | top {n r k} (t : Fin k → L.Term (Fin n)) : Form L n (k :: r)
  | pop {n r} (k : ℕ) (p : Form L n r) : Form L n (k :: r)
  | neg {n r} (p : Form L n r) : Form L n r
  | disj {n r} (p q : Form L n r) : Form L n r
  | sub {n m r} (t : Fin m → L.Term (Fin n)) (p : Form L m r) : Form L n r
  | allI {n r} (p : Form L (n+1) r) : Form L n r
  | allR {n r} (k : ℕ) (p : Form L n (k :: r)) : Form L n r

def Env (D : Type) : List ℕ → Type
  | [] => Unit
  | k :: r => ((Fin k → D) → Prop) × Env D r

variable {L : Sig} {n m : ℕ} {r : List ℕ}

def sat (M : Model L) : {i : ℕ} → {s : List ℕ} →
    Form L i s → (Fin i → M.D) → Env M.D s → Prop
  | _, _, .eq a b, v, _ => a.realize v = b.realize v
  | _, _, .atom p t, v, _ => M.interp.RelMap p (fun j => (t j).realize v)
  | _, _, .top t, v, E => E.1 (fun j => (t j).realize v)
  | _, _, .pop _ p, v, E => sat M p v E.2
  | _, _, .neg p, v, E => ¬ sat M p v E
  | _, _, .disj p q, v, E => sat M p v E ∨ sat M q v E
  | _, _, .sub t p, v, E => sat M p (fun j => (t j).realize v) E
  | _, _, .allI p, v, E => ∀ a : M.D, sat M p (Fin.cons a v) E
  | _, _, .allR k p, v, E => ∀ P : (Fin k → M.D) → Prop, sat M p v (P, E)

def fo : {i : ℕ} → {s : List ℕ} → Form L i s → Prop
  | _, _, .eq _ _ | _, _, .atom _ _ => True
  | _, _, .neg p | _, _, .allI p | _, _, .sub _ p | _, _, .pop _ p => fo p
  | _, _, .disj p q => fo p ∧ fo q
  | _, _, .allR _ _ | _, _, .top _ => False

-- The two free blocks are ordered as in φ(x;y). Permutations are substitutions.
structure Test (L : Sig) where
  x : ℕ
  y : ℕ
  body : Form L (x+y) []

def Test.holds (p : Test L) (M : Model L) (u : Fin p.x → M.D) (a : Fin p.y → M.D) :=
  sat M p.body (Fin.append u a) ()

abbrev Frag (L : Sig) := Set (Test L)
def FOL (L : Sig) : Frag L := {p | fo p.body}

-- A strong language embedding identifies A with a substructure of B.
def Agree {A B : Model L} (e : L.Embedding A.D B.D) (p : Test L)
    (a : Fin p.y → A.D) : Prop :=
  ∀ u : Fin p.x → A.D, p.holds A u a ↔ p.holds B (e ∘ u) (e ∘ a)

def Weak (S : Frag L) {A B : Model L} (e : L.Embedding A.D B.D) : Prop :=
  ∀ p ∈ S, ∀ a : Fin p.y → A.D,
    (∃ v : Fin p.x → B.D, p.holds B v (e ∘ a)) → Agree (A := A) (B := B) e p a

def Strong (S : Frag L) {A B : Model L} (e : L.Embedding A.D B.D) : Prop :=
  ∀ p ∈ S, ∀ a : Fin p.y → A.D, Agree (A := A) (B := B) e p a

def Enforcing (S : Frag L) : Prop :=
  ∀ (A B : Model L) (e : L.Embedding A.D B.D),
    Weak (A := A) (B := B) (FOL L ∪ S) e ↔ Strong (A := A) (B := B) (FOL L ∪ S) e

def S0 (L : Sig) : Frag L := {p | Enforcing {p}}
def Sinfty (L : Sig) : Frag L := {p | ∃ S : Frag L, Enforcing S ∧ p ∈ S}

-- First-order closure of the generators inside full second-order logic.
inductive Gen (S : Frag L) : ∀ {i}, Form L i [] → Prop
  | base (p : Test L) (hp : p ∈ FOL L ∪ S) : Gen S p.body
  | neg {i} {p : Form L i []} : Gen S p → Gen S (.neg p)
  | disj {i} {p q : Form L i []} : Gen S p → Gen S q → Gen S (.disj p q)
  | sub {i j} (t : Fin j → L.Term (Fin i)) {p : Form L j []} :
      Gen S p → Gen S (.sub t p)
  | allI {i} {p : Form L (i+1) []} : Gen S p → Gen S (.allI p)

def Elementary (S : Frag L) (C : Set (Model L)) : Prop :=
  ∃ p : Form L 0 [], Gen S p ∧ ∀ M : Model L, M ∈ C ↔ sat M p Fin.elim0 ()

theorem main : ∀ (L : Sig) (C : Set (Model L)),
    Elementary (S0 L) C ↔ Elementary (Sinfty L) C := by sorry

end OMA.S_mo_471060
