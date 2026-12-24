import Mathlib

namespace OMA.S_mo_81327

/- Pure groups in additive notation, without commutativity.
A is the assignment space and V the variable projections. The inductive
predicates give word and formula denotations. Bind adds a fresh variable. -/
variable {H A : Type} [AddGroup H]

namespace MO81
def Bind (V : Set (A → H)) : Set (H × A → H) :=
  insert Prod.fst ((fun v : A → H => fun z : H × A => v z.2) '' V)

inductive Word (V : Set (A → H)) : (A → H) → Prop
  | var {v} : v ∈ V → Word V v
  | zero : Word V (fun _ => 0)
  | add {t u} : Word V t → Word V u → Word V (fun a => t a + u a)
  | neg {t} : Word V t → Word V (fun a => -t a)

inductive Form : {B : Type} → Set (B → H) → (B → Prop) → Prop
  | atom {B : Type} {V : Set (B → H)} {t} : Word V t → Form V (fun a => t a = 0)
  | neg {B : Type} {V : Set (B → H)} {P} : Form V P → Form V (fun a => ¬ P a)
  | conj {B : Type} {V : Set (B → H)} {P Q} :
      Form V P → Form V Q → Form V (fun a => P a ∧ Q a)
  | ex {B : Type} {V : Set (B → H)} {P} :
      Form (Bind V) P → Form V (fun a => ∃ x : H, P (x,a))

def Unary (P : H → Prop) := Form ({id} : Set (H → H)) P
def Binary (R : H → H → Prop) :=
  Form (Bind ({id} : Set (H → H))) (fun z => R z.1 z.2)

def Sparse {X Y : Type} (R : X → Y → Prop) (k : ℕ) {N : ℕ} (b : Fin N → Y) : Prop :=
  ∀ x : X, ∀ s : Finset (Fin N), (∀ i ∈ s, R x (b i)) → s.card ≤ k

def TreePattern {Y : Type} (R : H → Y → Prop) (k : ℕ) :
    List ℕ → Set H → Prop
  | [], s => s.Nonempty
  | N :: ns, s => ∃ b : Fin N → Y, Sparse R k b ∧
      ∀ i, TreePattern R k ns {x | x ∈ s ∧ R x (b i)}

/-- No tree property in the equivalent singleton object-variable form
(TP implies TP1 or TP2, both witnessed in one variable).
Compactness allows finite heights and branching numbers. -/
def SimpleTheory (H : Type) [AddGroup H] : Prop :=
  ∀ (d : ℕ) (R : H → (Fin d → H) → Prop),
    Form (Bind (Set.range (fun i : Fin d => fun y : Fin d → H => y i)))
      (fun z => R z.1 z.2) →
    ∀ k, ∃ ns, ¬ TreePattern R k ns Set.univ

/-- For each k a finite fragment of tp(b) bounds the length of
(k+1)-inconsistent families. Otherwise compactness and Ramsey yield
an indiscernible dividing sequence starting at b. -/
def Nondiv (R : H → H → Prop) (b : H) : Prop :=
  ∀ k, ∃ P : H → Prop, Unary P ∧ P b ∧
    ∃ N : ℕ, ∀ c : Fin N → H, (∀ i, P (c i)) → ¬ Sparse R k c

def Independent (a b : H) : Prop :=
  ∀ R, Binary R → R a b → Nondiv R b

/-- Forking genericity in simple groups. Every left translate of every
formula in the type does not divide over the empty set. Include translating
types omitted in H via compactness. A common limiting parameter type
is tested by agreement on arbitrary finite lists of formulas. -/
def GenericElt (a : H) : Prop :=
  ∀ P, Unary P → P a → ∀ k : ℕ,
    ∃ D : Finset (H → Prop), (∀ Q ∈ D, Unary Q) ∧
    ∃ N : ℕ, ∀ c : Fin N → H,
      (∀ i j, ∀ Q ∈ D, Q (c i) ↔ Q (c j)) →
      ¬ Sparse (fun x y => P (-y + x)) k c

def SmallSet (n : ℕ) (P : H → Prop) := {x | P x}.Finite ∧ {x | P x}.ncard ≤ n

def aclEmpty (H : Type) [AddGroup H] (n : ℕ) : Set H :=
  {x | ∃ P, Unary P ∧ P x ∧ SmallSet n P}

def aclOne (n : ℕ) (a : H) : Set H :=
  {x | ∃ R, Binary R ∧ R x a ∧ SmallSet n (fun z => R z a)}

def PairGen (a b : H) := GenericElt a ∧ GenericElt b ∧ Independent a b

def QuestionOne : Prop :=
  ∀ (H : Type) [AddGroup H], SimpleTheory H → ∀ (n : ℕ) (a b : H),
    PairGen a b → aclOne n a ∩ aclOne n b = aclEmpty H n

/- Index the uniform bound by complete theory using closed group sentences. -/
inductive TermG (n : ℕ)
  | var : Fin n → TermG n
  | zero
  | add : TermG n → TermG n → TermG n
  | neg : TermG n → TermG n

def TermG.eval {n : ℕ} (v : Fin n → H) : TermG n → H
  | .var i => v i
  | .zero => 0
  | .add t u => t.eval v + u.eval v
  | .neg t => -t.eval v

inductive Fml : ℕ → Type
  | atom {n} : TermG n → Fml n
  | neg {n} : Fml n → Fml n
  | conj {n} : Fml n → Fml n → Fml n
  | ex {n} : Fml (n+1) → Fml n

def Fml.holds {n : ℕ} (v : Fin n → H) : Fml n → Prop
  | .atom t => t.eval v = 0
  | .neg p => ¬ p.holds v
  | .conj p q => p.holds v ∧ q.holds v
  | .ex p => ∃ x : H, p.holds (Fin.cons x v)

def theoryOf (H : Type) [AddGroup H] : Set (Fml 0) :=
  {p | p.holds (Fin.elim0 : Fin 0 → H)}

def QuestionTwo : Prop :=
  ∀ (T : Set (Fml 0)) (n : ℕ), ∃ k : ℕ,
    ∀ (H : Type) [AddGroup H], theoryOf H = T → SimpleTheory H →
    ∀ a b : H, PairGen a b → aclOne n a ∩ aclOne n b ⊆ aclEmpty H (k*n)
end MO81

theorem main : ¬ MO81.QuestionOne ∧ ¬ MO81.QuestionTwo := by sorry

end OMA.S_mo_81327
