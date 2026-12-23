import Mathlib

/-!
# MathOverflow 425532: Logics that are simple for equality

Both questions and both comments are at https://mathoverflow.net/questions/425532.
The abstract-logic convention is that of Badia, Caicedo and Noguera
(https://arxiv.org/abs/2203.08722, Sections 1 and 2), including vocabularies with functions.
Equality-like equivalences always descend in relational vocabularies. In a functional
vocabulary the quotient clause uses precisely the equivalences for which interpretations
descend. The failure of automatic descent for functions is included separately.
-/

namespace OMA.S_mo_425532

universe u v w

structure Vocabulary where
  func : ℕ → Type v
  rel : ℕ → Type v

def Vocabulary.IsRelational (L : Vocabulary) : Prop :=
  ∀ n, IsEmpty (L.func n)

structure Vocabulary.Map (L K : Vocabulary.{v}) where
  func : ∀ {n}, L.func n → K.func n
  rel : ∀ {n}, L.rel n → K.rel n

structure Model (L : Vocabulary.{v}) (M : Type u) where
  nonempty : Nonempty M
  func : ∀ {n}, L.func n → (Fin n → M) → M
  rel : ∀ {n}, L.rel n → (Fin n → M) → Prop

def Model.reduct {L K : Vocabulary.{v}} {M : Type u}
    (B : Model K M) (ι : L.Map K) : Model L M where
  nonempty := B.nonempty
  func f := B.func (ι.func f)
  rel R := B.rel (ι.rel R)

def Vocabulary.withConstant (L : Vocabulary.{v}) : Vocabulary.{v} where
  func n := L.func n ⊕ PLift (n = 0)
  rel := L.rel

def Model.name {L : Vocabulary.{v}} {M : Type u} (A : Model L M) (x : M) :
    Model L.withConstant M where
  nonempty := A.nonempty
  func f a := match f with
    | .inl f => A.func f a
    | .inr _ => x
  rel := A.rel

structure ModelIso {L : Vocabulary.{v}} {M N : Type u}
    (A : Model L M) (B : Model L N) (e : M ≃ N) : Prop where
  func : ∀ {n} (f : L.func n) (a : Fin n → M), e (A.func f a) = B.func f (e ∘ a)
  rel : ∀ {n} (R : L.rel n) (a : Fin n → M), A.rel R a ↔ B.rel R (e ∘ a)

inductive Term (L : Vocabulary.{v}) (k : ℕ) : Type v
  | var : Fin k → Term L k
  | app : ∀ {n}, L.func n → (Fin n → Term L k) → Term L k

def Term.eval {L : Vocabulary.{v}} {M : Type u} (A : Model L M) {k : ℕ}
    (a : Fin k → M) : Term L k → M
  | .var i => a i
  | .app f t => A.func f (fun i => (t i).eval A a)

/-- Equality-free first-order syntax with the Härtig quantifier binding one variable
in each of its two arguments. The Boolean basis is falsity and implication. -/
inductive HartigFormula (L : Vocabulary.{v}) : ℕ → Type v
  | rel : ∀ {k n}, L.rel n → (Fin n → Term L k) → HartigFormula L k
  | bot : ∀ {k}, HartigFormula L k
  | imp : ∀ {k}, HartigFormula L k → HartigFormula L k → HartigFormula L k
  | all : ∀ {k}, HartigFormula L (k + 1) → HartigFormula L k
  | equicard : ∀ {k}, HartigFormula L (k + 1) → HartigFormula L (k + 1) → HartigFormula L k

def HartigFormula.sat {L : Vocabulary.{v}} {M : Type u} (A : Model L M) :
    {k : ℕ} → HartigFormula L k → (Fin k → M) → Prop
  | _, .rel R t, a => A.rel R (fun i => (t i).eval A a)
  | _, .bot, _ => False
  | _, .imp φ ψ, a => φ.sat A a → ψ.sat A a
  | _, .all φ, a => ∀ x, φ.sat A (Fin.cons x a)
  | _, .equicard φ ψ, a =>
      Nonempty ({x // φ.sat A (Fin.cons x a)} ≃ {x // ψ.sat A (Fin.cons x a)})

/-- The syntax and truth in structures of a logic. The Q2 implications below hold
even for semantics without the regular-logic closure axioms. -/
structure Logic where
  formula : Vocabulary.{v} → ℕ → Type w
  sat : ∀ {L k} {M : Type u}, Model L M → formula L k → (Fin k → M) → Prop

def hartigLogic : Logic.{u, v, v} where
  formula := HartigFormula
  sat := fun A φ a => φ.sat A a

/-- The abstract-logic and basic closure conditions used by Badia, Caicedo and Noguera
in Section 1, citing Ebbinghaus II.1.1.1 and II.1.2.1. The atom property uses the
identity-free base. Vocabulary maps cover inclusions and renamings. Particularization
is stated both for a free parameter slot and for a fresh constant in a sentence. -/
structure RegularWithoutEquality (Λ : Logic.{u, v, w}) : Prop where
  isomorphism : ∀ {L k} {M N : Type u} {A : Model L M} {B : Model L N}
    (e : M ≃ N), ModelIso A B e → ∀ (φ : Λ.formula L k) (a : Fin k → M),
      Λ.sat A φ a ↔ Λ.sat B φ (e ∘ a)
  vocabulary : ∀ {L K k} (ι : L.Map K) (φ : Λ.formula L k),
    ∃ ψ : Λ.formula K k, ∀ {M : Type u} (B : Model K M) (a : Fin k → M),
      Λ.sat (B.reduct ι) φ a ↔ Λ.sat B ψ a
  atom : ∀ {L k n} (R : L.rel n) (t : Fin n → Term L k),
    ∃ φ : Λ.formula L k, ∀ {M : Type u} (A : Model L M) (a : Fin k → M),
      Λ.sat A φ a ↔ A.rel R (fun i => (t i).eval A a)
  negation : ∀ {L k} (φ : Λ.formula L k),
    ∃ ψ : Λ.formula L k, ∀ {M : Type u} (A : Model L M) (a : Fin k → M),
      Λ.sat A ψ a ↔ ¬ Λ.sat A φ a
  conjunction : ∀ {L k} (φ ψ : Λ.formula L k),
    ∃ θ : Λ.formula L k, ∀ {M : Type u} (A : Model L M) (a : Fin k → M),
      Λ.sat A θ a ↔ Λ.sat A φ a ∧ Λ.sat A ψ a
  particularization : ∀ {L k} (φ : Λ.formula L (k + 1)),
    ∃ ψ : Λ.formula L k, ∀ {M : Type u} (A : Model L M) (a : Fin k → M),
      Λ.sat A ψ a ↔ ∃ x, Λ.sat A φ (Fin.cons x a)
  particularizeConstant : ∀ {L} (φ : Λ.formula L.withConstant 0),
    ∃ ψ : Λ.formula L 0, ∀ {M : Type u} (A : Model L M),
      Λ.sat A ψ Fin.elim0 ↔ ∃ x, Λ.sat (A.name x) φ Fin.elim0

/-- Formulas can have finitely many parameters. They are represented by free slots
given the same value in the two assignments, using reflexivity of the setoid. -/
def EqualityLike {L : Vocabulary.{v}} {M : Type u} (Λ : Logic.{u, v, w})
    (A : Model L M) (E : Setoid M) : Prop :=
  ∀ {k} (φ : Λ.formula L k) (a b : Fin k → M),
    (∀ i, E.r (a i) (b i)) → (Λ.sat A φ a ↔ Λ.sat A φ b)

structure Congruence {L : Vocabulary.{v}} {M : Type u} (A : Model L M) (E : Setoid M) :
    Prop where
  func : ∀ {n} (f : L.func n) (a b : Fin n → M),
    (∀ i, E.r (a i) (b i)) → E.r (A.func f a) (A.func f b)
  rel : ∀ {n} (R : L.rel n) (a b : Fin n → M),
    (∀ i, E.r (a i) (b i)) → (A.rel R a ↔ A.rel R b)

/-- A structure on the quotient is induced when projection commutes with functions
and both preserves and reflects relations. -/
def AdmitsQuotient {L : Vocabulary.{v}} {M : Type u} (A : Model L M) (E : Setoid M) : Prop :=
  ∃ B : Model L (Quotient E),
    (∀ {n} (f : L.func n) (a : Fin n → M),
      Quotient.mk E (A.func f a) = B.func f (Quotient.mk E ∘ a)) ∧
    (∀ {n} (R : L.rel n) (a : Fin n → M),
      A.rel R a ↔ B.rel R (Quotient.mk E ∘ a))

noncomputable def quotientModel {L : Vocabulary.{v}} {M : Type u} (A : Model L M)
    (E : Setoid M) : Model L (Quotient E) where
  nonempty := A.nonempty.elim fun a => ⟨Quotient.mk E a⟩
  func f a := Quotient.mk E (A.func f (fun i => (a i).out))
  rel R a := A.rel R (fun i => (a i).out)

def Vocabulary.withBinary (L : Vocabulary.{v}) : Vocabulary.{v} where
  func := L.func
  rel n := L.rel n ⊕ PLift (n = 2)

def Model.expand {L : Vocabulary.{v}} {M : Type u} (A : Model L M)
    (R : M → M → Prop) : Model L.withBinary M where
  nonempty := A.nonempty
  func := A.func
  rel S a := match S with
    | .inl S => A.rel S a
    | .inr h => R (a (Fin.cast h.down.symm 0)) (a (Fin.cast h.down.symm 1))

def ElementaryEquivalent {L : Vocabulary.{v}} {M N : Type u} (Λ : Logic.{u, v, w})
    (A : Model L M) (B : Model L N) : Prop :=
  ∀ φ : Λ.formula L 0, Λ.sat A φ Fin.elim0 ↔ Λ.sat B φ Fin.elim0

/-- The quotient clause for each equality-like congruence, naming the congruence
in the source structure and naming identity in its quotient. -/
def SimpleForEqualityOnCongruences (Λ : Logic.{u, v, w}) : Prop :=
  ∀ {L : Vocabulary.{v}} {M : Type u} (A : Model L M) (E : Setoid M),
    Congruence A E → EqualityLike Λ A E →
      ElementaryEquivalent Λ (A.expand E.r) ((quotientModel A E).expand Eq)

/-- On relational vocabularies the equivalences in the question need no added
congruence hypothesis. -/
def SimpleForEquality (Λ : Logic.{u, v, w}) : Prop :=
  ∀ {L : Vocabulary.{v}} {M : Type u}, L.IsRelational →
    ∀ (A : Model L M) (E : Setoid M), EqualityLike Λ A E →
      ElementaryEquivalent Λ (A.expand E.r) ((quotientModel A E).expand Eq)

/-- A total and onto relativeness correspondence over the chosen vocabulary.
Taking both sets of symbols to be universal gives a weak isomorphism. -/
structure WeakIsoOn {L : Vocabulary.{v}} {M N : Type u} (A : Model L M) (B : Model L N)
    (F : Set (Σ n, L.func n)) (P : Set (Σ n, L.rel n)) (r : M → N → Prop) : Prop where
  forth : ∀ a, ∃ b, r a b
  back : ∀ b, ∃ a, r a b
  func : ∀ {n} (f : L.func n), ⟨n, f⟩ ∈ F → ∀ (a : Fin n → M) (b : Fin n → N),
    (∀ i, r (a i) (b i)) → r (A.func f a) (B.func f b)
  rel : ∀ {n} (R : L.rel n), ⟨n, R⟩ ∈ P → ∀ (a : Fin n → M) (b : Fin n → N),
    (∀ i, r (a i) (b i)) → (A.rel R a ↔ B.rel R b)

def WeakIsomorphismProperty (Λ : Logic.{u, v, w}) : Prop :=
  ∀ {L : Vocabulary.{v}} {M N : Type u} (A : Model L M) (B : Model L N)
    (r : M → N → Prop), WeakIsoOn A B Set.univ Set.univ r → ElementaryEquivalent Λ A B

def FiniteWeakDependence (Λ : Logic.{u, v, w}) : Prop :=
  ∀ {L : Vocabulary.{v}} (φ : Λ.formula L 0),
    ∃ (F : Set (Σ n, L.func n)) (P : Set (Σ n, L.rel n)), F.Finite ∧ P.Finite ∧
      ∀ {M N : Type u} (A : Model L M) (B : Model L N) (r : M → N → Prop),
        WeakIsoOn A B F P r → (Λ.sat A φ Fin.elim0 ↔ Λ.sat B φ Fin.elim0)

/-- The regular Härtig logic fails simplicity already in a relational vocabulary.
Each established property implies simplicity, including on all quotients that exist
in functional vocabularies. The functional example explains why descent needs a
qualification there. -/
theorem main :
    RegularWithoutEquality (hartigLogic.{u, v}) ∧
    ¬ SimpleForEquality (hartigLogic.{0, 0}) ∧
    ¬ SimpleForEqualityOnCongruences (hartigLogic.{0, 0}) ∧
    (∃ (L : Vocabulary.{0}) (A : Model L (Bool × Bool)) (E : Setoid (Bool × Bool)),
      EqualityLike hartigLogic A E ∧ ¬ AdmitsQuotient A E) ∧
    (∀ {L : Vocabulary.{v}} {M : Type u} (A : Model L M) (E : Setoid M),
      AdmitsQuotient A E ↔ Congruence A E) ∧
    ∀ Λ : Logic.{u, v, w}, RegularWithoutEquality Λ →
      (∀ {L M}, L.IsRelational →
        ∀ (A : Model L M) (E : Setoid M), EqualityLike Λ A E → Congruence A E) ∧
      (WeakIsomorphismProperty Λ →
        SimpleForEquality Λ ∧ SimpleForEqualityOnCongruences Λ) ∧
      (FiniteWeakDependence Λ →
        SimpleForEquality Λ ∧ SimpleForEqualityOnCongruences Λ) := by
  sorry

end OMA.S_mo_425532
