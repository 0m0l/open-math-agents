import Mathlib

/-!
# nth order arithmetic with predicates for orders

Source: https://mathoverflow.net/questions/161789
Credit: @bufoproover

For fixed positive finite n, compare an axiomatization of n-th order arithmetic
in a single-sorted language with predicates Z₁, …, Zₙ to an axiomatization in
an n-sorted language with type rules. The single-sorted axioms say that every
object has an order, no object has two distinct orders, and x ∈ y implies that
the order of x is one less than the order of y. The disjunctions over orders
are finite disjunctions, not quantifiers over orders in the object language.

The n-sorted language translates into the single-sorted language, but the
single-sorted language also has sentences with no literal typed counterpart.
Can those sentences nevertheless be translated into the n-sorted language?

The index i : Fin n denotes order i.val + 1, and each sort is nonempty.
Arithmetic symbols are given by their argument-sort profiles, using graphs
for operations and constants rather than total functions on the untyped
domain. These relations are false off their declared profiles; any axioms
for their intended arithmetic behavior, including totality and uniqueness
of the graphs on their declared inputs, are separate from the typing axioms.
In the sorted syntax equality requires equal sorts and membership requires
adjacent sorts. Sorted syntax is encoded by its guarded first-order spelling:
a sort predicate occurs only as the guard of a quantifier for that sort.

The required translations preserve sentence truth in corresponding models.
The sorted model of a single-sorted structure is obtained by taking the
fibers of its order predicates and restricting its relations to the allowed
arguments. The tagged disjoint union of those fibers is used to evaluate the
encoded sorted syntax. A single reverse translation must work in every
single-sorted model satisfying the typing axioms, not just in a chosen model.
-/

namespace OMA.S_mo_161789

open FirstOrder

abbrev oneLanguage (n : ℕ) (R : ℕ → Type) : Language where
  Functions := fun _ => Empty
  Relations := fun k => R k ⊕ ({i : Fin n // k = 1} ⊕ PLift (k = 2))

def orderSymbol (n : ℕ) (R : ℕ → Type) (i : Fin n) :
    (oneLanguage n R).Relations 1 :=
  Sum.inr (Sum.inl ⟨i, rfl⟩)

def memberSymbol (n : ℕ) (R : ℕ → Type) :
    (oneLanguage n R).Relations 2 :=
  Sum.inr (Sum.inr ⟨rfl⟩)

def Adjacent {n : ℕ} (i j : Fin n) : Prop :=
  i.val + 1 = j.val

def typedClosed {n : ℕ} {R : ℕ → Type} {α : Type}
    (profile : ∀ k, R k → Fin k → Fin n)
    (C : ∀ m, (Fin m → Fin n) → (oneLanguage n R).BoundedFormula α m → Prop) :
    Prop :=
  ∀ (m : ℕ) (σ : Fin m → Fin n),
    C m σ .falsum ∧
    (∀ a b : Fin m, σ a = σ b →
      C m σ (.equal (.var (Sum.inr a)) (.var (Sum.inr b)))) ∧
    (∀ a b : Fin m, Adjacent (σ a) (σ b) →
      C m σ (.rel (memberSymbol n R) ![.var (Sum.inr a), .var (Sum.inr b)])) ∧
    (∀ (k : ℕ) (r : R k) (a : Fin k → Fin m),
      (∀ j, σ (a j) = profile k r j) →
      C m σ (.rel (Sum.inl r) (fun j => .var (Sum.inr (a j))))) ∧
    (∀ φ ψ, C m σ φ → C m σ ψ → C m σ (.imp φ ψ)) ∧
    (∀ (i : Fin n) (φ : (oneLanguage n R).BoundedFormula α (m + 1)),
      C (m + 1) (Fin.snoc σ i) φ →
      C m σ (.all (.imp
        (.rel (orderSymbol n R i) (fun _ => .var (Sum.inr (Fin.last m)))) φ)))

def SortedSentence {n : ℕ} {R : ℕ → Type}
    (profile : ∀ k, R k → Fin k → Fin n) :=
  {φ : (oneLanguage n R).Sentence //
    ∀ C, typedClosed profile C → C 0 Fin.elim0 φ}

def toOneSorted {n : ℕ} {R : ℕ → Type} {profile : ∀ k, R k → Fin k → Fin n}
    (ψ : SortedSentence profile) : (oneLanguage n R).Sentence :=
  ψ.val

def relationHolds {n : ℕ} {R : ℕ → Type} {M : Type*}
    (S : (oneLanguage n R).Structure M) {k : ℕ}
    (r : (oneLanguage n R).Relations k) (a : Fin k → M) : Prop :=
  letI := S
  Language.Structure.RelMap (L := oneLanguage n R) r a

def hasOrder {n : ℕ} {R : ℕ → Type} {M : Type*}
    (S : (oneLanguage n R).Structure M) (i : Fin n) (x : M) : Prop :=
  relationHolds S (orderSymbol n R i) (fun _ => x)

def TypingAxioms {n : ℕ} {R : ℕ → Type} {M : Type*}
    (profile : ∀ k, R k → Fin k → Fin n) (S : (oneLanguage n R).Structure M) :
    Prop :=
  (∀ x : M, ∃! i : Fin n, hasOrder S i x) ∧
  (∀ i : Fin n, ∃ x : M, hasOrder S i x) ∧
  (∀ x y : M, relationHolds S (memberSymbol n R) ![x, y] →
    ∃ i j : Fin n, Adjacent i j ∧ hasOrder S i x ∧ hasOrder S j y) ∧
  (∀ (k : ℕ) (r : R k) (a : Fin k → M), relationHolds S (Sum.inl r) a →
    ∀ j, hasOrder S (profile k r j) (a j))

def splitStructure {n : ℕ} {R : ℕ → Type} {M : Type*}
    (profile : ∀ k, R k → Fin k → Fin n) (S : (oneLanguage n R).Structure M) :
    (oneLanguage n R).Structure (Σ i : Fin n, {x : M // hasOrder S i x}) where
  funMap := fun f _ => Empty.elim f
  RelMap := fun {k} r a =>
    match r with
    | Sum.inl g =>
        (∀ j, (a j).1 = profile k g j) ∧ relationHolds S r (fun j => (a j).2.1)
    | Sum.inr (Sum.inl i) =>
        (a (Fin.cast i.property.symm 0)).1 = i.val
    | Sum.inr (Sum.inr h) =>
        Adjacent (a (Fin.cast h.down.symm 0)).1 (a (Fin.cast h.down.symm 1)).1 ∧
          relationHolds S r (fun j => (a j).2.1)

def holds {n : ℕ} {R : ℕ → Type} {M : Type*}
    (S : (oneLanguage n R).Structure M) (φ : (oneLanguage n R).Sentence) : Prop :=
  letI := S
  φ.Realize M

def sortedHolds {n : ℕ} {R : ℕ → Type} {M : Type*}
    {profile : ∀ k, R k → Fin k → Fin n}
    (S : (oneLanguage n R).Structure M) (ψ : SortedSentence profile) : Prop :=
  holds (splitStructure profile S) (toOneSorted ψ)

theorem main :
    ∀ (n : ℕ), 0 < n →
      ∀ (R : ℕ → Type) (profile : ∀ k, R k → Fin k → Fin n),
        ∃ toSorted : (oneLanguage n R).Sentence → SortedSentence profile,
          ∀ (M : Type*) (S : (oneLanguage n R).Structure M),
            TypingAxioms profile S →
              (∀ ψ : SortedSentence profile, sortedHolds S ψ ↔ holds S (toOneSorted ψ)) ∧
              (∀ φ : (oneLanguage n R).Sentence, holds S φ ↔ sortedHolds S (toSorted φ)) := by
  sorry

end OMA.S_mo_161789
