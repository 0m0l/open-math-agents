import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_487270

/-!
# Ordinal Union Implies the Axiom of Union (MO #487270)

Formalization of MathOverflow #487270:
"Proofs that 'The union of a set of ordinals is an ordinal' implies 'the union of every
set of sets is a set'":
1. **Proof 1 (Cumulative hierarchy / rank, Lévy-style)**:
   In any set-theoretic structure with Separation, Replacement, and a monotone
   ordinal-indexed cumulative hierarchy covering every set, Ordinal Union implies the
   full Axiom of Union.
2. **Proof 2 (Well-ordering / ordinal indexing + Cartesian products, without Foundation)**:
   In any set-theoretic structure with Separation, Replacement, Cartesian products, and
   ordinal indexing of sets, Ordinal Union implies the full Axiom of Union.
3. **Converse**:
   In any set-theoretic structure with Ordinal Comparability, the full Axiom of Union
   implies Ordinal Union.
4. **Non-degenerate positive and negative model witnesses**:
   - The finite ordinal model `(Nat, <)` satisfies Extensionality, Ordinal Comparability,
     the Axiom of Union, and Ordinal Union, with strictly ascending ordinals.
   - The concrete model `Nat ⊕ Unit` (finite ordinals plus the set of even ordinals)
     satisfies Extensionality and Ordinal Comparability, contains a set of ordinals,
     yet violates both Ordinal Union and the Axiom of Union.
-/

/-- A first-order structure for the language of set theory `(U, ∈)`. -/
structure SetModel where
  U : Type
  mem : U → U → Prop

/-- Subset relation `x ⊆ y` in a set-theoretic structure `M`. -/
def Subset (M : SetModel) (x y : M.U) : Prop :=
  ∀ z : M.U, M.mem z x → M.mem z y

/-- Axiom of Extensionality. -/
def HasExtensionality (M : SetModel) : Prop :=
  ∀ x y : M.U, (∀ z : M.U, M.mem z x ↔ M.mem z y) → x = y

/-- Transitivity of a set: every element of an element is an element. -/
def IsTransitive (M : SetModel) (x : M.U) : Prop :=
  ∀ y z : M.U, M.mem z y → M.mem y x → M.mem z x

/-- A von Neumann ordinal in `M`: transitive, strictly linearly ordered and well-founded by `∈`. -/
def IsOrdinal (M : SetModel) (α : M.U) : Prop :=
  IsTransitive M α ∧
  (∀ x y z : M.U, M.mem x α → M.mem y α → M.mem z α → M.mem x y → M.mem y z → M.mem x z) ∧
  (∀ x y : M.U, M.mem x α → M.mem y α → x = y ∨ M.mem x y ∨ M.mem y x) ∧
  (∀ x : M.U, M.mem x α → Acc (fun a b => M.mem a b ∧ M.mem a α ∧ M.mem b α) x)

/-- Comparability of ordinals in `M`. -/
def OrdComparable (M : SetModel) : Prop :=
  ∀ α β : M.U, IsOrdinal M α → IsOrdinal M β → α = β ∨ M.mem α β ∨ M.mem β α

/-- Axiom Schema of Separation (for arbitrary predicates on `M.U`). -/
def HasSeparation (M : SetModel) : Prop :=
  ∀ (S : M.U) (P : M.U → Prop), ∃ T : M.U, ∀ z : M.U, M.mem z T ↔ M.mem z S ∧ P z

/-- Axiom Schema of Replacement (functional image of any set is a set). -/
def HasReplacement (M : SetModel) : Prop :=
  ∀ (X : M.U) (F : M.U → M.U), ∃ Y : M.U, ∀ z : M.U, M.mem z Y ↔ ∃ x : M.U, M.mem x X ∧ F x = z

/-- Full Axiom of Union: the union of every set of sets is a set. -/
def HasUnion (M : SetModel) : Prop :=
  ∀ X : M.U, ∃ u : M.U, ∀ z : M.U, M.mem z u ↔ ∃ y : M.U, M.mem y X ∧ M.mem z y

/-- Ordinal Union: the union of every set of ordinals is an ordinal (hence a set). -/
def HasOrdinalUnion (M : SetModel) : Prop :=
  ∀ A : M.U, (∀ α : M.U, M.mem α A → IsOrdinal M α) →
    ∃ β : M.U, IsOrdinal M β ∧ ∀ γ : M.U, M.mem γ β ↔ ∃ α : M.U, M.mem α A ∧ M.mem γ α

/-- A monotone ordinal-indexed cumulative hierarchy covering every set in `M`. -/
structure CumulativeHierarchy (M : SetModel) where
  stage : M.U → M.U
  rank : M.U → M.U
  rank_isOrd : ∀ y : M.U, IsOrdinal M (rank y)
  sub_stage : ∀ y : M.U, Subset M y (stage (rank y))
  stage_mono : ∀ α β : M.U, IsOrdinal M α → IsOrdinal M β → Subset M α β →
    Subset M (stage α) (stage β)

/-- Existence of Cartesian products with projection operations in `M`. -/
structure CartesianProducts (M : SetModel) where
  fst : M.U → M.U
  snd : M.U → M.U
  prod : M.U → M.U → M.U
  prod_mem : ∀ X Y p : M.U, M.mem p (prod X Y) → M.mem (fst p) X ∧ M.mem (snd p) Y
  prod_mk : ∀ X Y x y : M.U, M.mem x X → M.mem y Y →
    ∃ p : M.U, M.mem p (prod X Y) ∧ fst p = x ∧ snd p = y

/-- Ordinal indexing (well-ordering surjections) of every set in `M`. -/
structure OrdinalIndexing (M : SetModel) where
  domOrd : M.U → M.U
  domOrd_isOrd : ∀ y : M.U, IsOrdinal M (domOrd y)
  enum : M.U → M.U → M.U
  enum_iff : ∀ y z : M.U, M.mem z y ↔ ∃ γ : M.U, M.mem γ (domOrd y) ∧ enum y γ = z

/--
Main theorem for MO #487270:
1. **Proof 1 (Lévy-style via cumulative hierarchy / rank)**:
   Separation + Replacement + Ordinal Union + Cumulative Hierarchy ⇒ Axiom of Union.
2. **Proof 2 (Alternative proof via ordinal indexing & Cartesian products, without Foundation)**:
   Separation + Replacement + Ordinal Union + Cartesian Products + Ordinal Indexing ⇒ Axiom of Union.
3. **Converse**:
   Ordinal Comparability + Axiom of Union ⇒ Ordinal Union.
4. **Non-degenerate positive model witness**:
   There exists a model `M⁺` satisfying Extensionality, Ordinal Comparability, Axiom of Union,
   and Ordinal Union, with strictly ascending ordinals `α ∈ β`.
5. **Non-degenerate negative model witness**:
   There exists a model `M⁻` satisfying Extensionality and Ordinal Comparability, containing
   a set `A` of ordinals, in which both Ordinal Union and the Axiom of Union fail.
-/
theorem main :
    (∀ (M : SetModel),
      HasSeparation M → HasReplacement M → HasOrdinalUnion M →
      CumulativeHierarchy M → HasUnion M) ∧
    (∀ (M : SetModel),
      HasSeparation M → HasReplacement M → HasOrdinalUnion M →
      CartesianProducts M → OrdinalIndexing M → HasUnion M) ∧
    (∀ (M : SetModel),
      OrdComparable M → HasUnion M → HasOrdinalUnion M) ∧
    (∃ (M : SetModel) (α β : M.U),
      HasExtensionality M ∧ OrdComparable M ∧ HasUnion M ∧ HasOrdinalUnion M ∧
      IsOrdinal M α ∧ IsOrdinal M β ∧ M.mem α β) ∧
    (∃ (M : SetModel) (A : M.U),
      HasExtensionality M ∧ OrdComparable M ∧
      (∀ α : M.U, M.mem α A → IsOrdinal M α) ∧
      ¬ HasOrdinalUnion M ∧ ¬ HasUnion M) := by
  sorry

end OMA.S_mo_487270
