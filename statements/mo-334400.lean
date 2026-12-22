import Mathlib

/-!
# Nowhere Baire spaces

Source: https://mathoverflow.net/questions/334400

The alphabet is any nontrivial countable type, including the finite alphabets
and the alphabet of natural numbers in the question. The ordinal order below
the successor of the continuum is abstracted to a linear order. The family
of stationary sets is already given in the question. The proof uses the
consequences that its pieces are disjoint, unbounded, and consist of points
of countable cofinality.

The topology on the power is expressed by its usual finite-coordinate
cylinders. Each ordinal sequence carries its least upper bound as data
determined uniquely by the sequence. The cylinders impose no additional
restriction on that bound. The proposed sets are indexed by distinct pairs
of factors.
-/

namespace OMA.S_mo_334400

universe u v

/-- A sequence is bounded above by this value and exceeds every smaller value. -/
def IsSequenceSup {O : Type v} [LinearOrder O] (f : ℕ → O) (γ : O) : Prop :=
  (∀ n, f n ≤ γ) ∧ ∀ b < γ, ∃ n, b < f n

/-- The space defined by the union of pieces whose labels disagree everywhere. -/
structure Space {A : Type u} {O : Type v} [LinearOrder O] (S : (ℕ → A) → Set O) where
  label : ℕ → A
  seq : ℕ → O
  bound : O
  isSup : IsSequenceSup seq bound
  admissible : ∃ z : ℕ → A, bound ∈ S z ∧ ∀ n, z n ≠ label n

variable {A : Type u} {O : Type v} [LinearOrder O]

/-- Agreement on a basic cylinder of the subspace of the usual product. -/
def Agrees {S : (ℕ → A) → Set O} (p q : A → Space S) (rows : Finset A) (n : ℕ) : Prop :=
  ∀ i ∈ rows, ∀ k < n, (q i).label k = (p i).label k ∧ (q i).seq k = (p i).seq k

/-- Openness in the product of the indicated sequence subspaces. -/
def CylinderOpen {S : (ℕ → A) → Set O} (U : Set (A → Space S)) : Prop :=
  ∀ p ∈ U, ∃ rows n, ∀ q, Agrees p q rows n → q ∈ U

/-- Density in the product of the indicated sequence subspaces. -/
def CylinderDense {S : (ℕ → A) → Set O} (U : Set (A → Space S)) : Prop :=
  ∀ p rows n, ∃ q ∈ U, Agrees p q rows n

/-- An unordered comparison can be indexed by either orientation. -/
abbrev PairIndex (A : Type u) :=
  {t : A × A × ℕ // t.1 ≠ t.2.1}

/-- The question's original dense open sets for distinct factors. -/
def proposed {S : (ℕ → A) → Set O} (t : PairIndex A) : Set (A → Space S) :=
  {p | (p t.1.1).label ≠ (p t.1.2.1).label ∧
    max ((p t.1.1).seq t.1.2.2) ((p t.1.2.1).seq t.1.2.2) <
      min (p t.1.1).bound (p t.1.2.1).bound}

/-- The original intersection is nonempty exactly from three letters onward.
A countable family of dense open sets with empty intersection exists in
all the cases under consideration. -/
theorem main : ∀ [Countable A] [Nontrivial A] [Nonempty O] (S : (ℕ → A) → Set O),
    (∀ z w : ℕ → A, ∀ γ ∈ S z, γ ∈ S w → z = w) →
    (∀ (z : ℕ → A) (b : O), ∃ γ ∈ S z, b < γ) →
    (∀ (z : ℕ → A) (γ : O), γ ∈ S z →
      ∃ f : ℕ → O, IsSequenceSup f γ ∧ ∀ n, f n < γ) →
    (∀ t : PairIndex A, CylinderOpen (proposed (S := S) t) ∧
      CylinderDense (proposed (S := S) t)) ∧
    ((∃ p : A → Space S, ∀ t : PairIndex A, p ∈ proposed t) ↔
      ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
    ∃ (I : Type u) (U : I → Set (A → Space S)), Countable I ∧
      (∀ i, CylinderOpen (U i) ∧ CylinderDense (U i)) ∧
      ¬ ∃ p, ∀ i, p ∈ U i := by
  sorry

end OMA.S_mo_334400
