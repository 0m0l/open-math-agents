import Mathlib.ModelTheory.Semantics

/-!
# Transitivity of concrete bijections between classes of finite models

Source https://mathoverflow.net/questions/436125
Credit @deepqntm

This states Question 1, the transitivity of the concrete bijection relation.
The underlying language has one binary relation with no symmetry or
irreflexivity requirement. Finite models of positive size $n$ are realized
on $\operatorname{Fin}(n)$ and are identified up to relabelling. The source
and target have equally many isomorphism types at each positive size.

The auxiliary language can be taken to be relational. Any function symbols
used by the two formulas can be represented by their graphs, with totality
and uniqueness imposed by the auxiliary sentence. The expanded domain is a
disjoint union of the underlying $n$ points and the two sets of model labels.
The latter must each label one representative of every isomorphism type
exactly once. Three unary predicates name the summands. The two ternary
predicates give the binary relation of each labelled representative.
Auxiliary relations hold only on the point sort.

The auxiliary sentence and the two-variable formula are fixed across all
sizes. The auxiliary sentence must have a model at every positive size.
The two-variable formula, evaluated on the source and target sorts, must
define a bijection for every permitted auxiliary model and every choice
of representatives.
-/

namespace OMA.S_mo_436125

open FirstOrder

inductive BinarySymbol : ℕ → Type
  | edge : BinarySymbol 2

def binaryLanguage : Language := ⟨fun _ => Empty, BinarySymbol⟩

abbrev BinaryRelation (n : ℕ) := Fin n → Fin n → Prop

abbrev binaryStructure {n : ℕ} (R : BinaryRelation n) :
    binaryLanguage.Structure (Fin n) where
  funMap r := r.elim
  RelMap
    | .edge, x => R (x 0) (x 1)

def Satisfies {n : ℕ} (R : BinaryRelation n) (φ : binaryLanguage.Sentence) : Prop :=
  letI := binaryStructure R
  Fin n ⊨ φ

abbrev Model (φ : binaryLanguage.Sentence) (n : ℕ) :=
  {R : BinaryRelation n // Satisfies R φ}

def Isomorphic {φ : binaryLanguage.Sentence} {n : ℕ} (R S : Model φ n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i j : Fin n, R.val i j ↔ S.val (e i) (e j)

abbrev ModelTypes (φ : binaryLanguage.Sentence) (n : ℕ) :=
  Quot (@Isomorphic φ n)

def RepresentsEach {φ : binaryLanguage.Sentence} {n : ℕ} {U : Type}
    (models : U → Model φ n) : Prop :=
  Function.Bijective (fun u => (Quot.mk Isomorphic (models u) : ModelTypes φ n))

def auxiliaryLanguage (S : ℕ → Type) : Language := ⟨fun _ => Empty, S⟩

inductive ExpandedSymbol (S : ℕ → Type) : ℕ → Type
  | aux {k : ℕ} : S k → ExpandedSymbol S k
  | points : ExpandedSymbol S 1
  | source : ExpandedSymbol S 1
  | target : ExpandedSymbol S 1
  | sourceEdge : ExpandedSymbol S 3
  | targetEdge : ExpandedSymbol S 3

def expandedLanguage (S : ℕ → Type) : Language := ⟨fun _ => Empty, ExpandedSymbol S⟩

abbrev Domain (n : ℕ) (U V : Type) := Fin n ⊕ (U ⊕ V)

abbrev expandedStructure {S : ℕ → Type} {n : ℕ} {U V : Type}
    {φ ψ : binaryLanguage.Sentence}
    (A : (auxiliaryLanguage S).Structure (Fin n))
    (p : U → Model φ n) (q : V → Model ψ n) :
    (expandedLanguage S).Structure (Domain n U V) where
  funMap r := r.elim
  RelMap
    | .aux r, v => ∃ x : Fin _ → Fin n, (∀ i, v i = Sum.inl (x i)) ∧ A.RelMap r x
    | .points, v => ∃ i : Fin n, v 0 = Sum.inl i
    | .source, v => ∃ u : U, v 0 = Sum.inr (Sum.inl u)
    | .target, v => ∃ w : V, v 0 = Sum.inr (Sum.inr w)
    | .sourceEdge, v =>
        ∃ (u : U) (i j : Fin n),
          v 0 = Sum.inr (Sum.inl u) ∧ v 1 = Sum.inl i ∧ v 2 = Sum.inl j ∧ (p u).val i j
    | .targetEdge, v =>
        ∃ (w : V) (i j : Fin n),
          v 0 = Sum.inr (Sum.inr w) ∧ v 1 = Sum.inl i ∧ v 2 = Sum.inl j ∧ (q w).val i j

def ModelsAuxiliary {S : ℕ → Type} {n : ℕ}
    (A : (auxiliaryLanguage S).Structure (Fin n)) (σ : (auxiliaryLanguage S).Sentence) : Prop :=
  letI := A
  Fin n ⊨ σ

def DefinesBijection {S : ℕ → Type} {n : ℕ} {U V : Type}
    (A : (expandedLanguage S).Structure (Domain n U V))
    (θ : (expandedLanguage S).Formula (Fin 2)) : Prop :=
  letI := A
  ∃ e : U ≃ V, ∀ (u : U) (v : V),
    θ.Realize (Fin.cases (Sum.inr (Sum.inl u) : Domain n U V) (fun _ => Sum.inr (Sum.inr v))) ↔ e u = v

def ConcreteBijection (φ ψ : binaryLanguage.Sentence) : Prop :=
  (∀ n : ℕ, 0 < n → Nonempty (ModelTypes φ n ≃ ModelTypes ψ n)) ∧
  ∃ (S : ℕ → Type) (σ : (auxiliaryLanguage S).Sentence)
      (θ : (expandedLanguage S).Formula (Fin 2)),
    (∀ n : ℕ, 0 < n → ∃ A : (auxiliaryLanguage S).Structure (Fin n), ModelsAuxiliary A σ) ∧
    ∀ n : ℕ, 0 < n → ∀ A : (auxiliaryLanguage S).Structure (Fin n),
      ModelsAuxiliary A σ →
      ∀ (U V : Type) (p : U → Model φ n) (q : V → Model ψ n),
        RepresentsEach p → RepresentsEach q → DefinesBijection (expandedStructure A p q) θ

theorem main :
    ∀ φ ψ χ : binaryLanguage.Sentence,
      ConcreteBijection φ ψ → ConcreteBijection ψ χ → ConcreteBijection φ χ := by
  sorry

end OMA.S_mo_436125

