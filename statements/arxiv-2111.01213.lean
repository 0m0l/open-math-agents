import Mathlib

/-!
# Failure of finite representation with complement and composition

Source: https://arxiv.org/abs/2111.01213

Every relation-algebra reduct signature that includes complement and relational composition
fails the finite representation property. This is Theorem 12, the complement-and-composition
claim of the abstract.

Formalization notes:
* A signature selects from the eight relation-algebra operations. Nullary and unary
  operations ignore unused arguments. The relational unit is the full square of the base.
* A finite proper algebra is represented by a finite nonempty family of binary relations
  closed under the selected operations. An injective operation-preserving map is an
  isomorphism onto its image.
* Every finite base can be relabeled as `Fin n`. Failure means that some finite proper
  algebra has no representation over any such base.
-/

namespace OMA.S_arxiv_2111_01213

inductive Op
  | empty | full | neg | join | meet | identity | converse | comp

abbrev Rel (α : Type) := Set (α × α)

def applyOp {α : Type} (op : Op) (R S : Rel α) : Rel α :=
  match op with
  | .empty => ∅
  | .full => Set.univ
  | .neg => Rᶜ
  | .join => R ∪ S
  | .meet => R ∩ S
  | .identity => {p | p.1 = p.2}
  | .converse => {p | p.swap ∈ R}
  | .comp => {p | ∃ y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S}

def Closed {α : Type} (sig : Set Op) (A : Set (Rel α)) : Prop :=
  ∀ op ∈ sig, ∀ R ∈ A, ∀ S ∈ A, applyOp op R S ∈ A

def HasFiniteRepresentation {α : Type} (sig : Set Op) (A : Set (Rel α))
    (closed : Closed sig A) : Prop :=
  ∃ (n : ℕ) (f : A ↪ Rel (Fin n)), ∀ (op : Op) (h : op ∈ sig) (R S : A),
    f ⟨applyOp op R.val S.val, closed op h R.val R.property S.val S.property⟩ =
      applyOp op (f R) (f S)

theorem main : ∀ sig : Set Op, Op.neg ∈ sig → Op.comp ∈ sig →
    ∃ (α : Type) (A : Set (Rel α)), A.Finite ∧ A.Nonempty ∧
      ∃ closed : Closed sig A, ¬ HasFiniteRepresentation sig A closed := by
  sorry

end OMA.S_arxiv_2111_01213
