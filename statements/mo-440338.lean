import Mathlib

/-!
# Can consistency supply an ordinal time bound for a collapse?

Source: https://mathoverflow.net/questions/440338
Stanley sun, MathOverflow, CC BY-SA 4.0.

A consistency assumption alone does not ensure the requested F even
exists. The obstruction holds for the full first-order theory of any
infinite membership structure satisfying that each set is a member of
some set, as follows for example from pairing. Even fixing all its
sentences, there is a model on the natural numbers with an external
infinite descending membership chain. As usual, naming every element
of such a countable model gives witnesses for all true existential
formulas in its elementary diagram.

We also characterize existence of F for a particular presentation.
The values are actual well-founded sets in the ambient universe.
This rules out a general ordinal bound, independently of consistency
strength or computability assumptions. It does not estimate the
complexity for a separately specified well-founded presentation.
-/

namespace OMA.S_mo_440338

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-- The bare language with one binary predicate, interpreted as membership.
No graph axioms such as symmetry are imposed. -/
def belongs {M : Type} [Language.graph.Structure M] (x y : M) : Prop :=
  RelMap adj ![x,y]

/-- Exactly the recursion in the question. -/
def Collapse (E : ℕ → ℕ → Prop) (F : ℕ → ZFSet.{0}) : Prop :=
  ∀ n z, z ∈ F n ↔ ∃ m, E m n ∧ F m = z

theorem main :
    (∀ E : ℕ → ℕ → Prop, (∃ F, Collapse E F) ↔ WellFounded E) ∧
    ∀ (M : Type) [Language.graph.Structure M] [Infinite M],
      (∀ x : M, ∃ y : M, belongs x y) →
        ∃ B : Language.graph.Structure ℕ,
          letI := B
          (M ≅[Language.graph] ℕ) ∧
          (∃ d : ℕ → ℕ, ∀ i, belongs (d (i+1)) (d i)) ∧
          ¬ ∃ F, Collapse belongs F := by
  sorry

end OMA.S_mo_440338
