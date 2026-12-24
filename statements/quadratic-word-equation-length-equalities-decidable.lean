import Mathlib

/-!
# Quadratic word equations with length equalities

Source: https://arxiv.org/abs/2612.13897
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_quadratic_word_equation_length_equalities_decidable

/-- The word over `{0, 1}` obtained by replacing every variable `Sum.inr x` by `σ x`. -/
def subst (σ : ℕ → List Bool) (w : List (Bool ⊕ ℕ)) : List Bool :=
  w.flatMap fun s => Sum.elim (fun c => [c]) σ s

/-- The equation `L = R` is quadratic: every variable occurs at most twice in `L` and `R` together. -/
def Quadratic (L R : List (Bool ⊕ ℕ)) : Prop := ∀ x : ℕ, (L ++ R).count (Sum.inr x) ≤ 2

/-- The input `(L, R, E)` (a quadratic word equation and length equalities `|x| = |y|` for `(x, y) ∈ E`)
has a solution: an assignment of words over `{0, 1}` to the variables with `L = R` and every length
equality true. Inputs that are not quadratic are rejected, which is decidable. -/
def Solvable (p : List (Bool ⊕ ℕ) × List (Bool ⊕ ℕ) × List (ℕ × ℕ)) : Prop :=
  Quadratic p.1 p.2.1 ∧ ∃ σ : ℕ → List Bool, subst σ p.1 = subst σ p.2.1 ∧
    ∀ e ∈ p.2.2, (σ e.1).length = (σ e.2).length

/-- Solvability of quadratic word equations with length equalities is decidable. -/
theorem main : ComputablePred Solvable := by
  sorry

end OMA.S_quadratic_word_equation_length_equalities_decidable
