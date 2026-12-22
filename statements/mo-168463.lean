import Mathlib

/-!
# splitting subsets of cardinals (the case κ = ℵ₁)

Source: https://mathoverflow.net/questions/168463 (skew, 28 May 2014)
Credit: @sobrien032

> Suppose $\mathbb{P}$ is a separative partial order of uniform density $\kappa$, i.e. for all $p \in \mathbb{P}$, the least size of dense set below $p$ is $\kappa$.  Does forcing with $\mathbb{P}$ add an unbounded $A \subseteq \kappa$ such that for all unbounded $X \subseteq \kappa$ in the ground model, $X \cap A \not= \emptyset$ and $X \setminus A \not= \emptyset$?

Scope: narrower than the question. main states the splitting assertion at κ = ℵ₁ in the complete Boolean algebra presentation. Other cardinals and the construction of the Boolean completion of an arbitrary separative poset are outside the statement.

`main` states the affirmative answer at ℵ₁ by giving the Boolean membership values of a
single name for an unbounded subset of the ground-model ω₁ that splits every ground-model
unbounded subset of ω₁.

Forcing is presented by the positive elements of a nontrivial complete Boolean algebra,
with smaller elements the stronger conditions. This order is separative, and the usual
dense Boolean completion of a separative poset preserves the density below each condition.
`DenseBelow p D` requires that all elements of `D` be positive and below `p`, and that
every positive condition below `p` have an element of `D` below it. Uniform density
requires the least size of such a set to be ℵ₁ at every positive condition.

`OmegaOne` is the ordered type of the initial ordinal of ℵ₁, in the ground model. It has
no largest element, so `IsCofinal X` expresses unboundedness. The whole family `b` and
each `X` are ground-model objects in this Boolean-valued reading. The value `b α` is the
Boolean truth value of α belonging to the name. The suprema over `X` of these values and
of their complements express the two nonempty intersections. The supremum over each
strict final segment expresses unboundedness of the name. All these statements have
Boolean truth value top. This formulation requires no preservation of the cardinality
or cofinality of the ground-model ω₁ by forcing.
-/

namespace OMA.S_mo_168463

universe u

/-- A dense set of positive conditions in the cone below `p`. -/
def DenseBelow {B : Type u} [CompleteBooleanAlgebra B] (p : B) (D : Set B) : Prop :=
  (∀ d ∈ D, d ≠ ⊥ ∧ d ≤ p) ∧ ∀ q ≤ p, q ≠ ⊥ → ∃ d ∈ D, d ≤ q

/-- The ordered type of the first uncountable ordinal. -/
abbrev OmegaOne := (Cardinal.ord (Cardinal.aleph 1 : Cardinal.{u})).ToType

/-- Uniformly ℵ₁-dense Boolean forcing adds an unbounded splitter on ω₁. -/
theorem main :
    ∀ (B : Type u) [CompleteBooleanAlgebra B] [Nontrivial B],
      (∀ p : B, p ≠ ⊥ →
        IsLeast {κ : Cardinal.{u} | ∃ D : Set B, DenseBelow p D ∧ Cardinal.mk D = κ}
          (Cardinal.aleph 1)) →
      ∃ b : OmegaOne.{u} → B,
        (∀ β : OmegaOne.{u}, (⨆ α : Set.Ioi β, b α) = ⊤) ∧
        ∀ X : Set OmegaOne.{u}, IsCofinal X →
          (⨆ α : X, b α) = ⊤ ∧ (⨆ α : X, (b α)ᶜ) = ⊤ := by
  sorry

end OMA.S_mo_168463
