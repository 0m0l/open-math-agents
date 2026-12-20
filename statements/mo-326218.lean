import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Question 2, allowing arbitrary scalar multiples. Work directly in Fourier
coefficient space: take E to be the space of coefficient sequences at the
cusp in question, P m the coefficient sequence of the m-th Poincaré series
of that weight and level. Indexing from zero is harmless. Only linearity,
finite dimension and countability of the dictionary matter. No spanning
or independence assumption on P is used.

For an individual expansion there is an exact test: some fixed pair must
fit every triple of coefficients, even if the two scalars are refitted
on each triple. For the whole space, allowing the indices to depend on the
form works iff a single fixed pair suffices for the whole space. In every
dimension above two there is a dense set of exceptions (coefficientwise
topology). No assertion on non-square indices or the bound in Question 1.
-/

namespace OMA.S_mo_326218
abbrev Seq := ℕ → ℂ

def fits (u v x : Seq) : Prop :=
  ∃ a b : ℂ, ∀ n, a * u n + b * v n = x n

def triples (u v x : Seq) : Prop :=
  ∀ i j k : ℕ, ∃ a b : ℂ, a * u i + b * v i = x i ∧
    a * u j + b * v j = x j ∧ a * u k + b * v k = x k

theorem main :
    (∀ u v x, fits u v x ↔ triples u v x) ∧
    ∀ (E : Submodule ℂ Seq) [FiniteDimensional ℂ E] (P : ℕ → E),
      ((∀ x : E, ∃ i j, fits (P i) (P j) x) ↔
        (∃ i j, ∀ x : E, fits (P i) (P j) x)) ∧
      (2 < Module.finrank ℂ E →
        Dense {x : E | ∀ i j, ¬ fits (P i) (P j) x}) := by
  sorry
end OMA.S_mo_326218
