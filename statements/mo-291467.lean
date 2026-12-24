import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
import Mathlib.Data.Real.Basic

/-!
# Is there a weak strong regularity lemma?

Source: https://mathoverflow.net/questions/291467 (Timothy Gowers, 26 January 2018).

Szemerédi's regularity lemma partitions a graph into a bounded number of pieces so that almost
all pairs are `ε`-regular, while the strong regularity lemma of Alon, Fischer, Krivelevich,
and Szegedy strengthens this by allowing the regularity parameter of a refining partition to
depend arbitrarily on the size of a coarser partition. On the other hand, if one only asks for
a single `ε`-regular pair `(A, B)` of linear size (rather than a global partition), one gets
much better bounds.

Gowers asks whether there is a "weak strong regularity lemma": given a prescribed function
determining the required degree of regularity from the densities `|A| / n` and `|B| / n` of
the pair, can one always find a single pair `(A, B)` of subsets of size at least `δ n` (for a
constant `δ > 0` depending only on `f`) that is `f(|A| / n, |B| / n)`-regular?

## Formalization notes

* Regularity of a pair `(A, B)` in a finite simple graph `G` on `Fin n` is Mathlib's
  `SimpleGraph.IsUniform`, which does not require `A` and `B` to be disjoint (so the
  affirmative statement here is even slightly weaker than the disjoint-pair version, and a
  disproof rules out both).
* The regularity function `f : ℝ → ℝ → ℝ` is assumed positive, strictly less than `1`, and
  nondecreasing in each coordinate on `(0, 1] × (0, 1]` (smaller subsets require at least as
  strong regularity).
* `theorem main` states the affirmative answer to Gowers' question.
-/

namespace OMA.S_mo_291467

theorem main :
    ∀ f : ℝ → ℝ → ℝ,
      (∀ α β, 0 < α → α ≤ 1 → 0 < β → β ≤ 1 → 0 < f α β ∧ f α β < 1) →
      (∀ α₁ α₂ β₁ β₂, 0 < α₁ → α₁ ≤ α₂ → α₂ ≤ 1 →
        0 < β₁ → β₁ ≤ β₂ → β₂ ≤ 1 → f α₁ β₁ ≤ f α₂ β₂) →
      ∃ δ : ℝ, 0 < δ ∧
        ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
            ∃ A B : Finset (Fin n),
              δ * (n : ℝ) ≤ (A.card : ℝ) ∧
              δ * (n : ℝ) ≤ (B.card : ℝ) ∧
              G.IsUniform (f ((A.card : ℝ) / (n : ℝ)) ((B.card : ℝ) / (n : ℝ))) A B := by
  sorry

end OMA.S_mo_291467
