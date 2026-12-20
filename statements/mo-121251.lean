import Mathlib

/-!
# A countable union of null sets is null

Source: https://mathoverflow.net/questions/121251
Credit: @vince-gonzalez

The post asks why Sacks' measure-theoretic route to results previously obtained by forcing, among
them Solovay's theorem, has attracted so little attention.

Formalized here is the countable additivity fact that the whole method rests on: for any measure,
if each of countably many sets is null then their union is null. Sacks' arguments run by showing
that each of countably many bad conditions fails on a null set and concluding that almost every
random real avoids all of them at once; without this closure property there is no "with probability
one" conclusion to draw.

NOT captured: recursion theory, random reals, forcing, countable models of ZFC, Solovay's theorem,
the measurability of every set of reals, and the historical question the post actually asks.
-/

namespace OMA.S_mo_121251

theorem main : ∀ (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (s : ℕ → Set α),
    (∀ n, μ (s n) = 0) → μ (⋃ n, s n) = 0 := by
  sorry

end OMA.S_mo_121251
