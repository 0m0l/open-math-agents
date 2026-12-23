import Mathlib

/-!
# Countable generating partitions for a direct sum of groups of order two
Source: https://mathoverflow.net/questions/227710

The updated question asks if every free ergodic probability-preserving action
of the countable direct sum of copies of Z/2 on a Lebesgue space admits a
countable generator. In a standard Borel probability model, finite subsets of
the naturals are the group elements, and symmetric difference is addition.
Freeness is injectivity of the orbit map almost everywhere. A countable
partition is given by the fibers of a measurable natural-number label. Its
orbit name map must be injective on a conull Borel set, which is the
isomorphism-modulo-null-sets criterion for standard Borel probability spaces
when the target carries the pushforward measure.
The questioner's update cites a general countable generator theorem
(Jackson, Kechris and Louveau, Theorem 5.4). The answer is yes. The
ergodicity hypothesis is kept to match the question, but freeness alone
is enough for the proof.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_227710

open MeasureTheory
open scoped symmDiff

theorem main : ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : Finset ℕ → X → X),
    (∀ x, T ∅ x = x) →
    (∀ g h x, T (g ∆ h) x = T g (T h x)) →
    (∀ g, MeasurePreserving (T g) μ μ) →
    (∀ᵐ x ∂μ, Function.Injective (fun g => T g x)) →
    (∀ A : Set X, MeasurableSet A → (∀ g, T g ⁻¹' A =ᵐ[μ] A) →
      μ A = 0 ∨ μ A = 1) →
    ∃ P : X → ℕ, Measurable P ∧ ∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧
      S.InjOn (fun x g => P (T g x)) := by sorry

end OMA.S_mo_227710
