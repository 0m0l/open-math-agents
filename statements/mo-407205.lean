import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Numbers made up of primes from a given set

Source: https://mathoverflow.net/questions/407205
Credit: @kent234535

The question asks what asymptotic can hold for the counting function when
the reciprocal sum of the allowed primes is finite. We show an obstruction
at the scale x / log x used in the question. For one admissible set of primes,
the normalized counting function is arbitrarily small and also bounded
away from zero at arbitrarily large arguments. This rules out an asymptotic
with a constant at that scale, including a little-o conclusion, under
the stated hypothesis alone. Moreover, the ratio of the counts at x and
8x is arbitrarily small at arbitrarily large x, ruling out a regularly
varying asymptotic of any finite index. All cutoffs are integers.
-/

namespace OMA.S_mo_407205

open Finset

open Classical in
noncomputable def count (P : Set ℕ) (x : ℕ) : ℕ :=
  ((Icc 1 x).filter fun n => ∀ p ∈ n.primeFactors, p ∈ P).card

noncomputable def normalized (P : Set ℕ) (x : ℕ) : ℝ :=
  (count P x : ℝ) * Real.log (x : ℝ) / (x : ℝ)

theorem main :
    ∃ P : Set ℕ, (∀ p ∈ P, p.Prime) ∧ Summable (fun p : P => ((p : ℕ) : ℝ)⁻¹) ∧
      (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧ normalized P x < ε) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧ c ≤ normalized P x) ∧
      (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧
        (count P x : ℝ) / count P (8 * x) < ε) := by
  sorry

end OMA.S_mo_407205
