import Mathlib

/-!
# Erdős conjecture on arithmetic progressions

Source: https://math.stackexchange.com/questions/283960/question-regarding-the-status-of-erdos-conjectures
Credit: @jeonbik

The source question asks about the status of two conjectures of Erdős: the
conjecture on arithmetic progressions and the conjecture on Sylvester
sequence. This file states the first of the two, also known as Erdős problem
number 3: every set of positive integers whose reciprocals have divergent sum
contains arithmetic progressions of every finite length. The Sylvester
sequence part of the question is not stated here.

Divergence of the reciprocal sum is expressed as non-summability of the
function sending each element a of the set to the real number 1 / a. An
arithmetic progression of length k is given by a starting term a and a
positive common difference d, with all terms a + i * d for i < k in the set.
-/

namespace OMA.S_mse_283960

theorem main :
    ∀ A : Set ℕ, (∀ a ∈ A, 0 < a) →
      ¬ Summable (fun a : A => (((a : ℕ) : ℝ))⁻¹) →
      ∀ k : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A := by
  sorry

end OMA.S_mse_283960
