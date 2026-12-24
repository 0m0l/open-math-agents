import Mathlib

/-!
Source: https://mathoverflow.net/questions/227062
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)

Conditional-expectation derandomization on a complete binary tree. Given exact subtree means indexed by heap position, a deterministic greedy recursion reaches a leaf scoring at least the root mean in exactly n decisions. No claim about efficient evaluation of means.
-/

namespace OMA.S_mo_227062

theorem main :
  ∀ f : ℕ → ℚ, (∀ i, 2 * f i = f (2*i) + f (2*i+1)) →
    ∀ n i : ℕ, 0 < i →
    let step := fun j => if f (2*j) < f (2*j+1) then 2*j+1 else 2*j
    let k := step^[n] i
    i * 2^n ≤ k ∧ k < (i+1) * 2^n ∧ f i ≤ f k := by
  sorry

end OMA.S_mo_227062
