import Mathlib

/-! # Prime generating algorithm
Source: https://mathoverflow.net/questions/76761

In the explicit-output model, each step can emit at most one integer. No
algorithm outputting n distinct primes can run in O(n / log(log n)) steps,
and therefore none can improve on that claimed bound. A trace records the
output buffer after each step; the model permits arbitrary internal computation.
-/
namespace OMA.S_mo_76761

theorem main :
    ¬ ∃ (steps : ℕ → ℕ) (trace : ℕ → ℕ → List ℕ),
      (∀ n, trace n 0 = []) ∧
      (∀ n t, (trace n (t + 1)).length ≤ (trace n t).length + 1) ∧
      (∀ n, (trace n (steps n)).length = n ∧
        (trace n (steps n)).Nodup ∧
        ∀ p ∈ trace n (steps n), Nat.Prime p) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
        (steps n : ℝ) ≤ C * ((n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  sorry
end OMA.S_mo_76761
