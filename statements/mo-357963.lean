import Mathlib

/-!
# Iteration of a primeness-measuring function (Question 2: no positive cycles)

For `n ∈ ℕ` let `δ(n)` be the number of ordered pairs `(a, b)` with `1 < a < n`, `1 < b < n`,
and `n ∣ a * b`, and let `D(n)` be the sequence obtained by iterating `δ` from `n`.

Question 2 of MathOverflow 357963 asks whether there exists `n > 0` such that `D(n)` is
periodic (with the author expecting a negative answer). This statement formalizes the negative
answer: for every `n > 0` and every period `k > 0`, `δ^[k] n ≠ n`.

Source: https://mathoverflow.net/questions/357963
-/

namespace OMA.S_mo_357963

/-- `δ(n)`: the number of ordered pairs `(a, b)` with `1 < a < n`, `1 < b < n`, `n ∣ a * b`. -/
def delta (n : ℕ) : ℕ :=
  ((Finset.Ioo 1 n ×ˢ Finset.Ioo 1 n).filter (fun p : ℕ × ℕ => n ∣ p.1 * p.2)).card

theorem main : ∀ n k : ℕ, 0 < n → 0 < k → delta^[k] n ≠ n := by
  sorry

end OMA.S_mo_357963
