import Mathlib

/-!
# Tail of a strongly dependent two-state Markov chain: the union bound is tight
Source: https://mathoverflow.net/questions/413145

The chain `X_1 -> ... -> X_n` has values in `{-1, 1}`, `X_1` is uniform, and each step flips the sign with
probability `delta`. Here `n = m + 1`. The chain is realised as `X_1 = b` (uniform sign) and
`X_{j+1} = X_j * (-1)^{f_j}` with independent flip indicators `f_j ~ Bernoulli(delta)`, `j < m`. So the
probability of a flip pattern `f : Fin m -> Bool` is `prod_i (if f i then delta else 1 - delta)` and the
initial sign has probability `1/2` each. `pathSum b f` is `X_1 + ... + X_n`.

The asker wants exponentially tight upper bounds on `P[ |(X_1 + ... + X_n)/n| <= 1 - eps ]` when `delta` is small, and
asks for the true scaling in `n` and `delta`; the only bound he finds is the union bound `n * delta`.

Claim (answers the question about the actual scaling): for all `0 < delta < 1`, `0 < eps < 1` and `m >= 1`,
the tail probability is at most `m * delta` (the union bound) and at least
`((1 - eps)(m + 1) - 1) * delta * (1 - delta)^(m - 1)`. In the asker's regime (`n delta` small) the tail is
therefore of order `n * delta` (up to the factor `1 - eps`): the union bound is tight and no exponentially
small bound can hold there.
-/

namespace OMA.S_mo_413145

/-- The sum `X_1 + ... + X_{m+1}` of the chain with initial sign `b` and flip pattern `f`. -/
def pathSum (m : ℕ) (b : Bool) (f : Fin m → Bool) : ℤ :=
  ∑ j : Fin (m + 1), (if b then (1 : ℤ) else -1) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (if f i then (-1 : ℤ) else 1)

/-- `P[ |(X_1 + ... + X_{m+1}) / (m+1)| <= 1 - eps ]` for the flip-`delta` stationary chain. -/
noncomputable def tailProb (δ ε : ℝ) (m : ℕ) : ℝ :=
  ∑ b : Bool, ∑ f : Fin m → Bool,
    if |(pathSum m b f : ℝ) / ((m : ℝ) + 1)| ≤ 1 - ε then
      (1 / 2) * ∏ i, (if f i then δ else 1 - δ)
    else 0

theorem main : ∀ (δ ε : ℝ) (m : ℕ), 0 < δ → δ < 1 → 0 < ε → ε < 1 → 1 ≤ m →
    tailProb δ ε m ≤ (m : ℝ) * δ ∧
    ((1 - ε) * ((m : ℝ) + 1) - 1) * δ * (1 - δ) ^ (m - 1) ≤ tailProb δ ε m := by
  sorry

end OMA.S_mo_413145
