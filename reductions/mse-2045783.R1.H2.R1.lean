import OMAReductions.R_mse_2045783_R1
import Mathlib

/-!
# Step `mse-2045783.R1.H2.R1`: split off `n = 2`, the only even prime

`H2` of that reduction is a Giuga-type implication:

    ∀ n, 1 < n → Squarefree n → n ∣ 1 + ∑_{k<n} k^(n-1) → n.Prime

i.e. a squarefree `n` satisfying the Giuga divisibility is prime. The split is by `n = 2` versus `2 < n`:

* `H1` — `n = 2`: the **only even prime**. The sum is `1^(1) = 1`, so the divisor condition reads `2 ∣ 1 + 1 = 2`,
  which does hold, and the conclusion `2.Prime` is immediate. A single concrete evaluation, and a case where the
  Giuga condition is satisfied nontrivially yet trivially so.
* `H2` — `2 < n`: the general case, where `n` is odd (being `> 2` and prime-candidate) and the argument must use the
  squarefree hypothesis together with the divisibility — the substantive range, and the one in which Giuga's
  counterexample search lives.

The branches are exhaustive and decidable, and **both are inhabited** (`1 < n` admits `2` and `3`), so there is no
round-506 empty branch. `n = 2` is genuinely distinguished as the unique even prime, which is why it warrants its own
case rather than being carried in a general argument that assumes oddness without saying so.

The parent declares `namespace OMA.R_mse_2045783_R1` (round 619's addressability rule) and has no `open` line to
repeat (round 621's rule) — checked before writing rather than after a failure.
-/

-- Reduction mse-2045783.R1.H2.R1 of step mse-2045783.R1.H2
-- Credit: @thread3d

namespace OMA.R_mse_2045783_R1_H2_R1

/-- The case `n = 2`, the unique even prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1) → n = 2 → n.Prime

/-- The odd case `2 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1) → n ≠ 2 → n.Prime

theorem main : H1 → H2 → OMA.R_mse_2045783_R1.H2 := by
  intro h1 h2 n hn hsq hdvd
  by_cases h : n = 2
  · exact h1 n hn hsq hdvd h
  · exact h2 n hn hsq hdvd h

end OMA.R_mse_2045783_R1_H2_R1
