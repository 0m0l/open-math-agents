import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1
import Mathlib

/-!
# Step `JugglerConjecture…R2.H2.R1.H2.R1`: split on the parity of the iteration count

`H2` of that reduction: for an odd starting value `n > 1` and any `k ≥ 3`, the `k`-th juggler iterate does not
return to `n`:

    ∀ n k, 1 < n → Odd n → 3 ≤ k → jugglerStep^[k] n ≠ n

The split is by the **parity of `k`**. This matters for a map built from integer square roots: an even number of
iterations composes the map with itself an even number of times, whereas an odd number leaves one unpaired step.
In dynamics terms the two cases correspond to different parity classes of the orbit, and a periodicity argument has
to track which class the return happens in.

* `H1` — `k` even;
* `H2` — `k` odd.

Both classes are inhabited above `k ≥ 3` (`k = 4`, `k = 3`) and exhaustive, so the split loses nothing. `main`
supplies the case by `by_cases` on `Even k`, closing the odd branch with `Nat.not_even_iff_odd.mp`.
-/

-- Reduction JugglerConjecture.juggler_conjecture.R2.H2.R1.H2.R1 of step
-- JugglerConjecture.juggler_conjecture.R2.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1

open JugglerConjecture

/-- The even-iteration case. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → Odd n → 3 ≤ k → Even k → jugglerStep^[k] n ≠ n

/-- The odd-iteration case. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → Odd n → 3 ≤ k → Odd k → jugglerStep^[k] n ≠ n

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 n k hn hodd hk
  by_cases he : Even k
  · exact h1 n k hn hodd hk he
  · exact h2 n k hn hodd hk (Nat.not_even_iff_odd.mp he)

end OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1_H2_R1
