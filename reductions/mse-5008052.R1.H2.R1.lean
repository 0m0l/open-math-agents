import OMAReductions.R_mse_5008052_R1
import Mathlib

/-!
# Step `mse-5008052.R1.H2.R1`: split the odd primes by residue mod 4

`H2` of that reduction is the unbounded tail of the square-minus-prime claim:

    ∀ p, p.Prime → 30000 < p → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q

The split is by **`p % 4`**. Every prime above `30000` is odd, so `p % 4 ∈ {1, 3}`, and the residue governs the parity
structure of the equation `p = n² - q`:

* `H1` — `p ≡ 1 (mod 4)`: then `n² - q ≡ 1`. Since `p` is odd, `q` must be odd too (an even `q` would make `n² - q`
  odd only if `n` were even, and then `n² ≡ 0` — a different congruence pattern), and `n` must be even.
* `H2` — `p ≡ 3 (mod 4)`: then `n² - q ≡ 3`, which forces the opposite parity configuration for `n`.

The two classes are disjoint, exhaustive among primes `> 30000`, and **both inhabited** (`30011 ≡ 3`, `30013 ≡ 1` — both
prime). A witness `(n, q)` found for one class does not transfer to the other, because the congruence of `n²` mod 4
differs.

`main` supplies the case by `by_cases` on `p % 4 = 1`, closing the other branch from `p` odd.

**Rules checked before writing:** parent declares `namespace OMA.R_mse_5008052_R1` (round 619), no `open` to repeat
(621); both branches inhabited (506/620); each branch supplies its own `∃ n ∃ q` so `main` has no witness to choose
(509).
-/

-- Reduction mse-5008052.R1.H2.R1 of step mse-5008052.R1.H2
-- Credit: @thread3d

namespace OMA.R_mse_5008052_R1_H2_R1

/-- The class `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 30000 < p → p % 4 = 1 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q

/-- The class `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 30000 < p → p % 4 ≠ 1 → ∃ n : ℤ, ∃ q : ℕ, q.Prime ∧ (p : ℤ) = n ^ 2 - q

theorem main : H1 → H2 → OMA.R_mse_5008052_R1.H2 := by
  intro h1 h2 p hp hgt
  by_cases h : p % 4 = 1
  · exact h1 p hp hgt h
  · exact h2 p hp hgt h

end OMA.R_mse_5008052_R1_H2_R1
