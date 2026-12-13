import FormalConjectures.Wikipedia.ScholzConjecture
import Mathlib

-- Reduction ScholzConjecture.scholz_conjecture.R3 of step ScholzConjecture.scholz_conjecture
-- Credit: @Oceanswave

/-!
# Binary-Block Addition-Chain Upper Bound and Sub-Binary Reduction for Scholz's Conjecture

Applies optimal block-doubling addition chains (constructing all Mersenne blocks `2^(2^j) - 1`
for `0 ≤ j ≤ ⌊log₂ n⌋` in `2^e - 1 + e` steps and assembling the remaining set bits of `n` in
`2^b + 1` steps each) to separate Scholz's conjecture cleanly (orthogonal to `R1` and `R2`):
* `H1` states the unconditional binary-block Mersenne addition-chain bound: for all `n ≥ 1`,
  `additionChainLength (2 ^ n - 1) ≤ n - 1 + Nat.log 2 n + (n.bits.count true - 1)`.
* `H2` (open) restricts Scholz's conjecture to strictly sub-binary exponents `n` whose shortest
  addition chain strictly beats the standard binary chain `⌊log₂ n⌋ + ν₂(n) - 1`.
-/

namespace OMA.R_ScholzConjecture_scholz_conjecture_R3

open ScholzConjecture

/-- `H1` (Universal binary-block Mersenne addition-chain upper bound): for all `n ≥ 1`,
`ℓ(2^n - 1) ≤ n - 1 + ⌊log₂ n⌋ + (ν₂(n) - 1)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    additionChainLength (2 ^ n - 1) ≤ n - 1 + Nat.log 2 n + (n.bits.count true - 1)

/-- `H2` (open): Scholz's conjecture restricted to strictly sub-binary exponents `n` whose
optimal addition chain is strictly shorter than the binary chain `⌊log₂ n⌋ + ν₂(n) - 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    additionChainLength n < Nat.log 2 n + (n.bits.count true - 1) →
    additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n

theorem main : H1 → H2 → type_of% @ScholzConjecture.scholz_conjecture := by
  intro h1 h2 n hn
  by_cases hsub : additionChainLength n < Nat.log 2 n + (n.bits.count true - 1)
  · exact h2 n hn hsub
  · have hblk := h1 n hn
    omega

end OMA.R_ScholzConjecture_scholz_conjecture_R3
