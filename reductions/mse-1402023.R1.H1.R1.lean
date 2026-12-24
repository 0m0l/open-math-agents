import OMAReductions.R_mse_1402023_R1
import Mathlib

/-! Split of the support statement by the prime: the prime 2 (where the claim is that
an even solution cannot have odd divisor sum) and the odd primes. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Even case: an even solution of the identity cannot have an odd divisor sum. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ∣ n → ¬ 2 ∣ σ 1 n →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) → False

/-- Odd case: every odd prime dividing a solution divides its divisor sum. -/
def H2 : Prop :=
  ∀ n p : ℕ, 0 < n → p.Prime → p ≠ 2 → p ∣ n →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) →
    p ∣ σ 1 n

theorem main : H1 → H2 → OMA.R_mse_1402023_R1.H1 := by
  intro h1 h2
  unfold OMA.R_mse_1402023_R1.H1
  intro n p hn hp hpn hid
  by_cases hp2 : p = 2
  · subst hp2
    by_contra hc
    exact h1 n hn hpn hc hid
  · exact h2 n p hn hp hp2 hpn hid

end OMA.R_mse_1402023_R1_H1_R1
