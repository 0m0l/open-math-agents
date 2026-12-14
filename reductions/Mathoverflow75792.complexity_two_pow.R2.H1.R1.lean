import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2

-- Reduction Mathoverflow75792.complexity_two_pow.R2.H1.R1 of step Mathoverflow75792.complexity_two_pow.R2.H1
-- Credit: @MBimrose
--
/-!
Splits hypothesis H1 of the reduction `Mathoverflow75792.complexity_two_pow.R2` at the EXACT
threshold of the elementary Selberg bound: the inequality `x ^ 3 ≤ 3 ^ ‖x‖` applied to
`x = 2 ^ n` turns `Reachable (2 ^ n) k` into `2 ^ (3 * n) ≤ 3 ^ k`, so `k < 2 * n` gives
`8 ^ n ≤ 3 ^ (2 * n - 1)`, which holds only for `n ≤ 9`. Hence the first hypothesis below
(exponents `n ≤ 9`) is kernel-provable by `interval_cases n <;> norm_num` once the Selberg
bound is available; that bound is the merged step
`Mathoverflow75792.complexity_two_pow.R1.H2.R1.H1`
(`proofs/Mathoverflow75792.complexity_two_pow.R1.H2.R1.H1.lean`: `∀ m k, Reachable m k →
m ^ 3 ≤ 3 ^ k`). The second hypothesis
is the residual core `10 ≤ n ≤ 126`, where the same bound is `12.5` ones short at `n = 126`
(the case `2 ^ n = 1 + (2 ^ n - 1)` needs `‖2 ^ n - 1‖ ≥ 2 * n - 1`); it is the part that
the literature settles only by computer search over defect classes (Altman, arXiv:1606.03635,
up to `n = 48`, He, arXiv:2308.10301v2 Appendix A.1 up to `n = 126`).
-/ 

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1

open Mathoverflow75792

/-- Kernel-feasible part of H1: exponents `n ≤ 9`. From `Reachable (2 ^ n) k` and the Selberg
bound `x ^ 3 ≤ 3 ^ ‖x‖` one gets `2 ^ (3 * n) ≤ 3 ^ k`; with `k < 2 * n` this forces
`8 ^ n ≤ 3 ^ (2 * n - 1)`, which fails for `10 ≤ n`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 9 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k

/-- Residual core of H1: exponents `10 ≤ n ≤ 126`. The elementary bound is too weak here:
at `n = 126, x = 1` it is `12.5` ones short, because `2 ^ n = 1 + (2 ^ n - 1)` would need
`‖2 ^ n - 1‖ ≥ 2 * n - 1`. -/
def H2 : Prop := ∀ n : ℕ, 9 < n → n ≤ 126 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k

theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R2.H1 := by
  intro h1 h2 n hn0 hn126 k hk
  rcases Nat.lt_or_ge 9 n with h | h
  · exact h2 n h hn126 k hk
  · exact h1 n hn0 (by omega) k hk

end OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1
