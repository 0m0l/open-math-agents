import OMAStatements.S_oeis_a280801

/-!
# Reduction oeis-a280801.R1

For `n = 1`, `φ(3) = 2 = (2·1)^1` (proved here). In general `k = 1` works whenever `2n + 1` is prime
(`φ(2n+1) = 2n`); the remaining `n` are split by parity, since for odd `n` the power `(2n)^k` has 2-adic
valuation exactly `k`, while for even `n` it is at least `2k`:

* `H1`: odd `n ≥ 3`;
* `H2`: even `n`.
-/

namespace OMA.R_oeis_a280801_R1

/-- Odd `n ≥ 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 2 = 1 → ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * n) ^ k

/-- Even `n ≥ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 2 = 0 → ∃ k m : ℕ, 0 < k ∧ Nat.totient m = (2 * n) ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280801.main := by
  intro h1 h2 n hn
  rcases (by omega : n = 1 ∨ (3 ≤ n ∧ n % 2 = 1) ∨ (2 ≤ n ∧ n % 2 = 0)) with rfl | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨1, 3, Nat.one_pos, by rw [Nat.totient_prime Nat.prime_three]; norm_num⟩
  · exact h1 n a b
  · exact h2 n a b

end OMA.R_oeis_a280801_R1
