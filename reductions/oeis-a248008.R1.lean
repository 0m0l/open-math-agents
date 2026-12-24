import OMAStatements.S_oeis_a248008

-- Reduction oeis-a248008.R1 of A248008: Least positive integer m such that m + n divides sigma(m*n), where sigma(k) denotes the sum of all positive divisors of k.
-- Credit: @Alexander39t51
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Two constructions of the witness `m`, and the remaining core.

* H1 (coprime divisor of `σ n`): if `D > n` is coprime to `n` and divides `σ n`, then `m = D - n`
  works, since `gcd (m, n) = 1` gives `σ (m n) = σ m · σ n`. This covers every `n > 1` with
  `gcd (n, σ n) = 1`, and about 35% of all `n ≤ 10^5`.
* H2 (prime witness): if `p` is a prime not dividing `n` and `p + n ∣ (n - 1) σ n`, then `m = p`
  works, since `σ (p n) = (p + 1) σ n = (p + n) σ n - (n - 1) σ n`.
* H3 (core): the `n` covered by neither construction (292 of the `n < 3000`, starting
  6, 12, 14, 18, 24, 28, 30, 42, 62, …). -/

namespace OMA.R_oeis_a248008_R1

open ArithmeticFunction

def H1 : Prop := ∀ n D : ℕ, n < D → Nat.Coprime D n → D ∣ sigma 1 n →
  ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n)

def H2 : Prop := ∀ n p : ℕ, 1 ≤ n → p.Prime → ¬ p ∣ n → p + n ∣ (n - 1) * sigma 1 n →
  ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n)

def H3 : Prop := ∀ n : ℕ, 1 ≤ n →
  (∀ D : ℕ, n < D → Nat.Coprime D n → ¬ D ∣ sigma 1 n) →
  (∀ p : ℕ, p.Prime → ¬ p ∣ n → ¬ p + n ∣ (n - 1) * sigma 1 n) →
  ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a248008.main := by
  intro h1 h2 h3 n hn
  by_cases hA : ∃ D : ℕ, n < D ∧ Nat.Coprime D n ∧ D ∣ sigma 1 n
  · obtain ⟨D, hD, hc, hd⟩ := hA
    exact h1 n D hD hc hd
  by_cases hB : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n ∧ p + n ∣ (n - 1) * sigma 1 n
  · obtain ⟨p, hp, hpn, hd⟩ := hB
    exact h2 n p hn hp hpn hd
  push_neg at hA hB
  exact h3 n hn (fun D h1 h2 h3 => hA D h1 h2 h3) (fun p h1 h2 h3 => hB p h1 h2 h3)

end OMA.R_oeis_a248008_R1
