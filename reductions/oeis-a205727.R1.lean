import OMAStatements.S_oeis_a205727

-- Reduction oeis-a205727.R1 of A205727: every j > 2 has k <= j with j^2 - k^2 an odd semiprime.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A205727 from Goldbach's conjecture

If `2 j = p + q` with primes `p ≤ q`, then `k = j - p` gives `j ^ 2 - k ^ 2 = p * q`. For `j > 2`
neither prime is `2` (the other would be even and at least `4`), so `p * q` is an odd semiprime.
Hence the statement follows from Goldbach's conjecture, which is split by size:

* `H1` is the open core: Goldbach for even `n ≥ 10 ^ 4`.
* `H2` is a finite check: Goldbach for even `2 < n < 10 ^ 4`.

The statement is weaker than Goldbach: `k = j - 1` also works whenever `2 j - 1` is an odd
semiprime.
-/

namespace OMA.R_oeis_a205727_R1

open OMA.S_oeis_a205727

/-- Open core: Goldbach's conjecture for even `n ≥ 10 ^ 4`. -/
def H1 : Prop := ∀ n : ℕ, 10 ^ 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- Finite check: Goldbach's conjecture for even `2 < n < 10 ^ 4`. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → n < 10 ^ 4 → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205727.main := by
  intro h1 h2 j hj
  have gb : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * j := by
    rcases Nat.lt_or_ge (2 * j) (10 ^ 4) with h | h
    · exact h2 (2 * j) (by omega) h ⟨j, by ring⟩
    · exact h1 (2 * j) h ⟨j, by ring⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := gb
  have odd_of : ∀ a b : ℕ, a.Prime → b.Prime → a + b = 2 * j → Odd a := by
    intro a b ha hb hab
    rcases ha.eq_two_or_odd' with h | h
    · exfalso
      subst h
      have hbe : b = 2 * (j - 1) := by omega
      rw [hbe] at hb
      exact Nat.not_prime_mul (by norm_num) (by omega) hb
    · exact h
  have hpo := odd_of p q hp hq hpq
  have hqo := odd_of q p hq hp (by omega)
  have fin : ∀ a b : ℕ, a.Prime → b.Prime → Odd a → Odd b → a ≤ b → a + b = 2 * j →
      ∃ k : ℕ, k ≤ j ∧ OddSemiprime (j ^ 2 - k ^ 2) := by
    intro a b ha hb hao hbo hab hsum
    refine ⟨j - a, by omega, a, b, ha, hb, hao, hbo, ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = a + k := ⟨j - a, by omega⟩
    have hb' : b = a + 2 * k := by omega
    subst hb'
    apply Nat.sub_eq_of_eq_add
    have : a + k - a = k := by omega
    rw [this]
    ring
  rcases Nat.le_total p q with h | h
  · exact fin p q hp hq hpo hqo h hpq
  · exact fin q p hq hp hqo hpo h (by omega)

end OMA.R_oeis_a205727_R1
