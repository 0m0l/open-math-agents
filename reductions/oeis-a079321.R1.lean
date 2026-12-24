import OMAStatements.S_oeis_a079321

-- Reduction oeis-a079321.R1 of A079321: Composite numbers of the form 1^1 * 2^2 * 3^3 * 4^4 * ... * n^n + 1.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split by size of n. The cases 4 ≤ n ≤ 24 are proved here outright: each value
-- 1^1 2^2 ... n^n + 1 has an explicit small prime factor (43, 17, 113, ..., 68399, ..., 31),
-- checked by the kernel. What remains is a finite range (H1, verified numerically on OEIS)
-- and the infinite tail (H2, the open core of the conjecture).

namespace OMA.R_oeis_a079321_R1

theorem notp_of {N p : ℕ} (h2 : 2 ≤ p) (hlt : p < N) (hd : N % p = 0) : ¬ N.Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hd) h2 hlt

/-- H1 (finite computation, known numerically): for 25 ≤ n ≤ 1000 the hyperfactorial plus one is
composite. OEIS A079321 (and its companion A002109, hyperfactorials) records that no primes other
than 2, 5, 109 occur in the sequence 1^1 2^2 ... n^n + 1 for n ≤ 1000. -/
def H1 : Prop :=
  ∀ n : ℕ, 25 ≤ n → n ≤ 1000 → ¬ (∏ k ∈ Finset.Icc 1 n, k ^ k + 1).Prime

/-- H2 (open core): for every n > 1000 the hyperfactorial plus one is composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ¬ (∏ k ∈ Finset.Icc 1 n, k ^ k + 1).Prime

/-- Explicit small prime factors of the first values (found by trial division). -/
theorem small_cert : ∀ n ∈ Finset.Icc 4 24,
    2 ≤ [43, 17, 113, 13, 13, 11, 11, 53, 17, 109, 31, 19, 61, 19, 19, 68399, 311, 23, 23, 29,
      31].getD (n - 4) 0 ∧
    [43, 17, 113, 13, 13, 11, 11, 53, 17, 109, 31, 19, 61, 19, 19, 68399, 311, 23, 23, 29,
      31].getD (n - 4) 0 < ∏ k ∈ Finset.Icc 1 n, k ^ k + 1 ∧
    (∏ k ∈ Finset.Icc 1 n, k ^ k + 1) %
      [43, 17, 113, 13, 13, 11, 11, 53, 17, 109, 31, 19, 61, 19, 19, 68399, 311, 23, 23, 29,
        31].getD (n - 4) 0 = 0 := by
  decide +kernel

theorem small (n : ℕ) (h3 : 3 < n) (h24 : n ≤ 24) :
    ¬ (∏ k ∈ Finset.Icc 1 n, k ^ k + 1).Prime := by
  obtain ⟨a, b, c⟩ := small_cert n (Finset.mem_Icc.mpr ⟨h3, h24⟩)
  exact notp_of a b c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a079321.main := by
  intro h1 h2 n hn
  by_cases hs : n ≤ 24
  · exact small n hn hs
  by_cases hm : n ≤ 1000
  · exact h1 n (by omega) hm
  · exact h2 n (by omega)

end OMA.R_oeis_a079321_R1
