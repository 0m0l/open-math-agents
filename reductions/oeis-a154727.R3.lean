import OMAStatements.S_oeis_a154727

/-!
# A154727 via complementary Möbius sums
Credit: @teamwong111

Write q = 2n - p with p a prime below n. Restrict to squarefree q so that
the von Mangoldt weight detects primes exactly. Split the divisor sum for
that weight at Y = n^(2/5) and pair the large divisors with their complements.
The first estimate uses moduli below Y and coefficients independent of p.
The second asks for cancellation with the extra sign μ(q), with moduli
below q/Y. Both are one-sided estimates. Neither is assumed to be known.
-/

namespace OMA.R_oeis_a154727_R3

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Lower bound for the logarithmically weighted small divisors. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    (n : ℝ) / (2 * Real.log n) <
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ Squarefree (2 * n - p)),
        ∑ d ∈ (2 * n - p).divisors,
          (μ d : ℝ) * max (2 * Real.log n / 5 - Real.log d) 0

/-- Upper bound for the sum twisted by the Möbius function of the complement. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    (∑ p ∈ (range n).filter (fun p => p.Prime ∧ Squarefree (2 * n - p)),
       let q := 2 * n - p
       (μ q : ℝ) * ∑ d ∈ q.divisors,
         (μ d : ℝ) * max (Real.log q - 2 * Real.log n / 5 - Real.log d) 0) <
      (n : ℝ) / (2 * Real.log n)

/-- On a squarefree integer, the signs of complementary divisors differ by μ(q). -/
lemma complementary_sign {q d : ℕ} (hs : Squarefree q) (hd : d ∣ q) :
    (μ q : ℝ) * (μ (q / d) : ℝ) = (μ d : ℝ) := by
  have he := Nat.mul_div_cancel' hd
  have hc : d.Coprime (q / d) := Nat.coprime_of_squarefree_mul (by rwa [he])
  have hm : μ q = μ d * μ (q / d) :=
    (congrArg moebius he.symm).trans (isMultiplicative_moebius.map_mul_of_coprime hc)
  have hsq := moebius_sq_eq_one_of_squarefree (hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [hm, Int.cast_mul, mul_assoc, ← sq, ← Int.cast_pow, hsq, Int.cast_one, mul_one]

/-- Exact identity for any log cutoff u. After reindexing the second sum,
the two positive parts recombine to u - log d. The constant term vanishes. -/
lemma paired_sum {q : ℕ} (hq : 1 < q) (hs : Squarefree q) (u : ℝ) :
    (∑ d ∈ q.divisors, (μ d : ℝ) * max (u - Real.log d) 0) -
      (μ q : ℝ) * (∑ d ∈ q.divisors,
        (μ d : ℝ) * max (Real.log q - u - Real.log d) 0) = vonMangoldt q := by
  have hz : (∑ d ∈ q.divisors, (μ d : ℝ)) = 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply_ne hq.ne', Int.cast_zero]
  have hl : (∑ d ∈ q.divisors, (μ d : ℝ) * Real.log d) = -vonMangoldt q :=
    sum_moebius_mul_log_eq
  rw [← Nat.sum_div_divisors q (fun d => (μ d : ℝ) * max (Real.log q - u - Real.log d) 0),
    Finset.mul_sum, ← sum_sub_distrib]
  calc
    _ = ∑ d ∈ q.divisors, (μ d : ℝ) * (u - Real.log d) := by
      apply sum_congr rfl
      intro d hd
      have hdq := Nat.dvd_of_mem_divisors hd
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← mul_assoc, complementary_sign hs hdq, Nat.cast_div hdq hd0,
        Real.log_div hq0 hd0, ← mul_sub]
      congr 1
      rcases le_total u (Real.log d) with h | h
      · rw [max_eq_right (by linarith : u - Real.log d ≤ 0), max_eq_left (by linarith)]
        ring
      · rw [max_eq_left (by linarith : 0 ≤ u - Real.log d), max_eq_right (by linarith)]
        ring
    _ = vonMangoldt q := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← Finset.sum_mul, hz, hl, zero_mul, zero_sub, neg_neg]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a154727.main := by
  intro lower upper n hn
  by_cases h : 8 ≤ n
  · obtain ⟨p, hp, hgap⟩ := Finset.exists_lt_of_sum_lt ((upper n h).trans (lower n h))
    obtain ⟨hpn, hprime, hs⟩ := mem_filter.mp hp
    have hlt := mem_range.mp hpn
    have hpos : 0 < vonMangoldt (2 * n - p) := by
      rw [← paired_sum (by omega) hs (2 * Real.log n / 5)]
      exact sub_pos.mpr hgap
    have hq := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, vonMangoldt_pos_iff.mp hpos⟩
    exact ⟨p, 2 * n - p, hprime, hq, hlt, by omega, by omega⟩
  · have hle : n ≤ 7 := by omega
    interval_cases n
    · exact ⟨3, 5, by decide⟩
    · exact ⟨3, 7, by decide⟩
    · exact ⟨5, 7, by decide⟩
    · exact ⟨3, 11, by decide⟩

end OMA.R_oeis_a154727_R3
