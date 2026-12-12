import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R2

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R2

open scoped Classical
open Finset

/-- Unshifted semiprime estimate. The expected leading constant is
the integral of 1/(t(1-t)) from 1/3 to 1/2, namely log 2. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ N : ℕ, A ≤ N →
    ((((Icc ((N + 2) / 2) N).filter fun q =>
    ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧
      2 * N < r ^ 3 ∧ r ≤ s ∧ 2 * q - 1 = r * s)).card : ℝ) ≤ 71 / 100 * ((N : ℝ) / Real.log N)

/-- One-sided cancellation for the centered prime weight on the sequence.
The centering 2/3 is slightly above the predicted product of local
factors 1 - 1/(p-1)^2 over odd primes p. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    (∑ q ∈ ((Icc ((N + 2) / 2) N).filter fun q =>
    ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧
      2 * N < r ^ 3 ∧ r ≤ s ∧ 2 * q - 1 = r * s), ((if Nat.Prime q then Real.log q else 0) - 2 / 3)) ≤
      1 / 100 * ((N : ℝ) / Real.log N)

/-- Uniform cost of removing the logarithmic weight on the upper half interval. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, C ≤ N → ∀ q : ℕ, (N + 2) / 2 ≤ q →
    49 / 50 * Real.log N ≤ Real.log q

theorem log_bound : H3 := by
  refine ⟨2 ^ 50, ?_⟩
  intro N hN q hq
  have hpos : 0 < N := lt_of_lt_of_le (by decide) hN
  have hqp : 0 < q := by omega
  have hpow : (2 : ℝ) ^ 50 ≤ N := by exact_mod_cast hN
  have hd : (N : ℝ) ≤ 2 * q := by exact_mod_cast (show N ≤ 2 * q by omega)
  have h := Real.log_le_log (by positivity) hpow
  have k := Real.log_le_log (by positivity) hd
  rw [Real.log_pow] at h
  rw [Real.log_mul (by norm_num) (by positivity)] at k
  norm_num at h
  linarith

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2.H3 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩ ⟨C, hc⟩
  refine ⟨A + B + C + 2, ?_⟩
  intro N hN
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hn : 0 < N := by omega
  have hp : 0 < (N : ℝ) / Real.log N := by positivity
  have a := ha N (by omega)
  have b := hb N (by omega)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at b
  let supportSet := fun N : ℕ => (Icc ((N + 2) / 2) N).filter fun q =>     ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧       2 * N < r ^ 3 ∧ r ≤ s ∧ 2 * q - 1 = r * s
  let weight := fun q : ℕ => if Nat.Prime q then Real.log q else 0
  let S := (supportSet N).filter Nat.Prime
  have hw : (S.card : ℝ) * (49 / 50 * Real.log N) ≤ ∑ q ∈ supportSet N, weight q := by
    unfold weight
    rw [← sum_filter]
    change _ ≤ ∑ q ∈ S, Real.log q
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro q hq
    exact hc N (by omega) q (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have he : S = (Icc ((N + 2) / 2) N).filter (fun q =>
      Nat.Prime q ∧ ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧
        2 * N < r ^ 3 ∧ r ≤ s ∧ 2 * q - 1 = r * s) := by
    unfold S supportSet
    rw [filter_filter]
    simp only [and_comm]
  rw [← he, pow_two, ← div_div]
  apply (lt_div_iff₀ hlog).2
  rw [mul_div_assoc]
  linarith

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H3_R2
