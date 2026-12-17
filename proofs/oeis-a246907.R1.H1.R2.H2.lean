import OMAReductions.R_oeis_a246907_R1_H1_R2

open ArithmeticFunction

private def sigmaFast (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.primeFactorsList.count p + 1), p ^ i

private theorem sigmaFast_eq (n : ℕ) : sigmaFast n = sigma 1 n := by
  by_cases hn : n = 0
  · simp [sigmaFast, hn]
  · rw [sigmaFast, if_neg hn, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simp only [Nat.primeFactorsList_count_eq, mul_one]

private def valid (s : ℕ) : Prop :=
  Odd s → 3 ∣ sigmaFast (s ^ 2) →
  2 ≤ sigmaFast (s ^ 2) / 3 →
  let n := sigmaFast (s ^ 2) / 3
  n + sigmaFast n ≠ s ^ 2

private instance (s : ℕ) : Decidable (valid s) := by
  unfold valid
  infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem checkedBlocks (b : ℕ) (hb : b < 41) :
    ∀ r : Fin 25, valid (b * 25 + r.val) := by
  interval_cases b <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a246907_R1_H1_R2.H2 := by
  intro s hs
  let r : Fin 25 := ⟨s % 25, Nat.mod_lt s (by decide)⟩
  have h := checkedBlocks (s / 25) (by omega) r
  have he : s / 25 * 25 + r.val = s := by
    dsimp [r]
    omega
  rw [he] at h
  simpa only [valid, sigmaFast_eq] using h
