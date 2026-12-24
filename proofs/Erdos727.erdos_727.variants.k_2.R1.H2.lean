import OMAReductions.R_Erdos727_erdos_727_variants_k_2_R1
import Mathlib

open Finset Nat in
theorem OMA.solution : OMA.R_Erdos727_erdos_727_variants_k_2_R1.H2 := by
  intro n hn
  have K (p : ℕ) (hp : p.Prime) : ((2 * n).choose n).factorization p = ((Ico 1 (log p (2 * n) + 1)).filter (fun i ↦ p ^ i ≤ 2 * (n % p ^ i))).card := by
    rw [factorization_choose hp (by omega) (lt_succ_self _)]
    simp [show 2 * n - n = n by omega, ← two_mul]
  dsimp only
  rw [← factorization_prime_le_iff_dvd (by positivity) (choose_pos (by omega)).ne']
  refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
  · have hq := prime_of_mem_primeFactors hp
    have h1 := h p hq
    simp only [Nat.factorization_pow, K p hq, Finsupp.smul_apply, smul_eq_mul] at h1
    exact ⟨(le_log_iff_pow_le hq.one_lt (by omega)).1 (h1.trans ((card_filter_le _ _).trans (by simp))), h1⟩
  · simp only [Nat.factorization_pow, K p hp, Finsupp.smul_apply, smul_eq_mul]
    by_cases hW : p ∈ ((n + 1) * (n + 2)).primeFactors
    · exact (h p hW).2
    · rw [factorization_eq_zero_of_not_dvd fun hd => hW (mem_primeFactors.2 ⟨hp, hd, by positivity⟩)]
      simp
