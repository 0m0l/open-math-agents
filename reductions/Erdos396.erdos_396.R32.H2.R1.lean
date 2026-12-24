import OMAReductions.R_Erdos396_erdos_396_R32

namespace OMA.R_Erdos396_erdos_396_R32_H2_R1

/-- On this progression the small-prime part is fixed. Indeed for i ≤ k,
i+1 divides B!, so its p-adic order is strictly below that of n+1 for
p ≤ B. Subtracting i+1 from n+1 preserves the order of i+1. -/
def H1 : Prop :=
  ∀ k B n : ℕ, k < B → B < n → B.factorial ^ 2 ∣ n + 1 →
    ∀ p : ℕ, p.Prime → p ≤ B →
      (n.descFactorial (k + 1)).factorization p = (k + 1).factorial.factorization p

/-- Seek a block with squarefree part above B and one upper-half residue
at a higher prime power for each such prime. This sufficient condition
requires no counts of carries. The cutoff B can grow with the block. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B n : ℕ, max k 6 < B ∧ 3 * B < n ∧ B.factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → B < p → p ∣ n.descFactorial (k + 1) →
      ¬ p ^ 2 ∣ n.descFactorial (k + 1) ∧
      ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ n % (p ^ j) + n % (p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R32.H2 := by
  intro small blocks k
  obtain ⟨B, n, hb, hn, hfac, good⟩ := blocks k
  have bound (p : ℕ) (hp : p.Prime) (h : B < p)
      (hd : p ∣ n.descFactorial (k + 1)) :
      p ^ 2 ≤ 2 * n ∧ 0 < n.centralBinom.factorization p := by
    obtain ⟨j, hj, hc⟩ := (good p hp h hd).2
    have hpow : p ^ j ≤ 2 * n := by
      have := Nat.mod_le n (p ^ j)
      omega
    refine ⟨(Nat.pow_le_pow_right hp.pos hj).trans hpow, ?_⟩
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
    apply Finset.card_pos.mpr
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, hc⟩⟩
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt (by omega))
  have avoid (p : ℕ) (hp : p.Prime) (h : 2 * n < 5 * p) (hl : B < p) :
      ¬ p ∣ n.descFactorial (k + 1) := by
    intro hd
    have hs := (bound p hp hl hd).1
    nlinarith [show 6 < p by omega]
  refine ⟨n, by omega, ?_, ?_, ?_⟩
  · intro p hp _
    by_cases h : p ≤ B
    · rw [small k B n (by omega) (by omega) hfac p hp h]
      apply Nat.factorization_le_factorization_of_dvd_right _ (Nat.factorial_ne_zero _)
        (Nat.centralBinom_ne_zero n)
      exact dvd_trans (Nat.factorial_dvd_factorial (show k + 1 ≤ B by omega))
        (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (dvd_trans hfac (Nat.succ_dvd_centralBinom n)))
    · by_cases hd : p ∣ n.descFactorial (k + 1)
      · have nz : n.descFactorial (k + 1) ≠ 0 := by
          rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
          omega
        have hs := (good p hp (by omega) hd).1
        rw [hp.pow_dvd_iff_le_factorization nz] at hs
        have hc := (bound p hp (by omega) hd).2
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
  · intro p hp h _
    exact avoid p hp (by omega) (by omega)
  · intro p _ hp _ h
    exact avoid p hp h (by omega)

end OMA.R_Erdos396_erdos_396_R32_H2_R1
