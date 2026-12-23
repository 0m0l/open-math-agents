import OMAReductions.R_OeisA34693_a_unbounded_R1
import Mathlib

namespace OeisA34693R1H1

open OeisA34693

private theorem solve_H1 : OMA.R_OeisA34693_a_unbounded_R1.H1 := by
  intro hcore ⟨M, hM⟩
  obtain ⟨C, hMC⟩ := exists_nat_gt (max M 0)
  obtain ⟨n, hn16, hlt⟩ := hcore C
  let L : ℕ := Nat.log 2 n
  let L' : ℕ := Nat.log 2 (L + 1)
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_n_lt : Real.log (n : ℝ) < ((L + 1 : ℕ) : ℝ) := by
    have hpow : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have h1 := Real.log_lt_log hn_pos hpow
    rw [Real.log_pow] at h1
    have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hlog_n_gt1 : 1 < Real.log (n : ℝ) := by
    have he_lt : Real.exp 1 < (n : ℝ) := by
      have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      linarith
    exact (Real.lt_log_iff_exp_lt hn_pos).mpr he_lt
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by linarith
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_n_gt1
  have hloglog_lt : Real.log (Real.log (n : ℝ)) < ((L' + 1 : ℕ) : ℝ) := by
    have h1 : Real.log (Real.log (n : ℝ)) < Real.log ((L + 1 : ℕ) : ℝ) :=
      Real.log_lt_log hlog_n_pos hlog_n_lt
    have hpow : ((L + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (L' + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L + 1)
    have h2 := Real.log_lt_log (by positivity : (0 : ℝ) < ((L + 1 : ℕ) : ℝ)) hpow
    rw [Real.log_pow] at h2
    have hL'1_pos : (0 : ℝ) < ((L' + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hprod_lt : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) <
      ((L + 1 : ℕ) : ℝ) * ((L' + 1 : ℕ) : ℝ) :=
    mul_lt_mul'' hlog_n_lt hloglog_lt hlog_n_pos.le hloglog_pos.le
  have hC_lt : (C : ℝ) * (((L + 1 : ℕ) : ℝ) * ((L' + 1 : ℕ) : ℝ)) < (a n : ℝ) := by
    exact_mod_cast hlt
  have hbound : (a n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ M :=
    hM ⟨n, rfl⟩
  have hdenom_pos : 0 < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
    mul_pos hlog_n_pos hloglog_pos
  have hgt : (C : ℝ) < (a n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [lt_div_iff₀ hdenom_pos]
    have hC_nonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
    have hmul : (C : ℝ) * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        (C : ℝ) * (((L + 1 : ℕ) : ℝ) * ((L' + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod_lt.le hC_nonneg
    linarith
  have hM_le : M ≤ max M 0 := le_max_left M 0
  linarith

end OeisA34693R1H1

theorem OMA.solution : OMA.R_OeisA34693_a_unbounded_R1.H1 :=
  OeisA34693R1H1.solve_H1
