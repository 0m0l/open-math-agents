import OMAReductions.R_mo_195250_R1

open OMA.S_mo_195250

theorem OMA.solution :
    OMA.R_mo_195250_R1.H1 := by
  rintro ⟨A, hA, hN⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨(A : ℝ) * (1 / Real.log 3 + 1 / Real.log 2), by positivity, fun N hN2 => ?_⟩
  obtain ⟨j, hj1, hjle, hodd⟩ := hN N hN2
  refine ⟨j, hj1, ?_, hodd⟩
  have hpow : (3 : ℝ) ^ Nat.log 3 N ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 (by omega)
  have hlog3_le : (Nat.log 3 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 3 := by
    rw [le_div_iff₀ hlog3]
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h
  have h1_le : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2, one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have hjR : (j : ℝ) ≤ (A : ℝ) * ((Nat.log 3 N : ℝ) + 1) := by exact_mod_cast hjle
  have hsum : (Nat.log 3 N : ℝ) + 1 ≤ (1 / Real.log 3 + 1 / Real.log 2) * Real.log (N : ℝ) := by
    linarith [show (1 / Real.log 3 + 1 / Real.log 2) * Real.log (N : ℝ) =
      Real.log (N : ℝ) / Real.log 3 + Real.log (N : ℝ) / Real.log 2 by ring]
  calc (j : ℝ) ≤ (A : ℝ) * ((Nat.log 3 N : ℝ) + 1) := hjR
    _ ≤ (A : ℝ) * ((1 / Real.log 3 + 1 / Real.log 2) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg A)
    _ = (A : ℝ) * (1 / Real.log 3 + 1 / Real.log 2) * Real.log (N : ℝ) := by ring
