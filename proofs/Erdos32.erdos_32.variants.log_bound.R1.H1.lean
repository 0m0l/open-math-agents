import OMAReductions.R_Erdos32_erdos_32_variants_log_bound_R1

open Filter Asymptotics
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos32_erdos_32_variants_log_bound_R1.H1 := by
  rintro ⟨A, C, N₀, _hC1, hcov, hcard⟩
  refine ⟨A, eventually_atTop.mpr ⟨N₀, hcov⟩, ?_⟩
  rw [Asymptotics.isBigO_iff]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(C : ℝ) / Real.log 2, eventually_atTop.mpr ⟨max N₀ 2, fun N hN => ?_⟩⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogN]
  have hpow : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast hpow
  have hle_log : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at h
  have hnat : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hle_log
  have hcardR : (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) ≤ (C : ℝ) * (Nat.log 2 N : ℝ) := by
    exact_mod_cast hcard N hN0
  calc (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)
      ≤ (C : ℝ) * (Nat.log 2 N : ℝ) := hcardR
    _ ≤ (C : ℝ) * (Real.log (N : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hnat (Nat.cast_nonneg C)
    _ = (C : ℝ) / Real.log 2 * Real.log (N : ℝ) := by ring
