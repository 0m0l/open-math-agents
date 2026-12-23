import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1

/-!
# Polynomial decay bound for subexponential log-power weights

For `c > 0` and `η > 0`, `exp (-c * (log (j + 1)) ^ (1 + η)) * (j + 1) ^ 4` is bounded
uniformly over all `j : ℕ` by `exp (4 * max 1 ((4 / c) ^ (1 / η)))`.
-/

-- Credit: @longvvy

namespace OMA.Proof.Erdos142_lower_R99_H1_R2_H1_R2_H1_R1_H2

open Real

theorem solution_H2 :
    OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1.H2 := by
  intro c η hc hη
  let L₀ : ℝ := max 1 ((4 / c) ^ (1 / η))
  refine ⟨exp (4 * L₀), (exp_pos _).le, ?_⟩
  intro j
  let x : ℝ := (j : ℝ) + 1
  have hx1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hx0 : 0 < x := by linarith
  let L : ℝ := log x
  have hL0 : 0 ≤ L := log_nonneg hx1
  have hx4 : x ^ 4 = exp (4 * L) := by
    calc
      x ^ 4 = (exp L) ^ (4 : ℕ) := by rw [exp_log hx0]
      _ = exp ((4 : ℕ) * L) := (exp_nat_mul L 4).symm
      _ = exp (4 * L) := by norm_num
  rw [le_div_iff₀ (pow_pos hx0 4), hx4, ← exp_add]
  apply exp_le_exp.mpr
  have hL₀_ge1 : 1 ≤ L₀ := le_max_left _ _
  by_cases hle : L ≤ L₀
  · have hrpow : 0 ≤ L ^ (1 + η) := rpow_nonneg hL0 _
    have hmul : 0 ≤ c * L ^ (1 + η) := mul_nonneg hc.le hrpow
    linarith
  · have hgt : L₀ < L := lt_of_not_ge hle
    have hL_pos : 0 < L := lt_of_lt_of_le (by linarith) hgt.le
    have hbase : (4 / c) ^ (1 / η) ≤ L := (le_max_right _ _).trans hgt.le
    have hrpow_η : 4 / c ≤ L ^ η := by
      have h1 := rpow_le_rpow (by positivity) hbase hη.le
      rwa [← rpow_mul (by positivity), one_div_mul_cancel hη.ne', rpow_one] at h1
    have h4c : 4 ≤ c * L ^ η := by linarith [(div_le_iff₀ hc).mp hrpow_η]
    have h4L : 4 * L ≤ c * L ^ (1 + η) := by
      have hmul := mul_le_mul_of_nonneg_right h4c hL_pos.le
      have hadd : L ^ (1 + η) = L * L ^ η := by
        rw [rpow_add hL_pos, rpow_one]
      calc
        4 * L ≤ c * L ^ η * L := hmul
        _ = c * (L * L ^ η) := by ring
        _ = c * L ^ (1 + η) := by rw [← hadd]
    linarith

end OMA.Proof.Erdos142_lower_R99_H1_R2_H1_R2_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1.H2 :=
  OMA.Proof.Erdos142_lower_R99_H1_R2_H1_R2_H1_R1_H2.solution_H2
