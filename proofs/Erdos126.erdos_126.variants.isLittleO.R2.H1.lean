import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R2.H1 := fun h f hf =>
    Asymptotics.isLittleO_iff.2 fun c hc => by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  obtain ⟨N, hN⟩ := h f hf (m + 1) m.succ_pos
  filter_upwards [Filter.eventually_ge_atTop (max N 2)] with n hn
  have h0 : 0 < Real.log n := Real.log_pos (by norm_cast; omega)
  have h1 := Real.log_le_log (pow_pos (by norm_cast; omega) _)
    (mod_cast hN n (by omega) : (n : ℝ) ^ ((m + 1) * f n) ≤ 2 ^ n)
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  rw [div_lt_iff₀ (by positivity)] at hm
  rw [Real.norm_natCast, Real.norm_of_nonneg (div_nonneg n.cast_nonneg h0.le), mul_div_assoc', le_div_iff₀ h0]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, Real.log_two_lt_d9, mul_nonneg hc.le n.cast_nonneg,
    mul_le_mul_of_nonneg_left hm.le (mul_nonneg (f n).cast_nonneg h0.le)]
