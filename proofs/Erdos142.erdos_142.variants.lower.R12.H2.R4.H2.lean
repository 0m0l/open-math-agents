import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R4
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R4.H2 := by
  intro C ε hC hε
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp hlog
  filter_upwards [hpow.eventually_ge_atTop (2 * C), Filter.eventually_ge_atTop 2] with N hce hN2
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  refine ⟨p, 1, hp, by omega, le_rfl, by omega, ?_⟩
  have hNr1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hLNpos : 0 < Real.log (N : ℝ) := Real.log_pos hNr1
  have hLNnonneg : 0 ≤ Real.log (N : ℝ) := hLNpos.le
  have hpgeN : (N : ℝ) ≤ p := by exact_mod_cast hlt.le
  have hpge1 : (1 : ℝ) < p := lt_of_lt_of_le hNr1 hpgeN
  have hLPpos : 0 < Real.log (p : ℝ) := Real.log_pos hpge1
  have hlogle : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by positivity) hpgeN
  have hp2 : (p : ℝ) ≤ 2 * N := by exact_mod_cast hle
  have hsplit : Real.log (N : ℝ) ^ (1 + 2 * ε) =
      Real.log (N : ℝ) ^ ε * Real.log (N : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_add hLNpos]
    ring_nf
  have hfnonneg : 0 ≤ Real.log (N : ℝ) ^ (1 + ε) := by positivity
  have hkeyN : 2 * C * Real.log (N : ℝ) ^ (1 + ε) ≤
      Real.log (N : ℝ) ^ (1 + 2 * ε) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hce hfnonneg
  have hpowle : Real.log (N : ℝ) ^ (1 + 2 * ε) ≤ Real.log (p : ℝ) ^ (1 + 2 * ε) :=
    Real.rpow_le_rpow hLNnonneg hlogle (by positivity)
  have hkey : 2 * C * Real.log (N : ℝ) ^ (1 + ε) ≤
      Real.log (p : ℝ) ^ (1 + 2 * ε) := hkeyN.trans hpowle
  have hlpowpos : 0 < Real.log (p : ℝ) ^ (1 + 2 * ε) := by positivity
  have hlnpowpos : 0 < Real.log (N : ℝ) ^ (1 + ε) := by positivity
  have divkey : 2 * C / Real.log (p : ℝ) ^ (1 + 2 * ε) ≤
      1 / Real.log (N : ℝ) ^ (1 + ε) := by
    rw [div_le_div_iff₀ hlpowpos hlnpowpos]
    simpa using hkey
  have final : C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε) ≤
      (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) := by
    calc C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε)
        ≤ C * (2 * N) / Real.log (p : ℝ) ^ (1 + 2 * ε) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 hC.le) hlpowpos.le
      _ = (N : ℝ) * (2 * C / Real.log (p : ℝ) ^ (1 + 2 * ε)) := by ring
      _ ≤ (N : ℝ) * (1 / Real.log (N : ℝ) ^ (1 + ε)) :=
          mul_le_mul_of_nonneg_left divkey (Nat.cast_nonneg _)
      _ = (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) := by ring
  simpa using final
