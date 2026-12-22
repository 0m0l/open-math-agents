-- Credit: @longvvy
import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1

open Filter
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R1.H2 := by
  rintro g C ⟨⟨β₀, M_rem, R_rem, hβ₀, hM, hbeta, hrem⟩, hcont, hinv, hloc⟩
  refine ⟨?_, hcont, hinv, hloc⟩
  refine ⟨2 * β₀, by linarith, fun ε hε => ?_⟩
  have hden_tendsto : Tendsto (fun N : ℕ => ((C.denominator N).val : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast C.denominatorStrict.id_le N
  have hlog_tendsto : Tendsto (fun N : ℕ => Real.log ((C.denominator N).val : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hden_tendsto
  have hbound : ∀ᶠ N : ℕ in atTop, max 0 (M_rem / ε) < Real.log ((C.denominator N).val : ℝ) :=
    hlog_tendsto.eventually_gt_atTop (max 0 (M_rem / ε))
  refine hbound.mono fun N hN p => ?_
  have hlog_pos : 0 < Real.log ((C.denominator N).val : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hlog_gt : M_rem / ε < Real.log ((C.denominator N).val : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hmesh : (C.mesh N)⁻¹ = ((C.denominator N).val : ℝ) := by
    simp [WilsonFamily.mesh]
  rw [hmesh, hbeta N p]
  have hlog_ne : Real.log ((C.denominator N).val : ℝ) ≠ 0 := ne_of_gt hlog_pos
  have hsimp :
      (2 * β₀ * Real.log ((C.denominator N).val : ℝ) + R_rem N p) /
          Real.log ((C.denominator N).val : ℝ) - 2 * β₀ =
        R_rem N p / Real.log ((C.denominator N).val : ℝ) := by
    field_simp [hlog_ne]
    ring
  rw [hsimp, abs_div, abs_of_pos hlog_pos, div_lt_iff₀ hlog_pos]
  have hM_lt : M_rem < ε * Real.log ((C.denominator N).val : ℝ) := by
    rwa [div_lt_iff₀ hε, mul_comm] at hlog_gt
  exact lt_of_le_of_lt (hrem N p) hM_lt
