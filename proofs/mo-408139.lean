import OMAStatements.S_mo_408139
import Mathlib
open MeasureTheory Set OMA.S_mo_408139

theorem OMA.solution : type_of% @OMA.S_mo_408139.main := by
  intro H _ _ _ J ⟨A, hA⟩
  obtain ⟨b, h1, h2⟩ : ∃ b : ℝ, 1 ≤ b ∧ ‖A‖ < b := ⟨‖A‖ + 1, by simp, by simp⟩
  let f : Packets := indicatorConstLp 2 (measurableSet_Ioc (a := b) (b := b + 1)) (by simp) (1 : ℂ)
  have hf : ∀ᵐ p : ℝ, f p = (Ioc b (b + 1)).indicator (fun _ => 1) p := indicatorConstLp_coeFn
  have hf1 : ‖f‖ = 1 := by simp [f, norm_indicatorConstLp, Measure.real]
  obtain ⟨g, hg, hval⟩ := hA f ⟨b + 1, by filter_upwards [hf] with p hp h; rw [hp]; exact indicator_of_notMem (fun hin => by rw [abs_of_pos (by linarith [hin.1])] at h; linarith [hin.2]) _⟩
  have hle : ‖b • f‖ ≤ ‖g‖ := Lp.norm_le_norm_of_ae_le (by
    filter_upwards [Lp.coeFn_smul b f, hval, hf] with p hsm hp hfp
    rw [hsm, Pi.smul_apply, hp, hfp]
    by_cases hps : p ∈ Ioc b (b + 1)
    · rw [indicator_of_mem hps, norm_smul, norm_mul, norm_one, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [Real.add_one_le_exp (p ^ 2), hps.1]
    · simp [hps])
  have hu := A.le_opNorm (J f)
  rw [hg, J.norm_map, J.norm_map, hf1, mul_one] at hu
  rw [norm_smul, hf1, mul_one, Real.norm_of_nonneg (by positivity)] at hle
  linarith
