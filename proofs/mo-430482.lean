import OMAStatements.S_mo_430482
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Topology
open scoped ContDiff

namespace OMA.Disproof_mo_430482

private lemma eval_zero
    {K : ℝ → ℝ → ℝ} (hK : OMA.S_mo_430482.Represents (fun _ => 0) K)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    Integrable (fun y => f y * K 0 y) ∧ f 0 = ∫ y : ℝ, f y * K 0 y := by
  obtain ⟨u, ⟨h0, hcont, hdiff⟩, hint⟩ := hK f hf hb
  obtain ⟨hi, he⟩ := hint 0
  refine ⟨hi, ?_⟩
  have ht : ContinuousOn (fun s => u s 0) (Set.Icc 0 1) := by
    have hc : ContinuousOn (fun s : ℝ => (s, (0 : ℝ))) (Set.Icc 0 1) :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact hcont.comp hc (fun _ hs => ⟨hs, trivial⟩)
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => u s 0) 0 t := by
    intro t h
    simpa using (hdiff t h).2 0
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s => u s 0) (fun _ => 0)
    zero_lt_one ht hd
  have hu : u 1 0 = u 0 0 := sub_eq_zero.mp (by simpa using hc.symm)
  rw [← h0 0, ← hu, he]

private noncomputable def bump (n : ℕ) (y : ℝ) : ℝ := (1 + (n : ℝ) * y ^ 2)⁻¹

private lemma continuous_bump (n : ℕ) : Continuous (bump n) := by
  refine Continuous.inv₀ (by fun_prop) ?_
  intro y
  positivity

private lemma abs_bump_le_one (n : ℕ) (y : ℝ) : |bump n y| ≤ 1 := by
  unfold bump
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

private lemma tendsto_bump_zero {y : ℝ} (hy : y ≠ 0) :
    Tendsto (fun n : ℕ => bump n y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 1 + (n : ℝ) * y ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero hy))
  exact tendsto_inv_atTop_zero.comp h1

end OMA.Disproof_mo_430482

open OMA.Disproof_mo_430482

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430482.main) := by
  intro hmain
  obtain ⟨K, hK⟩ := hmain (fun _ => 0) contDiff_const
  have hK_int : Integrable (K 0) := by
    have h1 := eval_zero hK (f := fun _ => 1) continuous_const ⟨1, fun _ => by norm_num⟩
    simpa using h1.1
  have he : ∀ n : ℕ, Integrable (fun y => bump n y * K 0 y) ∧
      (1 : ℝ) = ∫ y : ℝ, bump n y * K 0 y := by
    intro n
    have h := eval_zero hK (continuous_bump n) ⟨1, abs_bump_le_one n⟩
    rw [show bump n 0 = 1 by simp [bump]] at h
    exact h
  have ht : Tendsto (fun n : ℕ => ∫ y : ℝ, bump n y * K 0 y)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖K 0 y‖)
      (fun n => (he n).1.aestronglyMeasurable) hK_int.norm ?_ ?_
    · intro n
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_bump_le_one n y)
    · have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with y hy
      simpa using (tendsto_bump_zero hy).mul_const (K 0 y)
  have hc : Tendsto (fun n : ℕ => ∫ y : ℝ, bump n y * K 0 y) atTop (𝓝 (1 : ℝ)) := by
    exact tendsto_const_nhds.congr (fun n => (he n).2)
  rw [integral_zero] at ht
  exact one_ne_zero (tendsto_nhds_unique hc ht)
