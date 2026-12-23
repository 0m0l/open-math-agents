import OMAStatements.S_mo_312122
import Mathlib

open MeasureTheory Set OMA.S_mo_312122 in
theorem OMA.solution : type_of% @OMA.S_mo_312122.main := by
  intro d hd a m M C hm hC ha hbd hP hex
  refine ⟨div_pos hm hC, ?_⟩
  obtain ⟨u0, hu0⟩ := hex
  unfold bottom
  apply le_csInf
  · exact ⟨energy a u0, u0, hu0, rfl⟩
  rintro r ⟨u, hu, rfl⟩
  have hg : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) (volume.restrict (Ball d)) := by
    have hfc : Continuous (fderiv ℝ u) := hu.1.continuous_fderiv (by simp)
    have hc : Continuous (fun x => ‖fderiv ℝ u x‖ ^ 2) := (hfc.norm).pow 2
    have hs : HasCompactSupport (fun x => ‖fderiv ℝ u x‖ ^ 2) := by
      have h1 : HasCompactSupport (fderiv ℝ u) := hu.2.1.fderiv (𝕜 := ℝ)
      apply h1.mono
      intro x hx
      simp only [Function.mem_support] at hx ⊢
      intro h
      apply hx
      simp [h]
    exact (hc.integrable_of_hasCompactSupport hs).restrict
  have hag : Integrable (fun x => a x * ‖fderiv ℝ u x‖ ^ 2) (volume.restrict (Ball d)) := by
    apply hg.bdd_mul (c := max |m| |M|) ha.aestronglyMeasurable
    filter_upwards [hbd] with x hx
    rw [Real.norm_eq_abs]
    rcases le_total 0 (a x) with h | h
    · rw [abs_of_nonneg h]; exact le_trans hx.2 (le_trans (le_abs_self M) (le_max_right _ _))
    · rw [abs_of_nonpos h]; linarith [hx.1]
  have h1 := hP u hu
  have hE1 : energy (fun _ : Space d => (1 : ℝ)) u = ∫ x in Ball d, ‖fderiv ℝ u x‖ ^ 2 := by
    simp [energy]
  have hmono : m * energy (fun _ : Space d => (1 : ℝ)) u ≤ energy a u := by
    rw [hE1, ← integral_const_mul]
    apply integral_mono_ae (hg.const_mul m) hag
    filter_upwards [hbd] with x hx
    exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)
  have hE1pos : 1 / C ≤ energy (fun _ : Space d => (1 : ℝ)) u := by
    rw [div_le_iff₀ hC]; linarith
  calc m / C = m * (1 / C) := by ring
    _ ≤ m * energy (fun _ : Space d => (1 : ℝ)) u := mul_le_mul_of_nonneg_left hE1pos hm.le
    _ ≤ energy a u := hmono
