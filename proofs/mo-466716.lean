import OMAStatements.S_mo_466716
import Mathlib

/-!
The statement is false: take k s = 1/s and z = 1. Given T and psi, continuity of psi at 0 within
[0, T] gives a small t in (0, T) with |psi y| >= 1/2 for y in [0, t]. Then on (0, t] the integrand
has norm at least 1/(2s), so its interval integrability would make 1/s integrable on [0, t],
which is false (intervalIntegrable_inv_iff).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466716.main) := by
  intro H
  obtain ⟨T, ψ, hT, h0, hc, hI⟩ := H (fun s => ((s : ℂ))⁻¹) 1
  have hcont := hc 0 ⟨le_refl _, hT.le⟩
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (1 / 2) (by norm_num)
  have hm0 : 0 < min δ T := lt_min hδ hT
  have hm1 : min δ T ≤ δ := min_le_left _ _
  have hm2 : min δ T ≤ T := min_le_right _ _
  have ht0 : 0 < min δ T / 2 := by linarith
  obtain ⟨hint, -⟩ := hI (min δ T / 2) ⟨ht0, by linarith⟩
  have key : ∀ x ∈ Set.uIoc 0 (min δ T / 2),
      ‖(x⁻¹ : ℝ)‖ ≤ ‖(2 : ℂ) * (((x : ℂ))⁻¹ * ψ (min δ T / 2 - x))‖ := by
    intro x hx
    rw [Set.uIoc_of_le ht0.le] at hx
    obtain ⟨hx0, hxt⟩ := hx
    have hy : dist (ψ (min δ T / 2 - x)) (ψ 0) < 1 / 2 := by
      refine hball ⟨by linarith, by linarith⟩ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
      linarith
    rw [h0, dist_eq_norm] at hy
    have h1 := norm_sub_norm_le (1 : ℂ) (ψ (min δ T / 2 - x))
    rw [norm_one, norm_sub_rev] at h1
    have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hnx : ‖((x : ℂ))⁻¹‖ = x⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    rw [norm_mul, norm_mul, hn2, hnx, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx0)]
    nlinarith [inv_pos.2 hx0]
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 0 (min δ T / 2) :=
    (hint.const_mul 2).mono_fun measurable_inv.aestronglyMeasurable
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall key))
  rw [intervalIntegrable_inv_iff] at hinv
  rcases hinv with h | h
  · linarith
  · exact h Set.left_mem_uIcc
