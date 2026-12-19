import OMAStatements.S_mo_251943
import Mathlib

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251943.main) := by
  intro h
  obtain ⟨a, b, ha, hb, hpa, hpb, hab⟩ := h (fun _ => 1) contDiff_const ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let F : ℝ → ℝ → ℝ := fun x y => fderiv ℝ a (x, y) (0, 1)
  let G : ℝ → ℝ → ℝ := fun x y => fderiv ℝ b (x, y) (1, 0)
  have hcF : Continuous (Function.uncurry F) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcG : Continuous (Function.uncurry G) :=
    (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have hda := ha.differentiable (by simp)
  have hdb := hb.differentiable (by simp)
  have hG0 : ∀ y, ∫ x in (0:ℝ)..1, G x y = 0 := by
    intro y
    have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x => b (x, y)) (G x y) x := by
      intro x _
      have := (hdb (x, y)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
      exact this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hcG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
    have := hpb.1 0 y
    simp only [zero_add] at this
    rw [this, sub_self]
  have hF0 : ∀ x, ∫ y in (0:ℝ)..1, F x y = 0 := by
    intro x
    have hd : ∀ y ∈ uIcc (0:ℝ) 1, HasDerivAt (fun y => a (x, y)) (F x y) y := by
      intro y _
      have := (hda (x, y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
      exact this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hcF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
    have := hpa.2 x 0
    simp only [zero_add] at this
    rw [this, sub_self]
  have hFG : ∀ x y, F x y = G x y - 1 := by
    intro x y
    have := hab (x, y)
    simp only [F, G]
    linarith
  have h1 : ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, F x y = -1 := by
    have : ∀ y, ∫ x in (0:ℝ)..1, F x y = -1 := by
      intro y
      simp only [hFG]
      have hGi : IntervalIntegrable (fun x => G x y) volume 0 1 :=
        (hcG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hGi intervalIntegrable_const, hG0]
      simp
    simp [this]
  have h2 : ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, F x y = 0 := by simp [hF0]
  have hswap : ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, F x y = ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, F x y := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    apply integral_integral_swap
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hcF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [h2, h1] at hswap
  norm_num at hswap
