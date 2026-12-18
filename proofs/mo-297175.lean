import OMAStatements.S_mo_297175
import Mathlib

/-!
# Disproof of mo-297175: Backward heat mild solution leaves L²(ℝ)

Tests `F s ξ := if s ∈ Ioc 0 1 then exp (-ξ^2) else 0`, which is jointly measurable, even in `ξ`,
in `L²(ℝ)` at every time `s`, and in `L²([0, ∞); L²(ℝ))`. At `t = 2`, the mild formula
`∫ s in 0..2, exp ((2 - s) * ξ^2) * F s ξ` equals `∫ s in Ioc 0 1, exp ((1 - s) * ξ^2) ≥ 1`
for every `ξ : ℝ`, so `(mild F 2)^2 ≥ 1` everywhere and cannot agree a.e. with any `U : Lp ℝ 2 volume`.
-/

namespace OMA.P_mo_297175

open OMA.S_mo_297175 MeasureTheory Set

private noncomputable def F0 (s ξ : ℝ) : ℝ :=
  if s ∈ Ioc (0 : ℝ) 1 then Real.exp (-ξ ^ 2) else 0

private lemma F0_meas : Measurable (Function.uncurry F0) := by
  have hset : MeasurableSet (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hcont : Continuous (fun p : ℝ × ℝ => Real.exp (-p.2 ^ 2)) :=
    Real.continuous_exp.comp (continuous_snd.pow 2).neg
  have heq : Function.uncurry F0 =
      (Ioc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)).indicator (fun p : ℝ × ℝ => Real.exp (-p.2 ^ 2)) := by
    ext ⟨s, ξ⟩
    simp [F0, Set.indicator, mem_prod]
  rw [heq]
  exact hcont.measurable.indicator hset

private lemma memLp_gauss : MemLp (fun ξ : ℝ => Real.exp (-ξ ^ 2)) 2 (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ => Real.exp (-ξ ^ 2)) volume :=
    (Real.continuous_exp.comp (continuous_id.pow 2).neg).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hint : Integrable (fun ξ : ℝ => Real.exp (-2 * ξ ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine hint.congr (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [sq (Real.exp (-ξ ^ 2)), ← Real.exp_add]
  congr 1
  ring

theorem disproof_main : ¬ (type_of% @OMA.S_mo_297175.main) := by
  intro hmain
  have heven : ∀ s ξ, F0 s (-ξ) = F0 s ξ := fun s ξ => by simp [F0]
  have hmem_s : ∀ s, MemLp (F0 s) 2 volume := by
    intro s
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · rw [show F0 s = fun ξ => Real.exp (-ξ ^ 2) from funext fun ξ => if_pos hs]
      exact memLp_gauss
    · rw [show F0 s = 0 from funext fun ξ => if_neg hs]
      exact MemLp.zero
  have hmem_time : MemLp (fun s => (eLpNorm (F0 s) 2 volume).toReal) 2
      (volume.restrict (Ici 0)) := by
    let C : ℝ := (eLpNorm (fun ξ : ℝ => Real.exp (-ξ ^ 2)) 2 volume).toReal
    have heq : (fun s => (eLpNorm (F0 s) 2 volume).toReal) =
        (Ioc (0 : ℝ) 1).indicator (fun _ => C) := by
      ext s
      by_cases hs : s ∈ Ioc (0 : ℝ) 1
      · rw [show F0 s = fun ξ => Real.exp (-ξ ^ 2) from funext fun ξ => if_pos hs,
          Set.indicator_of_mem hs]
      · rw [show F0 s = 0 from funext fun ξ => if_neg hs, eLpNorm_zero, ENNReal.toReal_zero,
          Set.indicator_of_notMem hs]
    rw [heq]
    have hfin : (volume.restrict (Ici (0 : ℝ))) (Ioc (0 : ℝ) 1) < ⊤ :=
      lt_of_le_of_lt (Measure.restrict_apply_le _ _) (by simp [Real.volume_Ioc])
    exact memLp_indicator_const 2 measurableSet_Ioc C (Or.inr hfin.ne)
  obtain ⟨U, hU, _⟩ := hmain F0 F0_meas heven hmem_s hmem_time 2 (by norm_num)
  have hmem_mild : MemLp (mild F0 2) 2 volume := (Lp.memLp U).ae_eq hU
  have hint_sq : Integrable (fun ξ : ℝ => (mild F0 2 ξ) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hmem_mild.aestronglyMeasurable).mp hmem_mild
  have hge_one : ∀ ξ : ℝ, 1 ≤ mild F0 2 ξ := by
    intro ξ
    have hcont : Continuous (fun s : ℝ => Real.exp ((2 - s) * ξ ^ 2) * Real.exp (-ξ ^ 2)) :=
      (Real.continuous_exp.comp ((continuous_const.sub continuous_id).mul continuous_const)).mul
        continuous_const
    have hint_g : IntegrableOn (fun s : ℝ => Real.exp ((2 - s) * ξ ^ 2) * Real.exp (-ξ ^ 2))
        (Ioc 0 1) volume :=
      hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have heq_int : mild F0 2 ξ =
        ∫ s in Ioc (0 : ℝ) 1, Real.exp ((2 - s) * ξ ^ 2) * Real.exp (-ξ ^ 2) := by
      rw [mild, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      have heq_ind : (fun s : ℝ => Real.exp ((2 - s) * ξ ^ 2) * F0 s ξ) =
          (Ioc (0 : ℝ) 1).indicator (fun s : ℝ => Real.exp ((2 - s) * ξ ^ 2) * Real.exp (-ξ ^ 2)) := by
        ext s
        by_cases hs : s ∈ Ioc (0 : ℝ) 1
        · simp [F0, hs]
        · simp [F0, hs]
      rw [heq_ind, setIntegral_indicator measurableSet_Ioc]
      have hinter : Ioc (0 : ℝ) 2 ∩ Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) 1 :=
        inter_eq_right.mpr (Ioc_subset_Ioc_right (by norm_num))
      rw [hinter]
    rw [heq_int]
    have h1_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) volume :=
      integrableOn_const (hs := by simp [Real.volume_Ioc])
    have h1_val : ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) = 1 := by
      rw [setIntegral_const]
      simp
    conv_lhs => rw [← h1_val]
    refine setIntegral_mono_on h1_int hint_g measurableSet_Ioc fun s hs => ?_
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    have hs1 : s ≤ 1 := hs.2
    have hnn : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    calc 0 ≤ (1 - s) * ξ ^ 2 := mul_nonneg hnn (sq_nonneg ξ)
      _ = (2 - s) * ξ ^ 2 + (-ξ ^ 2) := by ring
  have hnot : ¬ Integrable (fun ξ : ℝ => (mild F0 2 ξ) ^ 2) volume := by
    intro h
    have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) volume := by
      refine h.mono' (aestronglyMeasurable_const) (Filter.Eventually.of_forall fun ξ => ?_)
      have h1 : 1 ≤ mild F0 2 ξ := hge_one ξ
      have hsq : (1 : ℝ) ≤ (mild F0 2 ξ) ^ 2 := by nlinarith
      simpa using hsq
    rw [integrable_const_iff] at hconst
    rcases hconst with h0 | hfin
    · exact one_ne_zero h0
    · have htop : (volume : Measure ℝ) univ < ⊤ := hfin.measure_univ_lt_top
      rw [Real.volume_univ] at htop
      exact lt_irrefl _ htop
  exact hnot hint_sq

end OMA.P_mo_297175

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297175.main) := OMA.P_mo_297175.disproof_main
