import OMAStatements.S_mo_307184
import Mathlib
open MeasureTheory Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307184.main) := by
  intro H
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have := H (volume.restrict (Set.Icc 0 1)) 1 one_pos 1 0 1 one_pos le_rfl (fun ω _ x => if x 0 = ω then 1 else 0)
    (fun x => Measurable.ite (measurableSet_eq_fun measurable_const measurable_fst) measurable_const measurable_const)
    fun p hp => ⟨1, one_pos, fun x y θ ϑ _ _ => (le_of_eq ((lintegral_congr_ae ((measure_eq_zero_iff_ae_notMem.1
      ((Set.toFinite {x 0 + θ, x 0, y 0 + ϑ, y 0}).measure_zero _)).mono fun ω hω => ?_)).trans lintegral_zero)).trans bot_le⟩
  · obtain ⟨ω, h⟩ := this.exists
    have := ((h ⟨0, by simp⟩ fun _ => ω).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ)))
    simp at this
    exact one_ne_zero (tendsto_nhds_unique this (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun h hh => (if_neg (Set.mem_compl_singleton_iff.1 hh)).symm)))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hω
  obtain ⟨a, b, c, d⟩ := hω
  simp [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d, Real.zero_rpow (by linarith : p ≠ 0)]
