import OMAStatements.S_mo_460463
import Mathlib

open Filter MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_460463

namespace OMA.Aux460463

theorem inter_sub (n : ℕ) : intersections n ⊆ disk := fun z hz => hz.1

theorem prop_eq (n : ℕ) (U : Set ℂ) (hU : intersections n ⊆ U)
    (hc : (intersections n).ncard ≠ 0) : proportion n (U ∩ disk) = 1 := by
  unfold proportion
  have h : intersections n ∩ (U ∩ disk) = intersections n :=
    Set.inter_eq_left.mpr (Set.subset_inter hU (inter_sub n))
  rw [h]
  exact div_self (by exact_mod_cast hc)

theorem prop_zero (n : ℕ) (U : Set ℂ) (hc : (intersections n).ncard = 0) :
    proportion n U = 0 := by
  unfold proportion
  rw [hc]
  simp

end OMA.Aux460463

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460463.main) := by
  rintro ⟨density, hmeas, h⟩
  obtain ⟨hprob, hcompl, hU⟩ := h
  have hdisk : (volume.withDensity density) disk = 1 :=
    (prob_compl_eq_zero_iff Metric.isClosed_closedBall.measurableSet).mp hcompl
  have h1 := hU Set.univ isOpen_univ
  rw [Set.univ_inter, hdisk] at h1
  simp only [ENNReal.toReal_one] at h1
  have hev : ∀ᶠ n in atTop, (intersections n).ncard ≠ 0 := by
    have h7 := h1.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    filter_upwards [h7] with n hn hc
    rw [OMA.Aux460463.prop_zero n _ hc] at hn
    norm_num at hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hScount : (⋃ n ∈ Set.Ici N, intersections n).Countable :=
    (Set.to_countable (Set.Ici N)).biUnion
      (fun n hn => (Set.finite_of_ncard_ne_zero (hN n hn)).countable)
  have hS0 : (volume.withDensity density) (⋃ n ∈ Set.Ici N, intersections n) = 0 :=
    (withDensity_absolutelyContinuous volume density) (hScount.measure_zero volume)
  obtain ⟨U, hSU, hUopen, hμU⟩ := Set.exists_isOpen_lt_of_lt
    (μ := volume.withDensity density) (⋃ n ∈ Set.Ici N, intersections n) (1 / 2)
    (by rw [hS0]; norm_num)
  have h2 := hU U hUopen
  have h3 : Tendsto (fun n : ℕ => proportion n (U ∩ disk)) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (OMA.Aux460463.prop_eq n U
      (fun z hz => hSU (Set.mem_biUnion (Set.mem_Ici.mpr hn) hz)) (hN n hn)).symm
  have h4 := tendsto_nhds_unique h2 h3
  have h5 : (volume.withDensity density) (U ∩ disk) = 1 := (ENNReal.toReal_eq_one_iff _).mp h4
  have h6 : (volume.withDensity density) (U ∩ disk) ≤ (volume.withDensity density) U :=
    measure_mono Set.inter_subset_left
  rw [h5] at h6
  exact absurd (lt_of_le_of_lt h6 hμU) (not_lt.mpr ENNReal.half_le_self)
