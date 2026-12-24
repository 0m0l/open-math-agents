import OMAStatements.S_mo_420635
import Mathlib

open OMA.S_mo_420635

namespace OMA.P_mo_420635

noncomputable def flat : WarpedMetric :=
  ⟨fun _ => 1, contDiff_const, fun _ => zero_lt_one⟩

noncomputable def curved : WarpedMetric :=
  ⟨Real.exp, Real.contDiff_exp, Real.exp_pos⟩

lemma flat_ch (a i j : Fin 2) : christoffel flat a i j = fun _ => 0 := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    funext x <;> norm_num [christoffel, Fin.sum_univ_two, coordinateDeriv,
      inverseMetricEntry, metricEntry, flat]

lemma flatK : sectionalCurvature flat (0, 0) = 0 := by
  simp only [sectionalCurvature, coordinateDeriv, Fin.sum_univ_two, flat_ch]
  norm_num [metricEntry, flat]

lemma dExpSq (x : ℝ) : deriv (fun t => Real.exp t ^ 2) x = 2 * Real.exp x ^ 2 := by
  have h := ((Real.hasDerivAt_exp x).pow 2).deriv
  change deriv (fun t => Real.exp t ^ 2) x = _ at h
  rw [h]
  ring

lemma curved011 : christoffel curved 0 1 1 = fun x => -(Real.exp x ^ 2) := by
  funext x
  norm_num [christoffel, Fin.sum_univ_two, coordinateDeriv, inverseMetricEntry,
    metricEntry, curved, dExpSq] <;> ring

lemma curvedK : sectionalCurvature curved (0, 0) = -1 := by
  have h : deriv (fun x => -(Real.exp x ^ 2)) 0 = -2 := by
    change deriv (-(fun x : ℝ => Real.exp x ^ 2)) 0 = -2
    rw [deriv.neg, dExpSq]
    norm_num
  simp only [sectionalCurvature, coordinateDeriv, if_pos rfl, curved011, h,
    Fin.sum_univ_two]
  norm_num [christoffel, Fin.sum_univ_two, coordinateDeriv, inverseMetricEntry,
    metricEntry, curved, dExpSq]

end OMA.P_mo_420635

open OMA.P_mo_420635

theorem OMA.solution : type_of% @OMA.S_mo_420635.main := by
  intro graphs hex
  obtain ⟨estimate, hest⟩ := hex
  have hf := hest flat (0, 0)
  have hc := hest curved (0, 0)
  rw [flatK] at hf
  rw [curvedK] at hc
  have he := tendsto_nhds_unique hf hc
  norm_num at he
