import OMAStatements.S_mo_198790
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

open OMA.S_mo_198790

/-- The uniform measure in the statement is defined using counting measure.
The interval is infinite, so its normalized counting measure is zero. -/
private theorem coordinate_measure_zero : uniformCoordinate = 0 := by
  unfold uniformCoordinate
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hl : -Real.sqrt 3 < Real.sqrt 3 := by linarith
  exact uniformOn_eq_zero.mpr (Or.inl ((Set.Ioo_infinite hl).mono Ioo_subset_Icc_self))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198790.main) := by
  intro h
  let f := BoundedContinuousFunction.const (Fin 1 → ℝ) (1 : ℝ)
  have hlim := h.2 1 f
  have hg : (∫ x, f x ∂gaussianVector 1) = 1 := by
    let _ : IsProbabilityMeasure (gaussianVector 1) := by unfold gaussianVector; infer_instance
    change (∫ _ : Fin 1 → ℝ, (1 : ℝ) ∂gaussianVector 1) = 1
    simp
  rw [hg] at hlim
  have hz : (fun n : ℕ => ∫ x, f (blockSums 1 n x) ∂cubeLaw 1 n) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn₀ : n ≠ 0 := by omega
    have hzero : cubeLaw 1 n = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      simp [cubeLaw, coordinate_measure_zero, Measure.pi_univ, Finset.prod_const, hn₀]
    simp [hzero]
  have hconst : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique hconst (hlim.congr' hz))
