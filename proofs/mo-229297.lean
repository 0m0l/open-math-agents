import OMAStatements.S_mo_229297
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_229297.main := by
  intro Ω _ μ _ n X δ t hn hδ ht hX hpair
  have hN : 0 < (n : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hS : MemLp (∑ i, X i) 2 μ := memLp_finset_sum' Finset.univ (fun i _ => hX i)
  have hE : ∫ x, (∑ i, X i) x ∂μ = ∑ i, ∫ u, X i u ∂μ := by
    simp only [Finset.sum_apply]
    exact integral_finset_sum _ (fun i _ => (hX i).integrable one_le_two)
  have hV : variance (∑ i, X i) μ = ∑ i, variance (X i) μ :=
    IndepFun.variance_sum (fun i _ => hX i) (by simpa using hpair)
  have hc : 0 < (n : ℝ) ^ (1 + δ) * t := mul_pos hN ht
  have hcheb := meas_ge_le_variance_div_sq hS hc
  rw [hV] at hcheb
  refine le_trans (measure_mono ?_) hcheb
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  rw [hE, Finset.sum_apply]
  rw [← sub_div, abs_div, abs_of_pos hN, le_div_iff₀ hN, mul_comm] at hω
  exact hω
