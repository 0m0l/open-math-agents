import OMAStatements.S_mo_319506
import Mathlib

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_319506.main := by
  rintro ⟨m, p, w, h⟩
  let f : ℝ → ℝ := fun x => ∏ i, (x - p i) ^ 2
  have hf : ContDiff ℝ ∞ f := contDiff_prod fun i _ => (contDiff_id.sub contDiff_const).pow 2
  have H := h f hf
  have hs : ∑ i, w i * f (p i) = 0 := Finset.sum_eq_zero fun i _ => by
    simp only [f]; rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
  obtain ⟨c, hc, hcn⟩ := (Set.Icc_infinite (zero_lt_one' ℝ)).exists_notMem_finite (Set.finite_range p)
  have hpos : 0 < ∫ x in (0 : ℝ)..1, f x := by
    apply intervalIntegral.integral_pos zero_lt_one
    · exact hf.continuous.continuousOn
    · intro x _; exact Finset.prod_nonneg fun i _ => sq_nonneg _
    · refine ⟨c, hc, Finset.prod_pos fun i _ => ?_⟩
      have : c - p i ≠ 0 := fun h0 => hcn ⟨i, by linarith⟩
      positivity
  linarith
