import OMAStatements.S_arxiv_2101_00482
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_00482.main := by
  intro k ι _ _ w e F hF
  have h1 := hF.sum_weight_X_mul_pderiv
  refine ⟨h1, fun he => ?_⟩
  apply Submodule.span_insert_eq_span
  have hmem : e • F ∈ Ideal.span (Set.range fun i => pderiv i F) := by
    rw [← h1]
    refine Ideal.sum_mem _ fun i _ => ?_
    exact nsmul_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))) (w i)
  have hF' : F = C ((e : k)⁻¹) * (e • F) := by
    rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (C : k →+* MvPolynomial ι k) e, ← C_mul,
      inv_mul_cancel₀ he, C_1, one_mul]
  have hm2 := Ideal.mul_mem_left _ (C ((e : k)⁻¹)) hmem
  rwa [← hF'] at hm2
