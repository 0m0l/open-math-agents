import OMAStatements.S_mo_182743
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_182743.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ n m A B α β
    refine ⟨?_, ?_⟩
    · simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    · rw [neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
  · intro R _ n m A B
    have hdet := Matrix.det_kronecker A B
    simpa [Fintype.card_fin] using hdet
  · intro g hg
    have hcongr : (fun s : ℂ ↦ (s - 1) * (g s / (s - 1))) =ᶠ[nhdsWithin 1 {1}ᶜ] g := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
      exact mul_div_cancel₀ (g s) hne
    exact hg.tendsto.mono_left nhdsWithin_le_nhds |>.congr' hcongr.symm
  · intro L hfe
    have h := hfe (1 / 2 : ℂ)
    have hsub : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub] at h
    have h2 : (2 : ℂ) * L (1 / 2 : ℂ) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
