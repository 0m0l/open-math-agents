import OMAStatements.S_mo_36409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_36409.main := by
  intro H _ _ V _ n b A P G J C
  have hPx : ∀ x, ‖P x‖ ≤ ‖x‖ := fun x => V.norm_starProjection_apply_le x
  have hPV : ∀ x ∈ V, P x = x := fun x hx => (Submodule.starProjection_eq_self_iff (K := V)).mpr hx
  refine ⟨?_, fun ε hε => ⟨fun h x hx => ?_, fun h => ?_⟩, fun x => ?_, fun ε hε => ?_⟩
  · ext i j
    rw [Matrix.mul_apply]
    show (∑ k, inner ℝ (b i : H) (b k : H) * b.repr (V.orthogonalProjectionOnto (A (b j))) k) =
      inner ℝ (b i : H) (A (b j))
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (A (b j))]
    conv_rhs => rw [← b.sum_repr (V.orthogonalProjectionOnto (A (b j)))]
    rw [inner_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [inner_smul_right, Submodule.coe_inner, mul_comm]
  · have := ((A - P.comp A).comp P).le_opNorm x
    simp only [ContinuousLinearMap.comp_apply, sub_apply, hPV x hx] at this
    calc ‖A x - P (A x)‖ ≤ ‖(A - P.comp A).comp P‖ * ‖x‖ := this
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · refine ContinuousLinearMap.opNorm_le_bound _ hε (fun x => ?_)
    simp only [ContinuousLinearMap.comp_apply, sub_apply]
    calc ‖A (P x) - P (A (P x))‖ ≤ ε * ‖P x‖ := h (P x) (V.starProjection_apply_mem x)
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_left (hPx x) hε
  · have e : A x - P (A (P x)) = A (x - P x) + ((A - P.comp A).comp P) x := by
      simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]
      abel
    rw [e]
    calc ‖A (x - P x) + ((A - P.comp A).comp P) x‖
        ≤ ‖A (x - P x)‖ + ‖((A - P.comp A).comp P) x‖ := norm_add_le _ _
      _ ≤ ‖A‖ * ‖x - P x‖ + ‖(A - P.comp A).comp P‖ * ‖x‖ :=
        add_le_add (A.le_opNorm _) (ContinuousLinearMap.le_opNorm _ _)
  · rw [ContinuousLinearMap.opNorm_le_iff hε]
    simp only [ContinuousLinearMap.comp_apply, sub_apply]
