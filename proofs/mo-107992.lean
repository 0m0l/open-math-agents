-- Credit: @zhibuzhibu
import OMAStatements.S_mo_107992

namespace OMA.Work

private theorem exists_large_vector (B : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 1), B < ‖v‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hscale : 0 ≤ (|B| + 1) / ‖v‖ := by positivity
  refine ⟨((|B| + 1) / ‖v‖) • v, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale,
    div_mul_cancel₀ _ (ne_of_gt hv_pos)]
  linarith [le_abs_self B]

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107992.main) := by
  intro h
  obtain ⟨B, hB⟩ := h 1 2 1 1 (by norm_num) (by norm_num)
  obtain ⟨v, hv⟩ := OMA.Work.exists_large_vector B
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun j => if j = 0 then v else 0
  have hle : ‖v‖ ≤ B := by
    simpa [x] using
      (hB x x 0 0 (0 : Fin 2) (1 : Fin 2)
        (by norm_num)
        (by intro j; simp)
        (by intro j; simp)
        (by intro j; simp))
  exact (not_le_of_gt hv) hle
