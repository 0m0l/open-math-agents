import OMAStatements.S_mo_165566
import Mathlib

open OMA.S_mo_165566 in
theorem OMA.solution : type_of% @OMA.S_mo_165566.main := by
  have hnorm : ∀ q : Cusp, ‖q.val.2 / q.val.1‖ = Real.sqrt ‖q.val.1‖ := by
    intro q
    have hq := q.2
    by_cases hx : q.val.1 = 0
    · rw [hx]; simp
    · have h1 : ‖q.val.2‖ ^ 2 = ‖q.val.1‖ ^ 3 := by
        rw [← norm_pow, hq, norm_pow]
      have hxpos : 0 < ‖q.val.1‖ := norm_pos_iff.2 hx
      rw [norm_div]
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (norm_nonneg _) (by positivity)]
      field_simp
      nlinarith [h1]
  let H : ℂ ≃ₜ Cusp :=
    { toFun := fun t => ⟨(t ^ 2, t ^ 3), by ring⟩
      invFun := fun q => q.val.2 / q.val.1
      left_inv := fun t => by
        by_cases ht : t = 0
        · simp [ht]
        · simp only; field_simp
      right_inv := fun q => by
        have hq := q.2
        apply Subtype.ext
        by_cases hx : q.val.1 = 0
        · have hy : q.val.2 = 0 := by
            have : q.val.2 ^ 2 = 0 := by rw [hq, hx]; ring
            exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
          simp only
          rw [hx, hy]; simp
          exact Prod.ext hx.symm hy.symm
        · have hy : q.val.2 ≠ 0 := by
            intro hy; apply hx
            have : q.val.1 ^ 3 = 0 := by rw [← hq, hy]; ring
            exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 this
          apply Prod.ext
          · simp only; field_simp; rw [hq]
          · simp only; field_simp; exact hq
      continuous_toFun := by fun_prop
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        intro q
        by_cases hx : q.val.1 = 0
        · have hy : q.val.2 = 0 := by
            have : q.val.2 ^ 2 = 0 := by rw [q.2, hx]; ring
            exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
          show Filter.Tendsto _ _ _
          simp only [hx, hy, div_zero]
          rw [tendsto_zero_iff_norm_tendsto_zero]
          simp only [hnorm]
          have hc : Continuous (fun r : Cusp => Real.sqrt ‖r.val.1‖) := by fun_prop
          have := hc.tendsto q
          simpa [hx] using this
        · exact ((continuous_snd.comp continuous_subtype_val).continuousAt).div
            ((continuous_fst.comp continuous_subtype_val).continuousAt) hx }
  refine ⟨⟨H.symm.trans Complex.equivRealProdCLM.toHomeomorph⟩, ⟨⟨(0, 0), by ring⟩, ?_, ?_⟩⟩
  · simp
  · simp
