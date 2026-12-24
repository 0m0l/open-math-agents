import OMAStatements.S_mo_511979
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_511979.main := by
  refine ⟨fun _ _ _ _ _ h F hF _ => h F hF, ⟨?_, by norm_num, by norm_num⟩, ?_, ?_⟩
  · rintro lam ⟨v, hv, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have h2 : v 1 * (1 + lam ^ 2) = 0 := by
      rw [h1] at h0
      linear_combination -h0
    have h3 : v 1 = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · nlinarith [sq_nonneg lam]
    apply hv
    funext i
    fin_cases i
    · simp [h1, h3]
    · simp [h3]
  · intro r g hr hg
    refine ⟨?_, (mul_assoc _ _ _).symm, ?_⟩
    · apply Nat.mul_pos
      · have : 2 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr 2
        omega
      · omega
    · rintro rfl
      constructor <;> norm_num <;> omega
  · intro K _ r hr sl
    have hs : Function.Surjective (Matrix.traceLinearMap (Fin r) K K) := by
      intro c
      refine ⟨Matrix.diagonal (Pi.single ⟨0, hr⟩ c), ?_⟩
      simp [Matrix.trace_diagonal]
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin r) K K)
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, Module.finrank_matrix] at h
    simp only [Fintype.card_fin, Module.finrank_self, mul_one] at h
    change Module.finrank K (LinearMap.ker (Matrix.traceLinearMap (Fin r) K K)) = r ^ 2 - 1
    rw [pow_two]
    omega
