import OMAStatements.S_mo_61999
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_61999

theorem solution_aux : type_of% @OMA.S_mo_61999.main := by
  intro n T f x S
  refine ⟨?_, ?_⟩
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ]
      show T _ + f _ = _
      rw [map_add, map_sum, pow_succ', Module.End.mul_apply]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Module.End.one_apply]
      rw [add_assoc]
      congr 2
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [← Module.End.mul_apply, ← pow_succ']
        congr 3
        omega
      · rw [ih]
  · intro a b ha hb hab hT hf
    have hS : ∀ y, ‖S y‖ ≤ (a + b) * ‖y‖ := by
      intro y
      calc ‖S y‖ = ‖T y + f y‖ := rfl
        _ ≤ ‖T y‖ + ‖f y‖ := norm_add_le _ _
        _ ≤ a * ‖y‖ + b * ‖y‖ := add_le_add (hT y) (hf y)
        _ = (a + b) * ‖y‖ := by ring
    have hk : ∀ k : ℕ, ‖S^[k] x‖ ≤ (a + b) ^ k * ‖x‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        calc ‖S (S^[k] x)‖ ≤ (a + b) * ‖S^[k] x‖ := hS _
          _ ≤ (a + b) * ((a + b) ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (a + b) ^ (k + 1) * ‖x‖ := by ring
    apply squeeze_zero_norm hk
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0:ℝ) ≤ a + b) hab
    simpa using this.mul_const ‖x‖

end OMA.S_mo_61999

theorem OMA.solution : type_of% @OMA.S_mo_61999.main := OMA.S_mo_61999.solution_aux
