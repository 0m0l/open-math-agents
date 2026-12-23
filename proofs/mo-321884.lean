import OMAStatements.S_mo_321884
import Mathlib
open OMA.S_mo_321884 Filter

theorem OMA.solution : type_of% @OMA.S_mo_321884.main := by
  intro E
  have hp t k : ‖phase E t k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hq n t k : ‖block E n t k‖ = 1 := by unfold block; split <;> simp [hp]
  refine ⟨hp, hq, fun x hx ε hε => ?_⟩
  have hf := hx.mul_left 4
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 (tendsto_sum_nat_add fun k => 4 * ‖x k‖ ^ 2)).2 ε hε)
  refine ⟨N, fun n hn t => ?_⟩
  have hb k : ‖block E n t k * x k - phase E t k * x k‖ ^ 2 ≤ 4 * ‖x k‖ ^ 2 := by
    rw [← sub_mul, norm_mul, mul_pow]
    have := norm_sub_le (block E n t k) (phase E t k)
    rw [hq, hp] at this
    gcongr
    nlinarith [norm_nonneg (block E n t k - phase E t k)]
  have hs := hf.of_nonneg_of_le (fun _ => by positivity) hb
  rw [← hs.sum_add_tsum_nat_add n, Finset.sum_eq_zero fun k hk => by simp [block, Finset.mem_range.1 hk], zero_add]
  exact (((summable_nat_add_iff n).2 hs).tsum_le_tsum (fun k => hb _) ((summable_nat_add_iff n).2 hf)).trans_lt (hN n hn)
