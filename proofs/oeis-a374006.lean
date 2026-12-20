import OMAStatements.S_oeis_a374006
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a374006.main := by
  intro n c
  have hc : c = Nat.count Nat.Prime n := (Nat.count_eq_card_filter_range _ _).symm
  refine ⟨fun i => ?_, ?_⟩
  · rw [hc]
    exact (Nat.count_le_iff_le_nth Nat.infinite_setOf_prime).symm
  · rw [Finset.prod_range_add, Nat.mul_div_cancel_left _
      (Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos))]
