import OMAStatements.S_oeis_a374006
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a374006.main := by
  intro n c
  have hc : c = Nat.count Nat.Prime n := (Nat.count_eq_card_filter_range _ _).symm
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  refine ⟨fun i => ?_, ?_⟩
  · rw [hc, ← not_lt, ← not_lt, Nat.lt_nth_iff_count_lt hinf]
  · have hpos : 0 < ∏ i ∈ Finset.range c, Nat.nth Nat.Prime i :=
      Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)
    rw [Finset.prod_range_add, Nat.mul_div_cancel_left _ hpos]
