import OMAStatements.S_oeis_a173817
import Mathlib
open OMA.S_oeis_a173817

theorem OMA.solution : type_of% @OMA.S_oeis_a173817.main := by
  have D a b : Nat.dist a b % 2 = (a + b) % 2 := by unfold Nat.dist; omega
  have P i (hi : 0 < i) : Nat.nth Nat.Prime i % 2 = 1 := (Nat.prime_nth_prime i).eq_two_or_odd.resolve_left fun h => by
    have := Nat.nth_strictMono Nat.infinite_setOfPred_prime hi; simp_all
  have Q d : difference (d + 1) 0 % 2 = 1 ∧ ∀ i, 0 < i → difference (d + 1) i % 2 = 0 := by
    induction d with
    | zero => exact ⟨by simp [difference, D], fun i hi => by rw [difference, D]; have := P i hi; have := P (i + 1) (by omega); simp [difference]; omega⟩
    | succ d ih => exact ⟨by rw [difference, D, zero_add]; have := ih.1; have := ih.2 1 one_pos; omega,
        fun i hi => by rw [difference, D]; have := ih.2 i hi; have := ih.2 (i + 1) (by omega); omega⟩
  have R n : rowSum (n + 1) = Nat.nth Nat.Prime (n + 1) / 2 * 2 + difference (n + 1) 0 / 2 * 2 + 2 +
      2 * ∑ k ∈ Finset.range n, difference (k + 1) (n - k) / 2 := by
    rw [rowSum, Finset.sum_range_succ, Finset.sum_range_succ', Finset.mul_sum]
    simp only [triangle, Nat.sub_zero, Nat.sub_self, Nat.add_sub_add_right]
    rw [Finset.sum_congr rfl fun k hk => (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ((Q k).2 _ (by simp at hk; omega)))).symm]
    have := P (n + 1) n.succ_pos
    have := (Q n).1
    rw [show difference 0 (n + 1) = Nat.nth Nat.Prime (n + 1) from rfl]
    omega
  have F n : a173817 (n + 1) = Nat.nth Nat.Prime (n + 1) / 2 + difference (n + 1) 0 / 2 + 1 +
      ∑ k ∈ Finset.range n, difference (k + 1) (n - k) / 2 := by rw [a173817, R]; omega
  refine ⟨by simp [a173817, rowSum, triangle, difference], fun n => ?_, F, Q, fun d m => ?_⟩
  · cases n with
    | zero => simp [a173817, rowSum, triangle, difference]
    | succ n => rw [F, R]; ring
  · have : (∑ i ∈ Finset.range (m + 1), difference (d + 1) i) % 2 = 1 := by
      induction m with
      | zero => simpa using (Q d).1
      | succ m ih => rw [Finset.sum_range_succ]; have := (Q d).2 (m + 1) (by omega); omega
    dsimp only
    generalize ∑ i ∈ Finset.range (m + 1), difference (d + 1) i = s at this ⊢
    obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
    rw [show (2 * k + 1) / 2 = k by omega]
    push_cast
    ring
