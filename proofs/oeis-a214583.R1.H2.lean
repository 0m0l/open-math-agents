import OMAReductions.R_oeis_a214583_R1

open Finset

private theorem weight (m C : ℕ) (hm : 0 < m) (hc : 1 ≤ C) :
    C ^ m.primeFactors.card ≤ C ^ C * m := by
  let S := m.primeFactors
  have sm : (∏ _p ∈ S with _p < C, C) ≤ C ^ C := by
    rw [prod_const]
    apply Nat.pow_le_pow_right hc
    exact (card_le_card (show (S.filter fun p => p < C) ⊆ range C from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range _)
  have lg : (∏ p ∈ S with ¬ p < C, C) ≤ m := by
    calc
      _ ≤ ∏ p ∈ S with ¬ p < C, p := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        exact fun p hp => le_of_not_gt (mem_filter.mp hp).2
      _ ≤ m := by
        apply Nat.le_of_dvd hm
        exact (prod_dvd_prod_of_subset _ S (fun p => p) (filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd m)
  have aux := Nat.mul_le_mul sm lg
  rw [prod_filter_mul_prod_filter_not, prod_const] at aux
  exact aux

private theorem eventual (B D : ℕ) (hb : 1 ≤ B) :
    ∃ N : ℕ, ∀ m : ℕ, N < m → (D * B ^ m.primeFactors.card)^6 ≤ m := by
  refine ⟨D^12 * (B^12)^(B^12), fun m h => ?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = D^12 * (B^12)^m.primeFactors.card := by
      rw [← pow_mul,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 12]
    _ ≤ D^12 * ((B^12)^(B^12) * m) := Nat.mul_le_mul_left _
      (weight m _ (by omega) (Nat.one_le_pow _ _ hb))
    _ ≤ m^2 := by rw [← mul_assoc,sq]; exact Nat.mul_le_mul_right _ h.le

theorem OMA.solution : OMA.R_oeis_a214583_R1.H2 := by
  exact eventual 4 8 (by decide)
