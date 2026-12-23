import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3

/-! Use the balance and rational product identities already established in R4. -/

-- First proof: @futurum-dev (#66092). Previous shortening: @Oceanswave (#75429).
-- Both product identities come from the R4 reduction by @vsolano9.
section
open Finset OMA.R_Erdos1052_erdos_1052_R4

private theorem two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  by_contra h
  have hb := balance_eq hn
  have hd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hb, ← prod_const]
    exact prod_dvd_prod_of_dvd _ _ fun p hp => even_iff_two_dvd.1
      (odd_one.add_odd ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two (ne_of_mem_of_not_mem hp h)).pow)
  have hc : n.primeFactors.card ≤ 1 := by
    by_contra! hlt
    have h4 : 4 ∣ 2 * n := (pow_dvd_pow 2 hlt).trans hd
    exact h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hn.2.ne'⟩)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h0 | h1
  · rw [card_eq_zero.1 h0, prod_empty] at hb
    omega
  obtain ⟨p, hp⟩ := card_eq_one.1 h1
  have he := prod_ppow_eq hn.2.ne'
  rw [hp, prod_singleton] at he hb
  simp [show n = 1 by omega] at hp

-- `1 + ∑ f ≤ ∏ (1 + f)` for nonnegative `f`, read off the ordered expansion of the product.
private theorem rb {R S : Finset ℕ} (h : R ⊆ S) (f : ℕ → ℚ) (hf : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ R, f i ≤ ∏ i ∈ S, (1 + f i) := by
  rw [prod_one_add_ordered]
  linarith [sum_le_sum_of_subset_of_nonneg h fun i _ _ => hf i,
    sum_le_sum fun i (_ : i ∈ S) => le_mul_of_one_le_right (hf i)
      (one_le_prod (s := S.filter (· < i)) fun j _ => le_add_of_nonneg_right (hf j))]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R3.H1 := by
  intro n hn R
  have h2 := two_mem hn
  have hsub : R ⊆ n.primeFactors.erase 2 :=
    fun p hp => mem_erase.2 ⟨(mem_filter.1 hp).2.1, (mem_filter.1 hp).1⟩
  have h := congrArg (Nat.factorization · 2) (balance_eq hn)
  rw [Nat.factorization_prod_apply fun _ _ => by positivity,
    Nat.factorization_mul two_ne_zero hn.2.ne', Finsupp.add_apply, Nat.prime_two.factorization_self,
    ← add_sum_erase _ _ h2, Nat.factorization_eq_zero_of_not_dvd
      (Nat.even_pow.2 ⟨even_two, (Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
        (Nat.dvd_of_mem_primeFactors h2)).ne'⟩).one_add.not_two_dvd_nat, zero_add, add_comm] at h
  refine ⟨Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors h2), h.symm,
    (card_le_card hsub).trans ?_, ?_⟩
  · rw [card_eq_sum_ones, ← h]
    exact sum_le_sum fun p hp => Nat.prime_two.factorization_pos_of_dvd (by positivity)
      (even_iff_two_dvd.1 (odd_one.add_odd ((Nat.prime_of_mem_primeFactors
        (mem_of_mem_erase hp)).odd_of_ne_two (ne_of_mem_erase hp)).pow))
  · have h := (mem_good hn le_rfl).1.2.2
    rw [prod_image (injOn_ppow n), ← mul_prod_erase _ _ h2] at h
    push_cast [one_div] at h
    have := rb hsub (fun p => ((p : ℚ) ^ n.factorization p)⁻¹) fun _ => by positivity
    have : 0 < ((2 : ℚ) ^ n.factorization 2)⁻¹ *
      ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by positivity
    linarith

end
