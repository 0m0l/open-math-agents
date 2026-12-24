import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4
import Mathlib

/-! The rational product formula from R4 gives the harmonic ceiling after removing the factor at two;
the ordered expansion of the product gives the reciprocal sum bound. Coprimality transfers the
divisibility by powers of three from `2 * n` to `n`. -/

-- First proof: @jleguina (#56594). Both product identities come from the R4 reduction by @vsolano9.
open Finset OMA.R_Erdos1052_erdos_1052_R4 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4.H1 := by
  intro n hn
  have hb := balance_eq hn
  have h2 : 2 ∈ n.primeFactors := by
    by_contra h
    have hd : 2 ^ n.primeFactors.card ∣ 2 * n := by
      rw [← hb, ← prod_const]
      exact prod_dvd_prod_of_dvd _ _ fun p hp => even_iff_two_dvd.mp (odd_one.add_odd
        ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two fun e => h (e ▸ hp)).pow)
    have hc : n.primeFactors.card ≤ 1 := by
      by_contra! hlt
      have h4 : 4 ∣ 2 * n := (pow_dvd_pow 2 hlt).trans hd
      exact h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hn.2.ne'⟩)
    have hz : n.primeFactors.card ≠ 0 := by
      intro h0
      rw [card_eq_zero.mp h0, prod_empty] at hb
      omega
    obtain ⟨p, hp⟩ := card_eq_one.mp (show n.primeFactors.card = 1 by omega)
    have he := prod_ppow_eq hn.2.ne'
    rw [hp, prod_singleton] at he hb
    have h1 : n = 1 := by omega
    simp [h1] at hp
  have hG := (mem_good hn le_rfl).1.2.2
  rw [prod_image (injOn_ppow n)] at hG
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hS : ∏ p ∈ S, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) = ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
    prod_congr rfl fun p hp => by simp [(mem_filter.1 hp).2.2]
  have h1 := (prod_le_prod_of_subset_of_one_le (insert_subset h2 (filter_subset _ _ : S ⊆ _))
    (fun _ _ => by positivity) fun p _ _ => le_add_of_nonneg_right (by positivity)).trans hG.le
  rw [prod_insert (by simp [S]), hS] at h1
  have hB : 1 + ∑ p ∈ S, 1 / (p : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
    rw [prod_one_add_ordered]
    gcongr
    exact le_mul_of_one_le_right (by positivity) (one_le_prod fun _ _ => le_add_of_nonneg_right (by positivity))
  have hX : ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 2 := by
    nlinarith [mul_pos (by positivity : (0:ℚ) < 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ))
      (by positivity : (0:ℚ) < ∏ p ∈ S, (1 + 1 / (p : ℚ)))]
  refine ⟨hX, by linarith, ?_⟩
  apply (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp
  apply ((Nat.Coprime.pow_left _ (by decide : Nat.Coprime 3 2)).dvd_mul_left).mp
  rw [← hb, ← prod_const]
  refine (prod_dvd_prod_of_dvd _ _ ?_).trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  intro p hp
  obtain ⟨_, _, he, hm⟩ := mem_filter.mp hp
  rw [he, pow_one]
  omega
