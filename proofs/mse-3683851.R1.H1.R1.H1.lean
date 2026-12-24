import OMAReductions.R_mse_3683851_R1_H1_R1
import Mathlib

private lemma le_prime_of_composite_run {n k p : ℕ}
    (h : ∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) (hp : p.Prime) (hnp : n ≤ p) :
    n + k ≤ p := by
  by_contra hgt
  have hi : p - n < k := by omega
  have hnot := (h (p - n) hi).2
  rw [show n + (p - n) = p by omega] at hnot
  exact hnot hp

private lemma no_run_on_interval {n k lo p : ℕ}
    (h : ∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime) (hsq : n ≤ k ^ 2)
    (hp : p.Prime) (hlo : lo ≤ n) (hhi : n ≤ p) (hbound : (p - lo) ^ 2 < lo) :
    False := by
  have hle := le_prime_of_composite_run h hp hhi
  have hk : k ≤ p - lo := by omega
  have hsq' : k ^ 2 ≤ (p - lo) ^ 2 := Nat.pow_le_pow_left hk 2
  omega

private lemma cover_primes_valid :
    ∀ x ∈ ([(2, 3), (4, 5), (5, 7), (9, 11), (10, 13), (14, 17), (18, 19), (19, 23),
      (25, 29), (26, 31), (32, 37), (37, 43), (44, 47), (47, 53), (52, 59), (60, 67),
      (65, 73), (74, 79), (75, 83), (84, 89), (88, 97), (98, 103), (103, 113), (117, 127)]
      : List (ℕ × ℕ)), x.2.Prime ∧ (x.2 - x.1) ^ 2 < x.1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num

private lemma card_primeFactors_prod_ge {n k m : ℕ} (S : Finset ℕ)
    (hmk : m ≤ k) (hcard : k ≤ S.card)
    (hpos : ∀ i < k, 1 < n + i ∧ ¬ (n + i).Prime)
    (hS : ∀ p ∈ S, p.Prime ∧ ∃ i ∈ Finset.range m, p ∣ n + i) :
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card := by
  have hprod : ∏ i ∈ Finset.range k, (n + i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have := (hpos i (Finset.mem_range.mp hi)).1
    omega
  have hsub : S ⊆ (∏ i ∈ Finset.range k, (n + i)).primeFactors := by
    intro p hp
    obtain ⟨hprime, i, hi, hdvd⟩ := hS p hp
    have hi' : i ∈ Finset.range k := Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hmk)
    rw [Nat.mem_primeFactors]
    exact ⟨hprime, hdvd.trans (Finset.dvd_prod_of_mem _ hi'), hprod⟩
  exact hcard.trans (Finset.card_le_card hsub)

theorem OMA.solution : OMA.R_mse_3683851_R1_H1_R1.H1 := by
  intro n k h hsq hn
  by_cases hk0 : k = 0
  · subst hk0
    exact Nat.zero_le _
  have hn2 : 2 ≤ n := by
    have := (h 0 (by omega)).1
    omega
  have hcases : n = 8 ∨ n = 24 ∨ n = 114 ∨ n = 115 ∨ n = 116 := by
    by_contra hnot
    have hex : ∃ x ∈ ([(2, 3), (4, 5), (5, 7), (9, 11), (10, 13), (14, 17), (18, 19), (19, 23),
        (25, 29), (26, 31), (32, 37), (37, 43), (44, 47), (47, 53), (52, 59), (60, 67),
        (65, 73), (74, 79), (75, 83), (84, 89), (88, 97), (98, 103), (103, 113), (117, 127)]
        : List (ℕ × ℕ)), x.1 ≤ n ∧ n ≤ x.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      omega
    obtain ⟨⟨lo, p⟩, hmem, hlo, hhi⟩ := hex
    obtain ⟨hp, hbound⟩ := cover_primes_valid (lo, p) hmem
    exact no_run_on_interval h hsq hp hlo hhi hbound
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · have hle := le_prime_of_composite_run h (by decide : Nat.Prime 11) (by omega)
    have hk : k = 3 := by nlinarith
    exact card_primeFactors_prod_ge (m := 3) {2, 3, 5} (by omega) (by rw [hk]; decide) h (by decide)
  · have hle := le_prime_of_composite_run h (by decide : Nat.Prime 29) (by omega)
    have hk : k = 5 := by nlinarith
    exact card_primeFactors_prod_ge (m := 5) {2, 3, 5, 7, 13} (by omega) (by rw [hk]; decide) h (by decide)
  · have hle := le_prime_of_composite_run h (by decide : Nat.Prime 127) (by omega)
    have hk : 11 ≤ k ∧ k ≤ 13 := by constructor <;> nlinarith
    exact card_primeFactors_prod_ge (m := 11)
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 59}
      (by omega) (hk.2.trans (by decide))
      h (by decide)
  · have hle := le_prime_of_composite_run h (by decide : Nat.Prime 127) (by omega)
    have hk : 11 ≤ k ∧ k ≤ 12 := by constructor <;> nlinarith
    exact card_primeFactors_prod_ge (m := 11)
      {2, 3, 5, 7, 11, 13, 17, 23, 29, 31, 41, 59}
      (by omega) (hk.2.trans (by decide))
      h (by decide)
  · have hle := le_prime_of_composite_run h (by decide : Nat.Prime 127) (by omega)
    have hk : k = 11 := by nlinarith
    exact card_primeFactors_prod_ge (m := 11)
      {2, 3, 5, 7, 11, 13, 17, 29, 31, 41, 59}
      (by omega) (by rw [hk]; decide) h (by decide)
