import OMAStatements.S_no_odd_index_one_giuga_numbers
import Mathlib

namespace OMA.R_no_odd_index_one_giuga_numbers_R1

open OMA.S_no_odd_index_one_giuga_numbers

/-- Index-one Giuga numbers divisible by 3 with at least nine prime factors are even. -/
def H1 : Prop :=
  ∀ n : ℕ, IsIndexOneGiuga n → 3 ∣ n → 9 ≤ n.primeFactors.card → Even n

/-- Index-one Giuga numbers not divisible by 3 with at least 21 prime factors are even. -/
def H2 : Prop :=
  ∀ n : ℕ, IsIndexOneGiuga n → ¬ 3 ∣ n → 21 ≤ n.primeFactors.card → Even n

theorem recip_bound : ∀ (k a : ℕ) (S : Finset ℕ), 1 ≤ a → S.card = k →
    (∀ s ∈ S, a ≤ s ∧ s % 2 = a % 2) →
    ∑ s ∈ S, (1 : ℚ) / s ≤ ∑ i ∈ Finset.range k, (1 : ℚ) / (a + 2 * i) := by
  intro k
  induction k with
  | zero =>
    intro a S _ hS _
    rw [Finset.card_eq_zero] at hS
    simp [hS]
  | succ k ih =>
    intro a S ha hS hmem
    have hne : S.Nonempty := by
      rw [← Finset.card_pos, hS]; omega
    set m := S.min' hne with hm
    have hmS : m ∈ S := Finset.min'_mem S hne
    have hS' : (S.erase m).card = k := by rw [Finset.card_erase_of_mem hmS, hS]; rfl
    have hmem' : ∀ s ∈ S.erase m, a + 2 ≤ s ∧ s % 2 = (a + 2) % 2 := by
      intro s hs
      have hs1 := Finset.mem_of_mem_erase hs
      have hsm : s ≠ m := Finset.ne_of_mem_erase hs
      have hle : m ≤ s := Finset.min'_le S s hs1
      have h1 := hmem s hs1
      have h2 := hmem m hmS
      constructor <;> omega
    have hrest := ih (a + 2) (S.erase m) (by omega) hS' hmem'
    have hma : (1 : ℚ) / m ≤ 1 / a := by
      have h2 := (hmem m hmS).1
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < a by omega)
      · exact_mod_cast h2
    rw [← Finset.add_sum_erase S _ hmS, Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range k, (1 : ℚ) / (a + 2 * (i + 1 : ℕ)) =
        ∑ i ∈ Finset.range k, (1 : ℚ) / ((a + 2 : ℕ) + 2 * i) := by
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring_nf
    simp only [Nat.cast_zero, mul_zero, add_zero] at *
    rw [e]
    push_cast at hrest ⊢
    linarith

theorem recip_bound6 : ∀ (k j : ℕ) (S : Finset ℕ), S.card = k →
    (∀ s ∈ S, 3 * j + 5 - j % 2 ≤ s ∧ s % 2 = 1 ∧ s % 3 ≠ 0) →
    ∑ s ∈ S, (1 : ℚ) / s ≤ ∑ i ∈ Finset.range k, (1 : ℚ) / ((3 * (j + i) + 5 - (j + i) % 2 : ℕ)) := by
  intro k
  induction k with
  | zero =>
    intro j S hS _
    rw [Finset.card_eq_zero] at hS
    simp [hS]
  | succ k ih =>
    intro j S hS hmem
    have hne : S.Nonempty := by
      rw [← Finset.card_pos, hS]; omega
    set m := S.min' hne with hm
    have hmS : m ∈ S := Finset.min'_mem S hne
    have hS' : (S.erase m).card = k := by rw [Finset.card_erase_of_mem hmS, hS]; rfl
    have hmem' : ∀ s ∈ S.erase m, 3 * (j + 1) + 5 - (j + 1) % 2 ≤ s ∧ s % 2 = 1 ∧ s % 3 ≠ 0 := by
      intro s hs
      have hs1 := Finset.mem_of_mem_erase hs
      have hsm : s ≠ m := Finset.ne_of_mem_erase hs
      have hle : m ≤ s := Finset.min'_le S s hs1
      have h1 := hmem s hs1
      have h2 := hmem m hmS
      refine ⟨?_, h1.2.1, h1.2.2⟩
      omega
    have hrest := ih (j + 1) (S.erase m) hS' hmem'
    have hma : (1 : ℚ) / m ≤ 1 / ((3 * j + 5 - j % 2 : ℕ) : ℚ) := by
      have h2 := (hmem m hmS).1
      apply one_div_le_one_div_of_le
      · have : 0 < 3 * j + 5 - j % 2 := by omega
        exact_mod_cast this
      · exact_mod_cast h2
    rw [← Finset.add_sum_erase S _ hmS, Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range k, (1 : ℚ) / ((3 * (j + (i + 1)) + 5 - (j + (i + 1)) % 2 : ℕ)) =
        ∑ i ∈ Finset.range k, (1 : ℚ) / ((3 * (j + 1 + i) + 5 - (j + 1 + i) % 2 : ℕ)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show j + (i + 1) = j + 1 + i by ring]
    rw [e]
    simp only [add_zero] at hma ⊢
    linarith

theorem recip_sum (n : ℕ) (h : IsIndexOneGiuga n) :
    ∑ p ∈ n.primeFactors, (1 : ℚ) / p = 1 + 1 / n := by
  obtain ⟨h1, _, _, hs⟩ := h
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have e : ∑ p ∈ n.primeFactors, ((n / p : ℕ) : ℚ) = n + 1 := by exact_mod_cast hs
  have e2 : ∀ p ∈ n.primeFactors, ((n / p : ℕ) : ℚ) = n * (1 / p) := by
    intro p hp
    rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hp)]
    · ring
    · exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum] at e
  field_simp
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_no_odd_index_one_giuga_numbers.main := by
  intro h1 h2 n h
  rcases Nat.even_or_odd n with he | ho
  · exact he
  have e := recip_sum n h
  have hn : (0 : ℚ) < 1 / n := by
    have : 1 < n := h.1
    have : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hodd : ∀ p ∈ n.primeFactors, p % 2 = 1 := by
    intro p hp
    exact Nat.odd_iff.1 (Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hp))
  by_cases h3 : 3 ∣ n
  · rcases Nat.lt_or_ge n.primeFactors.card 9 with hc | hc
    · exfalso
      have h3m : 3 ∈ n.primeFactors :=
        Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3, by have := h.1; omega⟩
      have hmem : ∀ s ∈ n.primeFactors.erase 3, 3 * 0 + 5 - 0 % 2 ≤ s ∧ s % 2 = 1 ∧ s % 3 ≠ 0 := by
        intro s hs
        have hs1 := Finset.mem_of_mem_erase hs
        have hs3 : s ≠ 3 := Finset.ne_of_mem_erase hs
        have hpr := Nat.prime_of_mem_primeFactors hs1
        have h2 := hodd s hs1
        have h22 := hpr.two_le
        have hs3' : s % 3 ≠ 0 := by
          intro h0
          have : 3 ∣ s := Nat.dvd_of_mod_eq_zero h0
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).1 this
          omega
        refine ⟨?_, h2, hs3'⟩
        omega
      have b := recip_bound6 _ 0 _ rfl hmem
      have hcard : (n.primeFactors.erase 3).card ≤ 7 := by
        rw [Finset.card_erase_of_mem h3m]; omega
      have mono : ∑ i ∈ Finset.range (n.primeFactors.erase 3).card,
          (1 : ℚ) / ((3 * (0 + i) + 5 - (0 + i) % 2 : ℕ)) ≤
          ∑ i ∈ Finset.range 7, (1 : ℚ) / ((3 * (0 + i) + 5 - (0 + i) % 2 : ℕ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hcard)
        intro i _ _
        positivity
      have hs7 : ∑ i ∈ Finset.range 7, (1 : ℚ) / ((3 * (0 + i) + 5 - (0 + i) % 2 : ℕ)) < 1 - 1 / 3 := by
        norm_num [Finset.sum_range_succ]
      rw [← Finset.add_sum_erase _ _ h3m] at e
      push_cast at e
      linarith
    · exact h1 n h h3 hc
  · rcases Nat.lt_or_ge n.primeFactors.card 21 with hc | hc
    · exfalso
      have hmem : ∀ s ∈ n.primeFactors, 3 * 0 + 5 - 0 % 2 ≤ s ∧ s % 2 = 1 ∧ s % 3 ≠ 0 := by
        intro s hs
        have hpr := Nat.prime_of_mem_primeFactors hs
        have h2 := hodd s hs
        have h22 := hpr.two_le
        have hs3' : s % 3 ≠ 0 := by
          intro h0
          have : 3 ∣ s := Nat.dvd_of_mod_eq_zero h0
          have h33 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).1 this
          subst h33
          exact h3 (Nat.dvd_of_mem_primeFactors hs)
        refine ⟨?_, h2, hs3'⟩
        have : s ≠ 3 := by
          rintro rfl
          exact h3 (Nat.dvd_of_mem_primeFactors hs)
        omega
      have b := recip_bound6 _ 0 _ rfl hmem
      have mono : ∑ i ∈ Finset.range n.primeFactors.card,
          (1 : ℚ) / ((3 * (0 + i) + 5 - (0 + i) % 2 : ℕ)) ≤
          ∑ i ∈ Finset.range 20, (1 : ℚ) / ((3 * (0 + i) + 5 - (0 + i) % 2 : ℕ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        intro i _ _
        positivity
      have hs20 : ∑ i ∈ Finset.range 20, (1 : ℚ) / ((3 * (0 + i) + 5 - (0 + i) % 2 : ℕ)) < 1 := by
        norm_num [Finset.sum_range_succ]
      linarith
    · exact h2 n h h3 hc

end OMA.R_no_odd_index_one_giuga_numbers_R1
