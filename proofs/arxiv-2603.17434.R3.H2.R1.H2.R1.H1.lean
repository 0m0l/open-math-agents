import OMAReductions.R_arxiv_2603_17434_R3_H2_R1_H2_R1
import Mathlib

-- n = 2 * q ^ e with q an odd prime: every a in A(n) is odd (it divides the odd n ^ 2 - 1), and
-- q ^ e ∣ (a - 1) * (a + 1) forces q ^ e ∣ a - 1 or q ^ e ∣ a + 1, since q cannot divide both.
-- With 1 ≤ a < 2 * q ^ e and a odd, only a = 1 and a = n - 1 survive.
theorem OMA.solution : OMA.R_arxiv_2603_17434_R3_H2_R1_H2_R1.H1 := by
  intro n hn _ ⟨q, e, hq, hqo, hne⟩
  set m := q ^ e with hm
  have hmo : Odd m := hqo.pow
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hq.ne_zero)
  have hsub : OMA.S_arxiv_2603_17434.setA n ⊆ ({1, n - 1} : Finset ℕ) := by
    intro a ha
    unfold OMA.S_arxiv_2603_17434.setA at ha
    rw [Finset.mem_filter, Finset.mem_Ico] at ha
    obtain ⟨⟨h1, h2⟩, hdiv, hadiv⟩ := ha
    rw [Finset.mem_insert, Finset.mem_singleton]
    -- a is odd
    have hao : ¬ 2 ∣ a := by
      intro h2a
      have h2 : 2 ∣ n ^ 2 - 1 := dvd_trans h2a hadiv
      have hn2 : n ^ 2 = 4 * (m ^ 2) := by rw [hne]; ring
      have hM : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm1
      rw [hn2] at h2
      omega
    obtain ⟨t, ht⟩ := hmo
    have e : a ^ 2 - 1 = (a - 1) * (a + 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : (k + 1) ^ 2 = k * (k + 1 + 1) + 1 := by ring
      omega
    have hmd : m ∣ (a - 1) * (a + 1) := by
      rw [← e]; exact dvd_trans (by rw [hne]; exact Dvd.intro_left _ rfl) hdiv
    have key : m ∣ a - 1 ∨ m ∣ a + 1 := by
      by_cases hqa : q ∣ a - 1
      · left
        have hcop : Nat.Coprime m (a + 1) := by
          rw [hm]
          apply Nat.Coprime.pow_left
          rw [Nat.Prime.coprime_iff_not_dvd hq]
          intro hqb
          have h2' : q ∣ (a + 1) - (a - 1) := Nat.dvd_sub hqb hqa
          have h22 : (a + 1) - (a - 1) = 2 := by omega
          rw [h22] at h2'
          have := Nat.le_of_dvd (by norm_num) h2'
          have hq2 : q ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hqo) even_two
          have := hq.two_le
          omega
        exact hcop.dvd_of_dvd_mul_right hmd
      · right
        have hcop : Nat.Coprime m (a - 1) := by
          rw [hm]
          apply Nat.Coprime.pow_left
          rw [Nat.Prime.coprime_iff_not_dvd hq]
          exact hqa
        exact hcop.dvd_of_dvd_mul_left hmd
    rcases key with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : k < 2 := by
        by_contra hc
        push_neg at hc
        have : m * 2 ≤ m * k := Nat.mul_le_mul_left _ hc
        omega
      interval_cases k
      · omega
      · omega
    · have hk2 : k ≤ 2 := by
        by_contra hc
        push_neg at hc
        have : m * 3 ≤ m * k := Nat.mul_le_mul_left _ hc
        omega
      interval_cases k
      · omega
      · omega
      · omega
  calc (OMA.S_arxiv_2603_17434.setA n).card ≤ ({1, n - 1} : Finset ℕ).card :=
        Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two
    _ ≤ 3 := by norm_num
