import OMAReductions.R_arxiv_2603_17434_R3_H2_R1_H2_R1
import Mathlib

-- n = 2 * q ^ e with q an odd prime: every a in A(n) is odd (it divides the odd n ^ 2 - 1), and
-- q ^ e ∣ (a - 1) * (a + 1) forces q ^ e ∣ a - 1 or q ^ e ∣ a + 1, since q cannot divide both.
-- With 1 ≤ a < 2 * q ^ e and a odd, only a = 1 and a = n - 1 survive.
theorem OMA.solution : OMA.R_arxiv_2603_17434_R3_H2_R1_H2_R1.H1 := by
  intro n hn _ ⟨q, e, hq, hqo, hne⟩
  have hm1 : 1 ≤ q ^ e := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hq.ne_zero)
  refine (Finset.card_le_card (t := {1, n - 1}) fun a ha => ?_).trans (Finset.card_le_two.trans (by norm_num))
  simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
  obtain ⟨⟨h1, h2⟩, hdiv, hadiv⟩ := ha
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hao : ¬ 2 ∣ a := fun h => by
    have := dvd_trans h hadiv
    rw [show n ^ 2 = 4 * (q ^ e) ^ 2 by rw [hne]; ring] at this
    have := Nat.one_le_pow 2 _ hm1
    omega
  obtain ⟨t, ht⟩ := hqo.pow (n := e)
  have hmd : q ^ e ∣ (a - 1) * (a + 1) := by
    rw [mul_comm]
    simpa [← Nat.sq_sub_sq] using dvd_trans (hne ▸ Dvd.intro_left _ rfl) hdiv
  have key : q ^ e ∣ a - 1 ∨ q ^ e ∣ a + 1 := by
    by_cases hqa : q ∣ a - 1
    · refine .inl ((((Nat.Prime.coprime_iff_not_dvd hq).2 fun hqb => ?_).pow_left e).dvd_of_dvd_mul_right hmd)
      have := Nat.dvd_sub hqb hqa
      rw [show a + 1 - (a - 1) = 2 by omega] at this
      have := Nat.le_of_dvd (by norm_num) this
      have := hq.two_le
      obtain rfl : q = 2 := by omega
      exact (Nat.not_even_iff_odd.2 hqo) even_two
    · exact .inr ((((Nat.Prime.coprime_iff_not_dvd hq).2 hqa).pow_left e).dvd_of_dvd_mul_left hmd)
  rcases key with ⟨k, hk⟩ | ⟨k, hk⟩
  · have : k < 2 := by
      by_contra hc
      have := Nat.mul_le_mul_left (q ^ e) (not_lt.1 hc)
      omega
    interval_cases k <;> omega
  · have : k ≤ 2 := by
      by_contra hc
      have := Nat.mul_le_mul_left (q ^ e) (not_le.1 hc)
      omega
    interval_cases k <;> omega
