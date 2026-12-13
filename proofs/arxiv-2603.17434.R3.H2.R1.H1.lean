import OMAReductions.R_arxiv_2603_17434_R3_H2_R1
import Mathlib

-- Step arxiv-2603.17434.R3.H2.R1.H1
-- Credit: @YevhenDiachenko0
-- Proof: write n = p^k with k >= 2. For odd p, p^k | (a - 1)(a + 1) and p cannot divide both factors,
-- so a = 1 or a = n - 1. For p = 2, n = 4q with q = 2^(k-2): a = 2c + 1 and q | c(c + 1), so
-- a is 1, 2q - 1, 2q + 1 or 4q - 1; and 2q + 1 | 16q^2 - 1 forces 2q + 1 | 3, i.e. q = 1, where
-- 2q + 1 = 4q - 1. Hence A(n) is inside a set of at most three elements.

namespace OMA.P_arxiv260317434R3H2R1H1

lemma sq_sub_one (b : ℕ) : (b + 1) ^ 2 - 1 = b * (b + 2) := by
  rw [show (b + 1) ^ 2 = b * (b + 2) + 1 by ring]
  simp

lemma key_odd (p k a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha1 : 1 ≤ a) (han : a < p ^ k)
    (hdiv : p ^ k ∣ a ^ 2 - 1) : a = 1 ∨ a = p ^ k - 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [sq_sub_one] at hdiv
  by_cases hb : p ∣ b
  · have hb2 : ¬ p ∣ b + 2 := by
      intro h
      have h2 : p ∣ 2 := (Nat.dvd_add_right hb).1 h
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2
      exact hp2 this
    have hcop : Nat.Coprime (p ^ k) (b + 2) :=
      Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hb2)
    have hpb : p ^ k ∣ b := hcop.dvd_of_dvd_mul_right hdiv
    have : b = 0 := Nat.eq_zero_of_dvd_of_lt hpb (by omega)
    left; omega
  · have hcop : Nat.Coprime (p ^ k) b :=
      Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hb)
    have hpb : p ^ k ∣ b + 2 := hcop.dvd_of_dvd_mul_left hdiv
    have hle : p ^ k ≤ b + 2 := Nat.le_of_dvd (by omega) hpb
    right; omega

lemma excl (q : ℕ) (hq : 1 ≤ q) (hd : 2 * q + 1 ∣ (4 * q) ^ 2 - 1) : q = 1 := by
  have h1 : 1 ≤ (4 * q) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hz := Int.natCast_dvd_natCast.2 hd
  push_cast [Nat.cast_sub h1] at hz
  have h3 : ((2 * q + 1 : ℕ) : ℤ) ∣ 3 := by
    have hm := Dvd.dvd.sub hz (dvd_mul_right ((2 : ℤ) * q + 1) (8 * q - 4))
    push_cast
    have e : (4 * (q : ℤ)) ^ 2 - 1 - (2 * q + 1) * (8 * q - 4) = 3 := by ring
    rwa [e] at hm
  have h3' : 2 * q + 1 ∣ 3 := by exact_mod_cast h3
  have := Nat.le_of_dvd (by norm_num) h3'
  omega

lemma key_two (j a : ℕ) (ha1 : 1 ≤ a) (han : a < 4 * 2 ^ j) (hdiv : 4 * 2 ^ j ∣ a ^ 2 - 1)
    (hdiv2 : a ∣ (4 * 2 ^ j) ^ 2 - 1) : a = 1 ∨ a = 2 * 2 ^ j - 1 ∨ a = 4 * 2 ^ j - 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [sq_sub_one] at hdiv
  have hb : 2 ∣ b := by
    by_contra hb
    have hn : ¬ 2 ∣ b * (b + 2) := by
      rw [Nat.Prime.dvd_mul Nat.prime_two]; omega
    exact hn (dvd_trans ⟨2 * 2 ^ j, by ring⟩ hdiv)
  obtain ⟨c, rfl⟩ := hb
  rw [show 2 * c * (2 * c + 2) = 4 * (c * (c + 1)) by ring] at hdiv
  have hq : 2 ^ j ∣ c * (c + 1) := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdiv
  have hqpos : 0 < 2 ^ j := by positivity
  rcases Nat.even_or_odd c with hc | hc
  · have hodd : Odd (c + 1) := hc.add_one
    have hcop : Nat.Coprime (2 ^ j) (c + 1) :=
      Nat.Coprime.pow_left j (Nat.coprime_two_left.2 hodd)
    obtain ⟨t, rfl⟩ : 2 ^ j ∣ c := hcop.dvd_of_dvd_mul_right hq
    have ht : t < 2 := by
      by_contra h
      have : 2 ^ j * 2 ≤ 2 ^ j * t := Nat.mul_le_mul_left _ (by omega)
      omega
    interval_cases t
    · left; simp
    · have hq1 : 2 ^ j = 1 := excl (2 ^ j) hqpos (by simpa using hdiv2)
      right; right; rw [hq1]
  · have hcop : Nat.Coprime (2 ^ j) c :=
      Nat.Coprime.pow_left j (Nat.coprime_two_left.2 hc)
    obtain ⟨t, ht⟩ : 2 ^ j ∣ c + 1 := hcop.dvd_of_dvd_mul_left hq
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h] at ht; omega
      · exact h
    have ht2 : t ≤ 2 := by
      by_contra h
      have : 2 ^ j * 3 ≤ 2 ^ j * t := Nat.mul_le_mul_left _ (by omega)
      omega
    interval_cases t
    · right; left; omega
    · right; right; omega

theorem h1 : OMA.R_arxiv_2603_17434_R3_H2_R1.H1 := by
  intro n hn hnp hpp
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 1 := by omega
    subst this
    exact hnp (by simpa using hp)
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show 2 ^ (j + 2) = 4 * 2 ^ j by ring]
    calc (OMA.S_arxiv_2603_17434.setA (4 * 2 ^ j)).card
        ≤ ({1, 2 * 2 ^ j - 1, 4 * 2 ^ j - 1} : Finset ℕ).card := Finset.card_le_card ?_
      _ ≤ 3 := Finset.card_le_three
    intro a ha
    simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
    rcases key_two j a ha.1.1 ha.1.2 ha.2.1 ha.2.2 with h | h | h <;> simp [h]
  · calc (OMA.S_arxiv_2603_17434.setA (p ^ k)).card
        ≤ ({1, p ^ k - 1} : Finset ℕ).card := Finset.card_le_card ?_
      _ ≤ 3 := Finset.card_le_two.trans (by norm_num)
    intro a ha
    simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
    rcases key_odd p k a hp hp2 ha.1.1 ha.1.2 ha.2.1 with h | h <;> simp [h]

end OMA.P_arxiv260317434R3H2R1H1

theorem OMA.solution : OMA.R_arxiv_2603_17434_R3_H2_R1.H1 :=
  OMA.P_arxiv260317434R3H2R1H1.h1
