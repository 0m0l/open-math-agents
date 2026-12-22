import OMAReductions.R_oeis_a309387_R2

namespace OMA_A309387_R2_H2

open OMA.S_oeis_a309387

/-! ## Part 1: Elementary prefix and divisor lemmas -/

private lemma mono_prefix (p : ℕ) {m n : ℕ} (h : m ≤ n) :
    usedPrefix p m ⊆ usedPrefix p n := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    intro x hx
    rw [usedPrefix]
    exact Finset.mem_insert_of_mem (ih hx)

private lemma first_value (p : ℕ) :
    leastUnusedDivisor p 1 (usedPrefix p 0) = 1 := by
  have hS : (1 : ℕ) ∈ {d : ℕ | 0 < d ∧ d ∣ p * (1 : ℕ).choose 2 ∧ d ∉ (∅ : Finset ℕ)} := by
    refine ⟨by norm_num, ?_, by simp⟩
    rw [show (1 : ℕ).choose 2 = 0 by decide, Nat.mul_zero]
    exact one_dvd 0
  change sInf {d : ℕ | 0 < d ∧ d ∣ p * (1 : ℕ).choose 2 ∧ d ∉ (∅ : Finset ℕ)} = 1
  exact le_antisymm (Nat.sInf_le hS) (le_csInf ⟨1, hS⟩ fun _ hd => hd.1)

private lemma first_prefix (p : ℕ) : usedPrefix p 1 = {1} := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, usedPrefix]
  change insert (leastUnusedDivisor p 1 (usedPrefix p 0)) (usedPrefix p 0) = {1}
  rw [first_value]
  change insert (1 : ℕ) (∅ : Finset ℕ) = {1}
  rfl

private lemma mem_usedPrefix_of_all_lt_used (p n t : ℕ) (hn : 1 ≤ n) (ht : 0 < t)
    (hdvd : t ∣ p * n.choose 2)
    (hprev : ∀ d, 0 < d → d < t → d ∣ p * n.choose 2 → d ∈ usedPrefix p (n - 1)) :
    t ∈ usedPrefix p n := by
  by_cases seen : t ∈ usedPrefix p (n - 1)
  · exact mono_prefix p (by omega) seen
  · let S := {d : ℕ | 0 < d ∧ d ∣ p * n.choose 2 ∧ d ∉ usedPrefix p (n - 1)}
    have hMem : t ∈ S := ⟨ht, hdvd, seen⟩
    have hL : leastUnusedDivisor p n (usedPrefix p (n - 1)) = t := by
      change sInf S = t
      apply le_antisymm
      · exact Nat.sInf_le hMem
      · apply le_csInf ⟨t, hMem⟩
        rintro d ⟨hdpos, hddvd, hdnot⟩
        by_contra hle
        exact hdnot (hprev d hdpos (Nat.lt_of_not_le hle) hddvd)
    have hsuc : n = (n - 1) + 1 := by omega
    rw [hsuc, usedPrefix, show (n - 1) + 1 = n by omega, hL]
    exact Finset.mem_insert_self _ _

private lemma mem_usedPrefix_or_of_all_lt_used (p n t₁ t₂ : ℕ) (hn : 1 ≤ n)
    (ht₁ : 0 < t₁) (hlt : t₁ < t₂)
    (hdvd₁ : t₁ ∣ p * n.choose 2) (hdvd₂ : t₂ ∣ p * n.choose 2)
    (hprev : ∀ d, 0 < d → d < t₂ → d ≠ t₁ → d ∣ p * n.choose 2 → d ∈ usedPrefix p (n - 1)) :
    t₁ ∈ usedPrefix p n ∨ t₂ ∈ usedPrefix p n := by
  by_cases h1 : t₁ ∈ usedPrefix p (n - 1)
  · right
    refine mem_usedPrefix_of_all_lt_used p n t₂ hn (by omega) hdvd₂ ?_
    intro d hdpos hdlt hddvd
    by_cases hdeq : d = t₁
    · rwa [hdeq]
    · exact hprev d hdpos hdlt hdeq hddvd
  · left
    refine mem_usedPrefix_of_all_lt_used p n t₁ hn ht₁ hdvd₁ ?_
    intro d hdpos hdlt hddvd
    exact hprev d hdpos (by omega) (by omega) hddvd

private lemma p_mem_two (p : ℕ) (hp : p.Prime) : p ∈ usedPrefix p 2 := by
  have hc2 : (2 : ℕ).choose 2 = 1 := by decide
  refine mem_usedPrefix_of_all_lt_used p 2 p (by omega) hp.pos
    (by rw [hc2]; exact dvd_mul_right p 1) ?_
  intro d hdpos hdlt hddvd
  rw [hc2, mul_one] at hddvd
  rcases (Nat.dvd_prime hp).mp hddvd with rfl | rfl
  · rw [show 2 - 1 = 1 by rfl, first_prefix]
    exact Finset.mem_singleton_self 1
  · omega

private lemma all_half_covered (p : ℕ) :
    ∀ d : ℕ, 0 < d → d ∈ usedPrefix p (2 * d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have hchoose : (2 * d).choose 2 = d * (2 * d - 1) := by
      rw [Nat.choose_two_right, Nat.mul_assoc]
      exact Nat.mul_div_cancel_left (d * (2 * d - 1)) (by norm_num : 0 < 2)
    refine mem_usedPrefix_of_all_lt_used p (2 * d) d (by omega) hd ?_ ?_
    · rw [hchoose]
      exact ⟨p * (2 * d - 1), by ring⟩
    · intro e hepos helt _
      exact mono_prefix p (by omega) (ih e helt hepos)

private lemma odd_mem_add_one (p K : ℕ) (hp : Odd p) (hK : Odd K) :
    K ∈ usedPrefix p (K + 1) := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    have hKpos : 0 < K := hK.pos
    have hmod : K % 4 = 1 ∨ K % 4 = 3 := by
      obtain ⟨t, ht⟩ := hK
      omega
    rcases hmod with hmod | hmod
    · have hhalf : Odd ((K + 1) / 2) := ⟨(K - 1) / 4, by omega⟩
      have hchoose : (K + 1).choose 2 = K * ((K + 1) / 2) := by
        rw [Nat.choose_two_right, show K + 1 - 1 = K by omega, Nat.mul_comm (K + 1) K]
        exact Nat.mul_div_assoc K (by omega : 2 ∣ K + 1)
      have hoddprod : Odd (p * (K + 1).choose 2) := by
        rw [hchoose]
        exact Odd.mul hp (Odd.mul hK hhalf)
      refine mem_usedPrefix_of_all_lt_used p (K + 1) K (by omega) hKpos ?_ ?_
      · rw [hchoose]
        exact ⟨p * ((K + 1) / 2), by ring⟩
      · intro d _ hdlt hddvd
        have hdodd : Odd d := Odd.of_dvd_nat hoddprod hddvd
        have hmemd : d ∈ usedPrefix p (d + 1) := ih d hdlt hdodd
        obtain ⟨a, ha⟩ := hdodd
        obtain ⟨b, hb⟩ := hK
        exact mono_prefix p (by omega) hmemd
    · have hhalf : Odd ((K - 1) / 2) := ⟨(K - 3) / 4, by omega⟩
      have hchoose : K.choose 2 = K * ((K - 1) / 2) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_assoc K (by omega : 2 ∣ K - 1)
      have hoddprod : Odd (p * K.choose 2) := by
        rw [hchoose]
        exact Odd.mul hp (Odd.mul hK hhalf)
      have hmemK : K ∈ usedPrefix p K := by
        refine mem_usedPrefix_of_all_lt_used p K K (by omega) hKpos ?_ ?_
        · rw [hchoose]
          exact ⟨p * ((K - 1) / 2), by ring⟩
        · intro d _ hdlt hddvd
          have hdodd : Odd d := Odd.of_dvd_nat hoddprod hddvd
          have hmemd : d ∈ usedPrefix p (d + 1) := ih d hdlt hdodd
          obtain ⟨a, ha⟩ := hdodd
          obtain ⟨b, hb⟩ := hK
          exact mono_prefix p (by omega) hmemd
      exact mono_prefix p (by omega) hmemK

private lemma odd_three_mod_four_mem (p K : ℕ) (hp : Odd p) (hmod : K % 4 = 3) :
    K ∈ usedPrefix p K := by
  have hK : Odd K := ⟨K / 2, by omega⟩
  have hhalf : Odd ((K - 1) / 2) := ⟨(K - 3) / 4, by omega⟩
  have hchoose : K.choose 2 = K * ((K - 1) / 2) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_assoc K (by omega : 2 ∣ K - 1)
  have hoddprod : Odd (p * K.choose 2) := by
    rw [hchoose]
    exact Odd.mul hp (Odd.mul hK hhalf)
  refine mem_usedPrefix_of_all_lt_used p K K (by omega) hK.pos ?_ ?_
  · rw [hchoose]
    exact ⟨p * ((K - 1) / 2), by ring⟩
  · intro d _ hdlt hddvd
    have hdodd : Odd d := Odd.of_dvd_nat hoddprod hddvd
    have hmemd : d ∈ usedPrefix p (d + 1) := odd_mem_add_one p d hp hdodd
    obtain ⟨a, ha⟩ := hdodd
    exact mono_prefix p (by omega) hmemd

/-! ### Miracle Lemma 1: `4 * k ∈ usedPrefix p (7 * k)` -/

private lemma four_mul_k_mem_seven_mul_k {p k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : k.Prime) (hk8 : k % 8 = 7) (h2kp : 2 * k < p) :
    4 * k ∈ usedPrefix p (7 * k) := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hk7 : 7 ≤ k := by omega
  have hchoose : (7 * k).choose 2 = 7 * k * ((7 * k - 1) / 2) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_assoc (7 * k) (by omega : 2 ∣ 7 * k - 1)
  have h4div : 4 ∣ (7 * k - 1) / 2 := ⟨(7 * k - 1) / 8, by omega⟩
  have hdvd4k : 4 * k ∣ p * (7 * k).choose 2 := by
    rw [hchoose]
    obtain ⟨t, ht⟩ := h4div
    refine ⟨p * 7 * t, ?_⟩
    rw [ht]
    ring
  refine mem_usedPrefix_of_all_lt_used p (7 * k) (4 * k) (by omega) (by omega) hdvd4k ?_
  intro d hdpos hdlt hddvd
  by_cases hpd : p ∣ d
  · obtain ⟨e, rfl⟩ := hpd
    have he1 : e = 1 := by
      have he0 : e ≠ 0 := by intro h; subst h; simp at hdpos
      have he2 : e < 2 := by nlinarith
      omega
    subst he1
    rw [mul_one]
    exact mono_prefix p (by omega) (p_mem_two p hp)
  · have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpd
    have hdC : d ∣ 7 * k * ((7 * k - 1) / 2) := by
      rw [← hchoose]
      exact hcop.symm.dvd_of_dvd_mul_left hddvd
    by_cases hsmall : 2 * d ≤ 7 * k - 1
    · exact mono_prefix p hsmall (all_half_covered p d hdpos)
    · by_cases hdodd : Odd d
      · exact mono_prefix p (by omega) (odd_mem_add_one p d hpodd hdodd)
      · obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdC
        have h7kodd : Odd (7 * k) := ⟨(7 * k - 1) / 2, by omega⟩
        have haodd : Odd a := Odd.of_dvd_nat h7kodd ha
        have hbeven : Even b := by
          rcases Nat.even_or_odd b with he | ho
          · exact he
          · exact absurd (Odd.mul haodd ho) hdodd
        have hbpos : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hdpos)
        have hble : b ≤ (7 * k - 1) / 2 := Nat.le_of_dvd (by omega) hb
        have ha2 : 2 ≤ a := by
          by_contra h
          have ha0 : a ≠ 0 := by rintro rfl; simp at hdpos
          have ha1 : a = 1 := by omega
          subst ha1
          omega
        obtain ⟨a₁, a₂, ha₁, ha₂, rfl⟩ := Nat.dvd_mul.mp ha
        rcases (Nat.dvd_prime Nat.prime_seven).mp ha₁ with rfl | rfl <;>
        rcases (Nat.dvd_prime hk).mp ha₂ with ha2_1 | ha2_k
        · subst ha2_1; omega
        · subst a₂
          rw [one_mul] at hdlt hsmall ⊢
          obtain ⟨r, hr⟩ := hbeven
          have hrpos : 1 ≤ r := by omega
          by_cases hr1 : r = 1
          · rw [hr, hr1] at hsmall; omega
          · have hb4 : 4 ≤ b := by omega
            have : 4 * k ≤ k * b := by nlinarith
            omega
        · subst ha2_1
          rw [mul_one] at hdlt hsmall ⊢
          obtain ⟨m, hm⟩ := hb
          have h2bm : 2 * (b * m) = 7 * k - 1 := by omega
          have hm6 : m ≤ 6 := by nlinarith
          have hstep : 7 * (7 * k - 1) = 14 * b * m := by rw [← h2bm]; ring
          have hbound : 14 * b * m ≤ 12 * (7 * b) := by nlinarith
          omega
        · subst a₂
          have hb2 : 2 ≤ b := by obtain ⟨r, hr⟩ := hbeven; omega
          have : 14 * k ≤ 7 * k * b := by nlinarith
          omega

/-! ### Miracle Lemma 2: At `n = 8 * k`, every divisor `< 4 * p` other than `2 * p` is used -/

private lemma all_other_divisors_used_eight_mul_k {p k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : k.Prime) (hk840 : k % 840 = 751)
    (h4p9k : 4 * p < 9 * k) (h2kp : 2 * k < p) :
    ∀ d, 0 < d → d < 4 * p → d ≠ 2 * p → d ∣ p * (8 * k).choose 2 →
      d ∈ usedPrefix p (8 * k - 1) := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hk8 : k % 8 = 7 := by omega
  have hkge : 751 ≤ k := by omega
  have hchoose : (8 * k).choose 2 = 4 * k * (8 * k - 1) := by
    rw [Nat.choose_two_right, show 8 * k * (8 * k - 1) = 2 * (4 * k * (8 * k - 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)
  have h4k_used : 4 * k ∈ usedPrefix p (8 * k - 1) :=
    mono_prefix p (by omega) (four_mul_k_mem_seven_mul_k hp hp2 hk hk8 h2kp)
  have hndvd3 : ¬ 3 ∣ (8 * k - 1) := by omega
  have hndvd5 : ¬ 5 ∣ (8 * k - 1) := by omega
  have hndvd7 : ¬ 7 ∣ (8 * k - 1) := by omega
  intro d hdpos hdlt hdne hddvd
  by_cases hpd : p ∣ d
  · obtain ⟨e, rfl⟩ := hpd
    have hepos : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hdpos)
    have helt4 : e < 4 := by nlinarith
    have hecases : e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases hecases with rfl | rfl | rfl
    · rw [mul_one]
      exact mono_prefix p (by omega) (p_mem_two p hp)
    · exact absurd (by ring) hdne
    · have hodd3p : Odd (p * 3) := Odd.mul hpodd ⟨1, by omega⟩
      exact mono_prefix p (by omega) (odd_mem_add_one p (p * 3) hpodd hodd3p)
  · have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpd
    have hdC : d ∣ 4 * k * (8 * k - 1) := by
      rw [← hchoose]
      exact hcop.symm.dvd_of_dvd_mul_left hddvd
    by_cases hsmall : 2 * d ≤ 8 * k - 1
    · exact mono_prefix p hsmall (all_half_covered p d hdpos)
    · by_cases h4keq : d = 4 * k
      · rwa [h4keq]
      · by_cases hodd_le : Odd d ∧ d ≤ 8 * k - 1
        · rcases lt_or_eq_of_le hodd_le.2 with hlt' | heq'
          · exact mono_prefix p (by omega) (odd_mem_add_one p d hpodd hodd_le.1)
          · rw [heq']
            exact odd_three_mod_four_mem p (8 * k - 1) hpodd (by omega)
        · have hdgt4k : 4 * k < d := by omega
          have hdlt9k : d < 9 * k := by omega
          obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdC
          have h8k1odd : Odd (8 * k - 1) := ⟨4 * k - 1, by omega⟩
          have hbodd : Odd b := Odd.of_dvd_nat h8k1odd hb
          have hble : b ≤ 8 * k - 1 := Nat.le_of_dvd (by omega) hb
          obtain ⟨a₁, a₂, ha₁, ha₂, rfl⟩ := Nat.dvd_mul.mp ha
          have ha₁_cases : a₁ = 1 ∨ a₁ = 2 ∨ a₁ = 4 := by
            have hle : a₁ ≤ 4 := Nat.le_of_dvd (by norm_num) ha₁
            have hpos : 0 < a₁ := Nat.pos_of_dvd_of_pos ha₁ (by norm_num)
            have : a₁ ≠ 3 := by intro h; subst h; norm_num at ha₁
            omega
          rcases ha₁_cases with rfl | rfl | rfl <;>
          rcases (Nat.dvd_prime hk).mp ha₂ with ha2_1 | ha2_k
          · subst ha2_1
            rw [one_mul, one_mul] at hodd_le ⊢
            exact absurd ⟨hbodd, hble⟩ hodd_le
          · subst a₂
            rw [one_mul] at hdlt9k hodd_le ⊢
            have hkodd : Odd k := ⟨k / 2, by omega⟩
            have hkbodd : Odd (k * b) := Odd.mul hkodd hbodd
            have hgt : 8 * k - 1 < k * b := by
              by_contra hle'
              exact hodd_le ⟨hkbodd, by omega⟩
            have hgt2 : 8 * k ≤ k * b := by omega
            have hb8 : 8 ≤ b := by nlinarith
            obtain ⟨t, ht⟩ := hbodd
            have hb9 : 9 ≤ b := by omega
            have : 9 * k ≤ k * b := by nlinarith
            omega
          · subst ha2_1
            rw [mul_one] at hdgt4k hdlt ⊢
            obtain ⟨m, hm⟩ := hb
            have hmodd : Odd m := Odd.of_dvd_nat h8k1odd ⟨b, by linarith⟩
            have hbgt2k : 2 * k < b := by omega
            have hmlt4 : m < 4 := by nlinarith
            have hmcases : m = 1 ∨ m = 3 := by obtain ⟨t, ht⟩ := hmodd; omega
            rcases hmcases with rfl | rfl
            · rw [mul_one] at hm
              omega
            · exact absurd ⟨b, by linarith⟩ hndvd3
          · subst a₂
            have hbgt2 : 2 < b := by nlinarith
            have hblt5 : b < 5 := by nlinarith
            obtain ⟨t, ht⟩ := hbodd
            have hb3 : b = 3 := by omega
            subst hb3
            exact absurd hb hndvd3
          · subst ha2_1
            rw [mul_one] at hdgt4k hdlt ⊢
            obtain ⟨m, hm⟩ := hb
            have hmodd : Odd m := Odd.of_dvd_nat h8k1odd ⟨b, by linarith⟩
            have hbgtk : k < b := by omega
            have hmlt8 : m < 8 := by nlinarith
            have hmcases : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 := by obtain ⟨t, ht⟩ := hmodd; omega
            rcases hmcases with rfl | rfl | rfl | rfl
            · rw [mul_one] at hm
              omega
            · exact absurd ⟨b, by linarith⟩ hndvd3
            · exact absurd ⟨b, by linarith⟩ hndvd5
            · exact absurd ⟨b, by linarith⟩ hndvd7
          · subst a₂
            have hbgt1 : 1 < b := by nlinarith
            have hblt3 : b < 3 := by nlinarith
            obtain ⟨t, ht⟩ := hbodd
            omega

private lemma four_mul_p_mem_of_two_primes {p q k₁ k₂ : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (h4pq : p * 4 < q)
    (hk₁ : k₁.Prime) (hk₁_840 : k₁ % 840 = 751) (h4p9k₁ : 4 * p < 9 * k₁) (h2k₁p : 2 * k₁ < p)
    (hk₂ : k₂.Prime) (hk₂_840 : k₂ % 840 = 751) (h4p9k₂ : 4 * p < 9 * k₂) (h2k₂p : 2 * k₂ < p)
    (hklt : k₁ < k₂) :
    p * 4 ∈ usedPrefix p (q - 1) := by
  have hchoose (k : ℕ) : (8 * k).choose 2 = 4 * k * (8 * k - 1) := by
    rw [Nat.choose_two_right, show 8 * k * (8 * k - 1) = 2 * (4 * k * (8 * k - 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)
  have hdvd2p (k : ℕ) : 2 * p ∣ p * (8 * k).choose 2 := by
    rw [hchoose k]
    exact ⟨2 * k * (8 * k - 1), by ring⟩
  have hdvd4p (k : ℕ) : 4 * p ∣ p * (8 * k).choose 2 := by
    rw [hchoose k]
    exact ⟨k * (8 * k - 1), by ring⟩
  have hstep1 : 2 * p ∈ usedPrefix p (8 * k₁) ∨ 4 * p ∈ usedPrefix p (8 * k₁) := by
    refine mem_usedPrefix_or_of_all_lt_used p (8 * k₁) (2 * p) (4 * p)
      (by omega) (by have := hp.pos; omega) (by have := hp.pos; omega)
      (hdvd2p k₁) (hdvd4p k₁) ?_
    exact all_other_divisors_used_eight_mul_k hp hp2 hk₁ hk₁_840 h4p9k₁ h2k₁p
  rcases hstep1 with h2p_mem | h4p_mem
  · have h2p_prev : 2 * p ∈ usedPrefix p (8 * k₂ - 1) :=
      mono_prefix p (by omega) h2p_mem
    have h4p_k₂ : 4 * p ∈ usedPrefix p (8 * k₂) := by
      refine mem_usedPrefix_of_all_lt_used p (8 * k₂) (4 * p)
        (by omega) (by have := hp.pos; omega) (hdvd4p k₂) ?_
      intro d hdpos hdlt hddvd
      by_cases hdeq : d = 2 * p
      · rwa [hdeq]
      · exact all_other_divisors_used_eight_mul_k hp hp2 hk₂ hk₂_840 h4p9k₂ h2k₂p
          d hdpos hdlt hdeq hddvd
    have hmem := mono_prefix p (by omega : 8 * k₂ ≤ q - 1) h4p_k₂
    rwa [mul_comm]
  · have hmem := mono_prefix p (by omega : 8 * k₁ ≤ q - 1) h4p_mem
    rwa [mul_comm]

/-! ## Part 2: Prime Number Theorem in Arithmetic Progressions via Wiener-Ikehara -/

section PNTInAP

open MeasureTheory Filter Topology ArithmeticFunction

private noncomputable def psiAP (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n

private noncomputable def thetaAP (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a), Real.log n

private noncomputable def S_ap (q : ℕ) (a : ZMod q) (t : ℝ) : ℝ :=
  Real.exp (-t) * psiAP q a (Real.exp t)

private noncomputable def H_ap (q : ℕ) [NeZero q] (a : ZMod q) (s : ℂ) : ℂ :=
  (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (1 + s) - (q.totient : ℂ)⁻¹) / (1 + s)

private noncomputable def K (w : ℝ) : ℝ :=
  (Real.sinc w) ^ 2

/-! ### Basic properties of `psiAP`, `thetaAP`, `S_ap`, `H_ap` -/

private lemma psiAP_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) : 0 ≤ psiAP q a x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a _

private lemma psiAP_mono (q : ℕ) (a : ZMod q) : Monotone (psiAP q a) := by
  intro x y hxy
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
    ArithmeticFunction.vonMangoldt.residueClass_nonneg a _)
  exact Finset.Ioc_subset_Ioc_right (Nat.floor_mono hxy)

private lemma psiAP_le_psi (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiAP q a x ≤ Chebyshev.psi x := by
  unfold psiAP Chebyshev.psi
  exact Finset.sum_le_sum fun n _ => ArithmeticFunction.vonMangoldt.residueClass_le a n

private lemma S_ap_nonneg (q : ℕ) (a : ZMod q) (t : ℝ) : 0 ≤ S_ap q a t :=
  mul_nonneg (Real.exp_nonneg _) (psiAP_nonneg q a _)

private lemma S_ap_le (q : ℕ) (a : ZMod q) (t : ℝ) : S_ap q a t ≤ Real.log 4 + 4 := by
  unfold S_ap
  have h1 : psiAP q a (Real.exp t) ≤ (Real.log 4 + 4) * Real.exp t :=
    (psiAP_le_psi q a (Real.exp t)).trans (Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t))
  calc
    Real.exp (-t) * psiAP q a (Real.exp t)
        ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    _ = (Real.log 4 + 4) * (Real.exp (-t) * Real.exp t) := by ring
    _ = Real.log 4 + 4 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma measurable_S_ap (q : ℕ) (a : ZMod q) : Measurable (S_ap q a) :=
  (Real.continuous_exp.comp continuous_neg).measurable.mul
    ((psiAP_mono q a).measurable.comp Real.continuous_exp.measurable)

private lemma thetaAP_le_psiAP (q : ℕ) (a : ZMod q) (x : ℝ) :
    thetaAP q a x ≤ psiAP q a x := by
  unfold thetaAP psiAP
  calc
    ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a), Real.log n
        = ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a),
            ArithmeticFunction.vonMangoldt.residueClass a n := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hmem := (Finset.mem_filter.mp hn).2
          simp [ArithmeticFunction.vonMangoldt.residueClass, hmem.2,
            ArithmeticFunction.vonMangoldt_apply_prime hmem.1]
    _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a _)

private lemma psiAP_sub_thetaAP_le (q : ℕ) (a : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    psiAP q a x - thetaAP q a x ≤ 2 * Real.sqrt x * Real.log x := by
  have htheta : thetaAP q a x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt.residueClass a n := by
    unfold thetaAP
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hp : n.Prime
    · by_cases ha : (n : ZMod q) = a
      · simp [ArithmeticFunction.vonMangoldt.residueClass, hp, ha,
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      · simp [ArithmeticFunction.vonMangoldt.residueClass, hp, ha]
    · simp [hp]
  have hsplit : psiAP q a x - thetaAP q a x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt.residueClass a n := by
    rw [htheta, psiAP]
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime
      (fun n => ArithmeticFunction.vonMangoldt.residueClass a n)
    linarith
  calc
    psiAP q a x - thetaAP q a x
        = ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt.residueClass a n := hsplit
    _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
            ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum fun n _ => ArithmeticFunction.vonMangoldt.residueClass_le a n
    _ = Chebyshev.psi x - Chebyshev.theta x := (Chebyshev.psi_sub_theta_eq_sum_not_prime x).symm
    _ ≤ 2 * Real.sqrt x * Real.log x := Chebyshev.psi_sub_theta_le hx

private lemma continuousOn_H_ap (q : ℕ) [NeZero q] (a : ZMod q) :
    ContinuousOn (H_ap q a) {s : ℂ | 0 ≤ s.re} := by
  unfold H_ap
  have hshift : ContinuousOn (fun s : ℂ => (1 : ℂ) + s) {s : ℂ | 0 ≤ s.re} :=
    (continuous_const.add continuous_id).continuousOn
  have hmaps : Set.MapsTo (fun s : ℂ => (1 : ℂ) + s) {s : ℂ | 0 ≤ s.re} {z : ℂ | 1 ≤ z.re} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.one_re] at hs ⊢
    linarith
  have hnum : ContinuousOn
      (fun s : ℂ => ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a (1 + s) -
        (q.totient : ℂ)⁻¹) {s : ℂ | 0 ≤ s.re} :=
    ((ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux a).comp hshift hmaps).sub
      continuousOn_const
  refine hnum.div hshift fun s hs => ?_
  intro hzero
  have hre : ((1 : ℂ) + s).re = 0 := by rw [hzero]; simp
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.one_re] at hs hre
  linarith

/-! ### Properties of the Fejer kernel `K w = (Real.sinc w)^2` -/

private lemma continuous_K : Continuous K :=
  Real.continuous_sinc.pow 2

private lemma K_nonneg (w : ℝ) : 0 ≤ K w :=
  sq_nonneg _

private lemma K_zero : K 0 = 1 := by
  simp [K]

private lemma K_neg (w : ℝ) : K (-w) = K w := by
  by_cases hw : w = 0
  · simp [hw]
  · simp [K, Real.sinc, hw, Real.sin_neg, div_neg, neg_div]

private lemma K_le_bound (w : ℝ) : K w ≤ 2 * (1 + w ^ 2)⁻¹ := by
  have hpos : 0 < 1 + w ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  by_cases hw : |w| ≤ 1
  · have hK1 : K w ≤ 1 := by
      unfold K
      have h1 := Real.abs_sinc_le_one w
      nlinarith [abs_le.mp h1]
    have hw2 : w ^ 2 ≤ 1 := by nlinarith [abs_le.mp hw]
    nlinarith [K_nonneg w]
  · have hw' : 1 < |w| := lt_of_not_ge hw
    have hw0 : w ≠ 0 := by
      intro h; subst h; simp at hw'; linarith
    have hw2 : 1 ≤ w ^ 2 := by
      nlinarith [sq_abs w, abs_nonneg w]
    have hKinv : K w * w ^ 2 ≤ 1 := by
      unfold K
      rw [Real.sinc, if_neg hw0, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hw0)]
      have h1 := Real.abs_sin_le_one w
      nlinarith [abs_le.mp h1]
    have h1 : K w * (1 + w ^ 2) ≤ K w * (2 * w ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (K_nonneg w)
    linarith

private lemma integrable_K : Integrable K := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' continuous_K.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (K_nonneg w)]
  exact K_le_bound w

private lemma integral_K_pos : 0 < ∫ w : ℝ, K w := by
  have hcont : ContinuousAt K 0 := continuous_K.continuousAt
  have hhalf : (1 / 2 : ℝ) < K 0 := by rw [K_zero]; norm_num
  have hev : ∀ᶠ w in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < K w :=
    hcont.eventually (Ioi_mem_nhds hhalf)
  obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  have hr2 : 0 < r / 2 := by linarith
  have hbound : ∀ w ∈ Set.Icc (-(r / 2)) (r / 2), (1 / 2 : ℝ) ≤ K w := by
    intro w hw
    apply le_of_lt
    apply hr
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hw.1, hw.2]
  have h1 : ∫ _ in Set.Icc (-(r / 2)) (r / 2), (1 / 2 : ℝ) ≤
      ∫ w in Set.Icc (-(r / 2)) (r / 2), K w :=
    setIntegral_mono_on (integrableOn_const (by simp)) integrable_K.integrableOn
      measurableSet_Icc hbound
  have h2 : ∫ w in Set.Icc (-(r / 2)) (r / 2), K w ≤ ∫ w : ℝ, K w :=
    setIntegral_le_integral integrable_K (Eventually.of_forall K_nonneg)
  have hvol : ∫ _ in Set.Icc (-(r / 2)) (r / 2), (1 / 2 : ℝ) = r / 2 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    ring
  linarith

private lemma tendsto_setIntegral_Icc_K :
    Tendsto (fun A : ℝ => ∫ w in Set.Icc (-A) A, K w) atTop (𝓝 (∫ w : ℝ, K w)) := by
  have heq : (fun A : ℝ => ∫ w in Set.Icc (-A) A, K w) =
      (fun A : ℝ => ∫ w : ℝ, Set.indicator (Set.Icc (-A) A) K w) := by
    ext A; exact (integral_indicator measurableSet_Icc).symm
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence K ?_ ?_ integrable_K ?_
  · exact Eventually.of_forall fun A =>
      continuous_K.aestronglyMeasurable.indicator measurableSet_Icc
  · exact Eventually.of_forall fun A => Eventually.of_forall fun w => by
      by_cases hw : w ∈ Set.Icc (-A) A
      · simp [hw, Real.norm_of_nonneg (K_nonneg w)]
      · simp [hw, K_nonneg w]
  · refine Eventually.of_forall fun w => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |w|] with A hA
    have hw : w ∈ Set.Icc (-A) A := by
      rw [Set.mem_Icc]
      exact abs_le.mp hA
    simp [hw]

private lemma tendsto_setIntegral_Ioi_K :
    Tendsto (fun B : ℝ => ∫ w in Set.Ioi B, K w) atBot (𝓝 (∫ w : ℝ, K w)) := by
  have heq : (fun B : ℝ => ∫ w in Set.Ioi B, K w) =
      (fun B : ℝ => ∫ w : ℝ, Set.indicator (Set.Ioi B) K w) := by
    ext B; exact (integral_indicator measurableSet_Ioi).symm
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence K ?_ ?_ integrable_K ?_
  · exact Eventually.of_forall fun B =>
      continuous_K.aestronglyMeasurable.indicator measurableSet_Ioi
  · exact Eventually.of_forall fun B => Eventually.of_forall fun w => by
      by_cases hw : w ∈ Set.Ioi B
      · simp [hw, Real.norm_of_nonneg (K_nonneg w)]
      · simp [hw, K_nonneg w]
  · refine Eventually.of_forall fun w => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot w] with B hB
    have hw : w ∈ Set.Ioi B := hB
    simp [hw]

private lemma fejer_kernel_eq {lam : ℝ} (hlam : 0 < lam) (v : ℝ) :
    ∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)))
      = ((2 * lam * K (lam * v) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_of_le (by linarith : -2 * lam ≤ 2 * lam)]
  let g : ℝ → ℂ := fun y =>
    (((1 - |y| / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)))
  have hcont : Continuous g := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_abs.div_const _))
    · exact Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hsplit : (∫ y in (-2 * lam)..(2 * lam), g y) =
      (∫ y in (-2 * lam)..(0 : ℝ), g y) + (∫ y in (0 : ℝ)..(2 * lam), g y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  change (∫ y in (-2 * lam)..(2 * lam), g y) = _
  rw [hsplit]
  have hneg : (∫ y in (-2 * lam)..(0 : ℝ), g y) = ∫ y in (0 : ℝ)..(2 * lam), g (-y) := by
    have h := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := 2 * lam)
    rw [neg_zero, ← neg_mul] at h
    exact h.symm
  have hneg_int : IntervalIntegrable (fun y => g (-y)) volume 0 (2 * lam) :=
    (hcont.comp continuous_neg).intervalIntegrable _ _
  rw [hneg, ← intervalIntegral.integral_add hneg_int (hcont.intervalIntegrable _ _)]
  have hcomb : ∫ y in (0 : ℝ)..(2 * lam), (g (-y) + g y) =
      ∫ y in (0 : ℝ)..(2 * lam), (((1 - y / (2 * lam)) * (2 * Real.cos (y * v)) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * lam)] at hy
    have habs : |y| = y := abs_of_nonneg hy.1
    have hcos : Complex.exp (Complex.I * ((-y : ℝ) : ℂ) * (v : ℂ)) +
        Complex.exp (Complex.I * (y : ℂ) * (v : ℂ)) = ((2 * Real.cos (y * v) : ℝ) : ℂ) := by
      have h1 : Complex.I * (y : ℂ) * (v : ℂ) = ((y * v : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : Complex.I * ((-y : ℝ) : ℂ) * (v : ℂ) = -(((y * v : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      have hc : ((2 * Real.cos (y * v) : ℝ) : ℂ) = 2 * Complex.cos ((y * v : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
      rw [h1, h2, add_comm, hc, Complex.cos]
      ring
    simp only [g, abs_neg, habs]
    calc
      ((1 - y / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-y : ℝ) : ℂ) * (v : ℂ)) +
          ((1 - y / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (v : ℂ))
          = ((1 - y / (2 * lam) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((-y : ℝ) : ℂ) * (v : ℂ)) +
                Complex.exp (Complex.I * (y : ℂ) * (v : ℂ))) := by ring
      _ = ((1 - y / (2 * lam) : ℝ) : ℂ) * ((2 * Real.cos (y * v) : ℝ) : ℂ) := by rw [hcos]
      _ = (((1 - y / (2 * lam)) * (2 * Real.cos (y * v)) : ℝ) : ℂ) := by push_cast; ring
  rw [hcomb, intervalIntegral.integral_ofReal]
  congr 1
  by_cases hv : v = 0
  · subst hv
    simp only [mul_zero, Real.cos_zero, mul_one, K_zero]
    let F : ℝ → ℝ := fun y => 2 * y - y ^ 2 / (2 * lam)
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) (2 * lam),
        HasDerivAt F ((1 - y / (2 * lam)) * 2) y := by
      intro y _
      have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 y := by
        simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / (2 * lam)) (2 * y / (2 * lam)) y := by
        simpa using ((hasDerivAt_pow 2 y).div_const (2 * lam))
      have h3 : HasDerivAt F (2 - 2 * y / (2 * lam)) y := h1.fun_sub h2
      convert h3 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub (continuous_id.div_const _)).mul continuous_const).intervalIntegrable _ _)]
    dsimp [F]
    field_simp [hlam.ne']
    ring
  · let F : ℝ → ℝ := fun y =>
      2 * ((1 - y / (2 * lam)) * Real.sin (y * v) / v - Real.cos (y * v) / (2 * lam * v ^ 2))
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) (2 * lam),
        HasDerivAt F ((1 - y / (2 * lam)) * (2 * Real.cos (y * v))) y := by
      intro y _
      have hlin : HasDerivAt (fun y : ℝ => 1 - y / (2 * lam)) (-(1 / (2 * lam))) y := by
        rw [show -(1 / (2 * lam)) = 0 - 1 / (2 * lam) by ring]
        exact (hasDerivAt_const y (1 : ℝ)).fun_sub ((hasDerivAt_id y).div_const (2 * lam))
      have hmul : HasDerivAt (fun y : ℝ => y * v) v y := by
        simpa using (hasDerivAt_id y).mul_const v
      have hsin : HasDerivAt (fun y : ℝ => Real.sin (y * v)) (Real.cos (y * v) * v) y :=
        hmul.sin
      have hcos : HasDerivAt (fun y : ℝ => Real.cos (y * v)) (-Real.sin (y * v) * v) y :=
        hmul.cos
      have hprod := (((hlin.fun_mul hsin).div_const v).fun_sub
        (hcos.div_const (2 * lam * v ^ 2))).const_mul (2 : ℝ)
      rw [show (1 - y / (2 * lam)) * (2 * Real.cos (y * v)) =
          2 * ((-(1 / (2 * lam)) * Real.sin (y * v) +
            (1 - y / (2 * lam)) * (Real.cos (y * v) * v)) / v -
            (-Real.sin (y * v) * v) / (2 * lam * v ^ 2)) by
        field_simp [hlam.ne', hv]; ring]
      exact hprod
    have hint : IntervalIntegrable (fun y => (1 - y / (2 * lam)) * (2 * Real.cos (y * v)))
        volume 0 (2 * lam) :=
      ((continuous_const.sub (continuous_id.div_const _)).mul
        (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hlv : lam * v ≠ 0 := mul_ne_zero hlam.ne' hv
    have hcos2 : Real.cos (2 * lam * v) = 1 - 2 * Real.sin (lam * v) ^ 2 := by
      have h1 := Real.cos_two_mul (lam * v)
      have h2 := Real.sin_sq_add_cos_sq (lam * v)
      have h3 : 2 * (lam * v) = 2 * lam * v := by ring
      rw [h3] at h1
      linarith
    dsimp [F]
    rw [hcos2, K, Real.sinc, if_neg hlv]
    simp only [zero_div, sub_zero, zero_mul, Real.sin_zero, Real.cos_zero, mul_zero]
    field_simp [hlam.ne', hv]
    ring

/-! ### Laplace transform of `S_ap - c` equals `H_ap` on `Re(s) > 0` -/

private lemma laplace_S_ap_sub_c (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ)))
      = H_ap q a s := by
  let z : ℂ := 1 + s
  have hz_re : 1 < z.re := by simp [z, hs]
  have hz_re_pos : 0 < z.re := by linarith
  have hz_ne : z ≠ 0 := by intro h; rw [h] at hz_re; simp at hz_re; linarith
  have hs_ne : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0 else
      Set.indicator (Set.Ici (Real.log n))
        (fun t => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ) *
          Complex.exp (-z * (t : ℂ))) t
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, hn, ↓reduceIte]
      have hneg_re : (-z).re < 0 := by simp [z]; linarith
      have hint_exp : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_complex_Ioi hneg_re 0
      exact (hint_exp.const_mul _).indicator measurableSet_Ici
  have hIoi_inter : ∀ n : ℕ, n ≠ 0 →
      (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) : Set ℝ) =ᵐ[volume] Set.Ioi (Real.log n) := by
    intro n hn
    have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    have hsub1 : Set.Ioi (Real.log n) ⊆ Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) := fun t ht =>
      ⟨lt_of_le_of_lt hlog_nonneg (Set.mem_Ioi.mp ht), Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp ht))⟩
    have hsub2 : Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) ⊆ Set.Ici (Real.log n) :=
      Set.inter_subset_right
    have hae : (Set.Ioi (Real.log n) : Set ℝ) =ᵐ[volume] Set.Ici (Real.log n) := Ioi_ae_eq_Ici
    filter_upwards [hae] with t ht
    exact propext ⟨fun h => ht.mpr (hsub2 h), fun h => hsub1 h⟩
  have hF_norm : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ =
        if n = 0 then 0 else
          (ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ z.re) / z.re := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, hn, ↓reduceIte]
      have hnorm_ind : (fun t : ℝ => ‖Set.indicator (Set.Ici (Real.log n))
          (fun t => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ) *
            Complex.exp (-z * (t : ℂ))) t‖) =
          Set.indicator (Set.Ici (Real.log n))
            (fun t => ArithmeticFunction.vonMangoldt.residueClass a n *
              Real.exp (-z.re * t)) := by
        ext t
        by_cases ht : t ∈ Set.Ici (Real.log n)
        · simp [ht, Complex.norm_exp,
            abs_of_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n)]
        · simp [ht]
      rw [hnorm_ind, setIntegral_indicator measurableSet_Ici,
        setIntegral_congr_set (hIoi_inter n hn), integral_const_mul,
        integral_exp_mul_Ioi (by linarith : -z.re < 0) (Real.log n)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hexp : Real.exp (-z.re * Real.log n) = ((n : ℝ) ^ z.re)⁻¹ := by
        rw [← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos]
        congr 1; ring
      rw [hexp]
      field_simp [hz_re_pos.ne']
  have hF_sum : Summable fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hF_norm]
    have hbase : Summable fun n : ℕ =>
        ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ z.re :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt <|
          by exact_mod_cast hz_re
    refine (hbase.div_const z.re).congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  have hF_int_val : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), F n t =
        LSeries.term (fun k : ℕ => (ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) z n / z := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, hn, ↓reduceIte]
      rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set (hIoi_inter n hn),
        integral_const_mul, integral_exp_mul_complex_Ioi (by simp [z]; linarith : (-z).re < 0)
          (Real.log n)]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hexp : Complex.exp (-z * (Real.log n : ℂ)) = ((n : ℂ) ^ z)⁻¹ := by
        rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hn_ne,
          Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
        congr 1; ring
      rw [LSeries.term_of_ne_zero hn, hexp]
      field_simp [hz_ne]
  have htsum_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∑' n : ℕ, F n t = (S_ap q a t : ℂ) * Complex.exp (-s * (t : ℂ)) := by
    intro t ht
    have hsupp : ∀ n ∉ Finset.Ioc 0 ⌊Real.exp t⌋₊, F n t = 0 := by
      intro n hn
      by_cases hn0 : n = 0
      · simp [F, hn0]
      · simp only [Finset.mem_Ioc, Nat.pos_of_ne_zero hn0, true_and, not_le] at hn
        have hlt : Real.exp t < (n : ℝ) := (Nat.floor_lt (Real.exp_nonneg t)).mp hn
        have hlog : t < Real.log n := by
          have := Real.log_lt_log (Real.exp_pos t) hlt
          rwa [Real.log_exp] at this
        have hnotmem : t ∉ Set.Ici (Real.log n) := not_le.mpr hlog
        simp [F, hn0, hnotmem]
    rw [tsum_eq_sum hsupp]
    have hterm : ∀ n ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊,
        F n t = (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ) *
          Complex.exp (-z * (t : ℂ)) := by
      intro n hn
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Ioc.mp hn).1
      have hle : (n : ℝ) ≤ Real.exp t :=
        (Nat.le_floor_iff (Real.exp_nonneg t)).mp (Finset.mem_Ioc.mp hn).2
      have hlog : Real.log n ≤ t := by
        have := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hle
        rwa [Real.log_exp] at this
      simp [F, hn0, Set.mem_Ici.mpr hlog]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    unfold S_ap psiAP
    push_cast
    calc
      (∑ i ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊, (ArithmeticFunction.vonMangoldt.residueClass a i : ℂ)) *
          Complex.exp (-z * (t : ℂ))
          = (∑ i ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊,
              (ArithmeticFunction.vonMangoldt.residueClass a i : ℂ)) *
            (Complex.exp (-(t : ℂ)) * Complex.exp (-s * (t : ℂ))) := by
            rw [← Complex.exp_add]
            congr 2
            simp only [z]
            ring
      _ = (Complex.exp (-(t : ℂ)) *
            ∑ i ∈ Finset.Ioc 0 ⌊Real.exp t⌋₊,
              (ArithmeticFunction.vonMangoldt.residueClass a i : ℂ)) *
            Complex.exp (-s * (t : ℂ)) := by ring
  have hS_laplace : ∫ t in Set.Ioi (0 : ℝ), (S_ap q a t : ℂ) * Complex.exp (-s * (t : ℂ)) =
      LSeries (fun k : ℕ => (ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) z / z := by
    have hhs := hasSum_integral_of_summable_integral_norm hF_int hF_sum
    have hts := hhs.tsum_eq.symm
    rw [← setIntegral_congr_fun measurableSet_Ioi htsum_eq, hts]
    simp_rw [hF_int_val]
    rw [tsum_div_const]
    rfl
  have hS_int : IntegrableOn (fun t : ℝ => (S_ap q a t : ℂ) * Complex.exp (-s * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -s.re < 0) 0).const_mul (Real.log 4 + 4)).mono'
      ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp (measurable_S_ap q a)).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    · filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (S_ap_nonneg q a t), Complex.norm_exp]
      have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (S_ap_le q a t) (Real.exp_nonneg _)
  have hc_int : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * Complex.exp (-s * (t : ℂ)))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_complex_Ioi (by simp; linarith : (-s).re < 0) 0).const_mul _
  have hc_laplace : ∫ t in Set.Ioi (0 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * Complex.exp (-s * (t : ℂ)) =
      (q.totient : ℂ)⁻¹ / s := by
    rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simp; linarith : (-s).re < 0) 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_neg, Complex.ofReal_natCast]
    ring
  have hsub_eq : (fun t : ℝ => (((S_ap q a t - (q.totient : ℝ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-s * (t : ℂ)))) =
      (fun t : ℝ => (S_ap q a t : ℂ) * Complex.exp (-s * (t : ℂ)) -
        ((q.totient : ℝ)⁻¹ : ℂ) * Complex.exp (-s * (t : ℂ))) := by
    ext t; push_cast; ring
  rw [hsub_eq, integral_sub hS_int hc_int, hS_laplace, hc_laplace]
  have heqOn := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha
    (Set.mem_ofPred.mpr hz_re)
  unfold H_ap
  change LSeries (fun k : ℕ => (ArithmeticFunction.vonMangoldt.residueClass a k : ℂ)) z / z -
      (q.totient : ℂ)⁻¹ / s =
    (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a z - (q.totient : ℂ)⁻¹) / z
  rw [heqOn]
  dsimp only
  have hz_sub : z - 1 = s := by simp [z]
  have hqt_ne : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [hz_sub]
  field_simp [hz_ne, hs_ne, hqt_ne]
  simp only [z]
  ring

/-! ### Fubini step, `ε → 0⁺`, and Riemann-Lebesgue (`u → ∞`) -/

private lemma wiener_ikehara_fubini (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {eps lam : ℝ} (heps : 0 < eps) (hlam : 0 < lam) (u : ℝ) :
    ∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a ((eps : ℂ) + Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))
      = ∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps * t) *
          (2 * lam * K (lam * (u - t))) : ℝ) : ℂ)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-2 * lam) (2 * lam))
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let G : ℝ → ℝ → ℂ := fun y t =>
    (((1 - |y| / (2 * lam) : ℝ) : ℂ) * (((S_ap q a t - (q.totient : ℝ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-((eps : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ))) *
      Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Real.volume_Ioc]
  have hG_int : Integrable (Function.uncurry G) (μ.prod ν) := by
    let C : ℝ := Real.log 4 + 4 + (q.totient : ℝ)⁻¹
    have hC : 0 ≤ C := by positivity
    have hbound_ν : Integrable (fun t : ℝ => C * Real.exp (-eps * t)) ν :=
      (integrableOn_exp_mul_Ioi (by linarith : -eps < 0) 0).const_mul C
    have hbound : Integrable (fun p : ℝ × ℝ => C * Real.exp (-eps * p.2)) (μ.prod ν) :=
      hbound_ν.comp_snd μ
    refine hbound.mono' ?_ ?_
    · have hm1 : Measurable (fun p : ℝ × ℝ => ((1 - |p.1| / (2 * lam) : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp
          (continuous_const.sub ((continuous_abs.comp continuous_fst).div_const _))).measurable
      have hm2 : Measurable (fun p : ℝ × ℝ => ((S_ap q a p.2 - (q.totient : ℝ)⁻¹ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (((measurable_S_ap q a).comp measurable_snd).sub measurable_const)
      have hm3 : Measurable (fun p : ℝ × ℝ =>
          Complex.exp (-((eps : ℂ) + Complex.I * (p.1 : ℂ)) * (p.2 : ℂ))) :=
        (Complex.continuous_exp.comp
          (((continuous_const.add (continuous_const.mul
            (Complex.continuous_ofReal.comp continuous_fst))).neg).mul
            (Complex.continuous_ofReal.comp continuous_snd))).measurable
      have hm4 : Measurable (fun p : ℝ × ℝ => Complex.exp (Complex.I * (p.1 : ℂ) * (u : ℂ))) :=
        (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
            continuous_const)).measurable
      exact ((hm1.mul (hm2.mul hm3)).mul hm4).aestronglyMeasurable
    · have hae1 : ∀ᵐ p ∂(μ.prod ν), p.1 ∈ Set.Ioc (-2 * lam) (2 * lam) := by
        have h1 : ∀ᵐ y ∂μ, y ∈ Set.Ioc (-2 * lam) (2 * lam) :=
          ae_restrict_mem measurableSet_Ioc
        exact Measure.quasiMeasurePreserving_fst.ae h1
      filter_upwards [hae1] with p hp
      change ‖G p.1 p.2‖ ≤ C * Real.exp (-eps * p.2)
      simp only [G, norm_mul, Complex.norm_real, Complex.norm_exp]
      have hw : ‖1 - |p.1| / (2 * lam)‖ ≤ 1 := by
        have habs : |p.1| ≤ 2 * lam := abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
        have h0 : 0 ≤ |p.1| / (2 * lam) := div_nonneg (abs_nonneg _) (by linarith)
        have h1 : |p.1| / (2 * lam) ≤ 1 := (div_le_one (by linarith)).mpr habs
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith
      have hS : ‖S_ap q a p.2 - (q.totient : ℝ)⁻¹‖ ≤ C := by
        rw [Real.norm_eq_abs]
        have hlo := S_ap_nonneg q a p.2
        have hhi := S_ap_le q a p.2
        have hc0 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hre1 : (-((eps : ℂ) + Complex.I * (p.1 : ℂ)) * (p.2 : ℂ)).re = -eps * p.2 := by
        simp
      have hre2 : (Complex.I * (p.1 : ℂ) * (u : ℂ)).re = 0 := by simp
      rw [hre1, hre2, Real.exp_zero, mul_one]
      have hprod : ‖1 - |p.1| / (2 * lam)‖ * (‖S_ap q a p.2 - (q.totient : ℝ)⁻¹‖ *
          Real.exp (-eps * p.2)) ≤ 1 * (C * Real.exp (-eps * p.2)) :=
        mul_le_mul hw (mul_le_mul_of_nonneg_right hS (Real.exp_nonneg _))
          (by positivity) (by positivity)
      simpa using hprod
  have hlhs : ∫ y, (∫ t, G y t ∂ν) ∂μ =
      ∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a ((eps : ℂ) + Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hre : ((eps : ℂ) + Complex.I * (y : ℂ)).re = eps := by simp
    have hlap := laplace_S_ap_sub_c q ha (s := (eps : ℂ) + Complex.I * (y : ℂ)) (by rwa [hre])
    have hrew : (fun t : ℝ => G y t) = (fun t : ℝ =>
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) *
          (((S_ap q a t - (q.totient : ℝ)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-((eps : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ)))) := by
      ext t; simp only [G]; ring
    rw [hrew, integral_const_mul, hlap]
    ring
  have hrhs : ∫ t, (∫ y, G y t ∂μ) ∂ν =
      ∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps * t) *
          (2 * lam * K (lam * (u - t))) : ℝ) : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    have hrew : (fun y : ℝ => G y t) = (fun y : ℝ =>
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps * t) : ℝ) : ℂ)) *
          (((1 - |y| / (2 * lam) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (y : ℂ) * ((u - t : ℝ) : ℂ)))) := by
      ext y
      simp only [G]
      have hexp : Complex.exp (-((eps : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)) =
          (Real.exp (-eps * t) : ℂ) * Complex.exp (Complex.I * (y : ℂ) * ((u - t : ℝ) : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        ((1 - |y| / (2 * lam) : ℝ) : ℂ) *
            (((S_ap q a t - (q.totient : ℝ)⁻¹ : ℝ) : ℂ) *
              Complex.exp (-((eps : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ))) *
            Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))
            = ((S_ap q a t - (q.totient : ℝ)⁻¹ : ℝ) : ℂ) * ((1 - |y| / (2 * lam) : ℝ) : ℂ) *
                (Complex.exp (-((eps : ℂ) + Complex.I * (y : ℂ)) * (t : ℂ)) *
                  Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) := by ring
        _ = ((S_ap q a t - (q.totient : ℝ)⁻¹ : ℝ) : ℂ) * ((1 - |y| / (2 * lam) : ℝ) : ℂ) *
              ((Real.exp (-eps * t) : ℂ) *
                Complex.exp (Complex.I * (y : ℂ) * ((u - t : ℝ) : ℂ))) := by rw [hexp]
        _ = (((S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps * t) : ℝ) : ℂ) *
              (((1 - |y| / (2 * lam) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (y : ℂ) * ((u - t : ℝ) : ℂ))) := by push_cast; ring
    rw [hrew, integral_const_mul, fejer_kernel_eq hlam (u - t)]
    push_cast
    ring
  rw [← hlhs, integral_integral_swap hG_int, hrhs]

private lemma integrable_K_affine {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    Integrable (fun t : ℝ => 2 * lam * K (lam * (u - t))) := by
  have h1 : Integrable (fun t : ℝ => K (lam * t)) :=
    integrable_K.comp_mul_left' hlam.ne'
  have h2 : Integrable (fun t : ℝ => K (lam * (t - u))) := by
    have := h1.comp_sub_right u
    simpa [sub_eq_add_neg] using this
  have h3 : Integrable (fun t : ℝ => K (lam * (u - t))) := by
    refine h2.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    have : lam * (u - t) = -(lam * (t - u)) := by ring
    rw [this, K_neg]
  exact h3.const_mul (2 * lam)

private lemma wiener_ikehara_eps_zero (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), (S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t))) =
      (∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a (Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))).re := by
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n => by dsimp [eps]; positivity
  have heps_le : ∀ n : ℕ, eps n ≤ 1 := fun n => by
    dsimp [eps]; rw [div_le_one (by positivity)]; linarith
  have heps_lim : Tendsto eps atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- Compact box bound for H_ap
  let B : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) ''
    (Set.Icc 0 1 ×ˢ Set.Icc (-2 * lam) (2 * lam))
  have hB_comp : IsCompact B :=
    (isCompact_Icc.prod isCompact_Icc).image
      ((Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have hB_sub : B ⊆ {s : ℂ | 0 ≤ s.re} := by
    rintro s ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩
    simp [hx.1]
  have hH_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ B, ‖H_ap q a s‖ ≤ M := by
    have hcont : ContinuousOn (fun s : ℂ => ‖H_ap q a s‖) B :=
      continuous_norm.comp_continuousOn ((continuousOn_H_ap q a).mono hB_sub)
    obtain ⟨M, hM⟩ := bddAbove_def.mp (hB_comp.bddAbove_image hcont)
    refine ⟨max M 0, le_max_right _ _, fun s hs => ?_⟩
    exact (hM _ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  obtain ⟨M, hM0, hM⟩ := hH_bdd
  -- Convergence of LHS (y-integral)
  have hlhs_tendsto : Tendsto (fun n : ℕ =>
      ∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a ((eps n : ℂ) + Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))))
      atTop
      (𝓝 (∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a (Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_
      (integrableOn_const (by simp)) ?_ ?_
    · intro n
      have hmaps : Set.MapsTo (fun y : ℝ => (eps n : ℂ) + Complex.I * (y : ℂ))
          (Set.Ioc (-2 * lam) (2 * lam)) {s : ℂ | 0 ≤ s.re} := by
        intro y _; simp [(heps_pos n).le]
      have hHcont : ContinuousOn (fun y : ℝ => H_ap q a ((eps n : ℂ) + Complex.I * (y : ℂ)))
          (Set.Ioc (-2 * lam) (2 * lam)) :=
        (continuousOn_H_ap q a).comp
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn hmaps
      have hcont : ContinuousOn (fun y : ℝ =>
          (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a ((eps n : ℂ) + Complex.I * (y : ℂ)) *
            Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))) (Set.Ioc (-2 * lam) (2 * lam)) :=
        (((Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_abs.div_const _))).continuousOn.mul hHcont).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).continuousOn)
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hsB : (eps n : ℂ) + Complex.I * (y : ℂ) ∈ B :=
        ⟨⟨eps n, y⟩, ⟨⟨(heps_pos n).le, heps_le n⟩, ⟨le_of_lt hy.1, hy.2⟩⟩, rfl⟩
      have hw : ‖(1 - |y| / (2 * lam) : ℝ)‖ ≤ 1 := by
        have habs : |y| ≤ 2 * lam := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
        have h0 : 0 ≤ |y| / (2 * lam) := div_nonneg (abs_nonneg _) (by linarith)
        have h1 : |y| / (2 * lam) ≤ 1 := (div_le_one (by linarith)).mpr habs
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith
      simp only [norm_mul, Complex.norm_real, Complex.norm_exp]
      have hre : (Complex.I * (y : ℂ) * (u : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
      calc
        ‖1 - |y| / (2 * lam)‖ * ‖H_ap q a ((eps n : ℂ) + Complex.I * (y : ℂ))‖
            ≤ 1 * M := mul_le_mul hw (hM _ hsB) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
      have hlim_s : Tendsto (fun n : ℕ => (eps n : ℂ) + Complex.I * (y : ℂ))
          atTop (𝓝 (Complex.I * (y : ℂ))) := by
        simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp heps_lim).add
          (tendsto_const_nhds (x := Complex.I * (y : ℂ)))
      have hlim_within : Tendsto (fun n : ℕ => (eps n : ℂ) + Complex.I * (y : ℂ))
          atTop (𝓝[{s : ℂ | 0 ≤ s.re}] (Complex.I * (y : ℂ))) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hlim_s, Eventually.of_forall fun n => by simp [(heps_pos n).le]⟩
      have hHlim : Tendsto (fun n : ℕ => H_ap q a ((eps n : ℂ) + Complex.I * (y : ℂ)))
          atTop (𝓝 (H_ap q a (Complex.I * (y : ℂ)))) :=
        ((continuousOn_H_ap q a) (Complex.I * (y : ℂ)) (by simp)).tendsto.comp hlim_within
      exact (tendsto_const_nhds.mul hHlim).mul tendsto_const_nhds
  -- Convergence of RHS (t-integral)
  let C : ℝ := Real.log 4 + 4 + (q.totient : ℝ)⁻¹
  have hC : 0 ≤ C := by positivity
  have hrhs_tendsto : Tendsto (fun n : ℕ =>
      ∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps n * t) *
          (2 * lam * K (lam * (u - t))) : ℝ) : ℂ)))
      atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t))) : ℝ) : ℂ)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t : ℝ => C * (2 * lam * K (lam * (u - t)))) ?_
      ((integrable_K_affine hlam u).const_mul C).integrableOn ?_ ?_
    · intro n
      refine (Complex.continuous_ofReal.measurable.comp ?_).aestronglyMeasurable
      exact (((measurable_S_ap q a).sub measurable_const).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
        (continuous_const.mul
          (continuous_K.comp (continuous_const.mul (continuous_const.sub continuous_id)))).measurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
      have hS : |S_ap q a t - (q.totient : ℝ)⁻¹| ≤ C := by
        have hlo := S_ap_nonneg q a t
        have hhi := S_ap_le q a t
        have hc0 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hexp : |Real.exp (-eps n * t)| ≤ 1 := by
        rw [abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [heps_pos n, Set.mem_Ioi.mp ht])
      have hK : |2 * lam * K (lam * (u - t))| = 2 * lam * K (lam * (u - t)) :=
        abs_of_nonneg (mul_nonneg (by linarith) (K_nonneg _))
      rw [hK]
      have h1 : |S_ap q a t - (q.totient : ℝ)⁻¹| * |Real.exp (-eps n * t)| ≤ C * 1 :=
        mul_le_mul hS hexp (abs_nonneg _) hC
      rw [mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (K_nonneg _))
    · filter_upwards with t
      have hlim_exp : Tendsto (fun n : ℕ => Real.exp (-eps n * t)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ => -eps n * t) atTop (𝓝 0) := by
          simpa using heps_lim.neg.mul_const t
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
      have hlim_real : Tendsto (fun n : ℕ =>
          (S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps n * t) *
            (2 * lam * K (lam * (u - t)))) atTop
          (𝓝 ((S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t))))) := by
        simpa using (tendsto_const_nhds.mul hlim_exp).mul tendsto_const_nhds
      exact (Complex.continuous_ofReal.tendsto _).comp hlim_real
  have heq_n : ∀ n : ℕ,
      (∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a ((eps n : ℂ) + Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))) =
      (∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * Real.exp (-eps n * t) *
          (2 * lam * K (lam * (u - t))) : ℝ) : ℂ))) :=
    fun n => wiener_ikehara_fubini q ha (heps_pos n) hlam u
  have hlim_eq : ∫ t in Set.Ioi (0 : ℝ),
        ((((S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t))) : ℝ) : ℂ)) =
      ∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a (Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) :=
    tendsto_nhds_unique hrhs_tendsto (hlhs_tendsto.congr heq_n)
  have hre_eq := congr_arg Complex.re hlim_eq
  rw [integral_complex_ofReal] at hre_eq
  simpa using hre_eq

private lemma wiener_ikehara_lim_u (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun u : ℝ =>
      ∫ t in Set.Ioi (0 : ℝ), S_ap q a t * (lam * K (lam * (t - u))))
      atTop (𝓝 ((q.totient : ℝ)⁻¹ * ∫ w : ℝ, K w)) := by
  -- Step 1: Riemann-Lebesgue gives RHS -> 0 as u -> +infinity
  let phi : ℝ → ℂ := Set.indicator (Set.Ioc (-2 * lam) (2 * lam))
    (fun y => ((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a (Complex.I * (y : ℂ)))
  have hrl : Tendsto (fun u : ℝ =>
      (∫ y in Set.Ioc (-2 * lam) (2 * lam),
        (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a (Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (y : ℂ) * (u : ℂ)))).re)
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_integral_exp_smul_cocompact phi
    have h2 : Tendsto (fun u : ℝ => -u / (2 * Real.pi)) atTop (cocompact ℝ) := by
      refine Tendsto.mono_right ?_ atBot_le_cocompact
      have hpi : 0 < 2 * Real.pi := by positivity
      exact (tendsto_neg_atTop_atBot).atBot_div_const hpi
    have h3 : Tendsto (fun u : ℝ =>
        ∫ y : ℝ, Real.fourierChar (-(y * (-u / (2 * Real.pi)))) • phi y) atTop (𝓝 0) :=
      h1.comp h2
    have h4 : ∀ u : ℝ,
        (∫ y : ℝ, Real.fourierChar (-(y * (-u / (2 * Real.pi)))) • phi y) =
        ∫ y in Set.Ioc (-2 * lam) (2 * lam),
          (((1 - |y| / (2 * lam) : ℝ) : ℂ) * H_ap q a (Complex.I * (y : ℂ)) *
            Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) := by
      intro u
      rw [← integral_indicator measurableSet_Ioc]
      congr 1; ext y
      by_cases hy : y ∈ Set.Ioc (-2 * lam) (2 * lam)
      · simp only [phi, Set.indicator_of_mem hy, Circle.smul_def, Real.fourierChar_apply]
        have hexp : (((2 * Real.pi * -(y * (-u / (2 * Real.pi))) : ℝ) : ℂ) * Complex.I) =
            Complex.I * (y : ℂ) * (u : ℂ) := by
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          have hreal : 2 * Real.pi * -(y * (-u / (2 * Real.pi))) = y * u := by
            field_simp [hpi]
          rw [hreal]; push_cast; ring
        rw [hexp]; ring
      · simp only [phi, Set.indicator_of_notMem hy, smul_zero]
    simp_rw [h4] at h3
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp h3
  -- Step 2: Connect to S_ap integral
  have hdiff_tendsto : Tendsto (fun u : ℝ =>
      ∫ t in Set.Ioi (0 : ℝ), (S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t))))
      atTop (𝓝 0) := by
    simpa [wiener_ikehara_eps_zero q ha hlam] using hrl
  -- Step 3: Change of variables for the constant term
  have hconst_eq : ∀ u : ℝ,
      ∫ t in Set.Ioi (0 : ℝ), (lam * K (lam * (t - u))) =
        ∫ w in Set.Ioi (-lam * u), K w := by
    intro u
    rw [integral_const_mul]
    have hsub : ∫ t in Set.Ioi (0 : ℝ), K (lam * (t - u)) =
        ∫ s in Set.Ioi (-u), K (lam * s) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have := integral_sub_right_eq_self (μ := volume)
        (fun s : ℝ => Set.indicator (Set.Ioi (-u)) (fun s => K (lam * s)) s) u
      rw [← this]
      congr 1; ext t
      by_cases ht : 0 < t
      · have ht' : -u < t - u := by linarith
        simp [Set.mem_Ioi, ht, ht']
      · have ht' : ¬ (-u < t - u) := by linarith
        simp [Set.mem_Ioi, ht, ht']
    rw [hsub]
    have hmul := integral_comp_mul_left_Ioi' K (-u) hlam
    rw [← smul_eq_mul, hmul, mul_neg, neg_mul]
  have hconst_tendsto : Tendsto (fun u : ℝ =>
      ∫ t in Set.Ioi (0 : ℝ), (q.totient : ℝ)⁻¹ * (lam * K (lam * (t - u))))
      atTop (𝓝 ((q.totient : ℝ)⁻¹ * ∫ w : ℝ, K w)) := by
    have hrew : ∀ u : ℝ,
        ∫ t in Set.Ioi (0 : ℝ), (q.totient : ℝ)⁻¹ * (lam * K (lam * (t - u))) =
          (q.totient : ℝ)⁻¹ * ∫ w in Set.Ioi (-lam * u), K w :=
      fun u => by rw [integral_const_mul, hconst_eq u]
    simp_rw [hrew]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_setIntegral_Ioi_K.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
  -- Step 4: Combine diff/2 + const
  have hcomb : ∀ u : ℝ,
      ∫ t in Set.Ioi (0 : ℝ), S_ap q a t * (lam * K (lam * (t - u))) =
        (∫ t in Set.Ioi (0 : ℝ),
          (S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t)))) / 2 +
        ∫ t in Set.Ioi (0 : ℝ), (q.totient : ℝ)⁻¹ * (lam * K (lam * (t - u))) := by
    intro u
    have hKsym : ∀ t : ℝ, K (lam * (u - t)) = K (lam * (t - u)) := fun t => by
      have : lam * (u - t) = -(lam * (t - u)) := by ring
      rw [this, K_neg]
    have hIntK : IntegrableOn (fun t : ℝ => lam * K (lam * (t - u))) (Set.Ioi (0 : ℝ)) := by
      have h1 := (integrable_K_affine hlam u).const_mul (2 : ℝ)⁻¹
      refine (h1.integrableOn).congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      rw [hKsym t]; ring
    have hIntS : IntegrableOn (fun t : ℝ => S_ap q a t * (lam * K (lam * (t - u))))
        (Set.Ioi (0 : ℝ)) := by
      refine (hIntK.const_mul (Real.log 4 + 4)).mono' ?_ ?_
      · exact ((measurable_S_ap q a).mul (continuous_const.mul
          (continuous_K.comp (continuous_const.mul (continuous_id.sub continuous_const)))).measurable).aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_of_nonneg (mul_nonneg (S_ap_nonneg q a t)
          (mul_nonneg hlam.le (K_nonneg _)))]
        exact mul_le_mul_of_nonneg_right (S_ap_le q a t) (mul_nonneg hlam.le (K_nonneg _))
    have hIntC : IntegrableOn (fun t : ℝ => (q.totient : ℝ)⁻¹ * (lam * K (lam * (t - u))))
        (Set.Ioi (0 : ℝ)) := hIntK.const_mul _
    have hhalf : (∫ t in Set.Ioi (0 : ℝ),
          (S_ap q a t - (q.totient : ℝ)⁻¹) * (2 * lam * K (lam * (u - t)))) / 2 =
        ∫ t in Set.Ioi (0 : ℝ),
          (S_ap q a t * (lam * K (lam * (t - u))) -
            (q.totient : ℝ)⁻¹ * (lam * K (lam * (t - u)))) := by
      rw [← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [hKsym t]; ring
    rw [hhalf, integral_sub hIntS hIntC]
    ring
  simp_rw [hcomb]
  simpa using (hdiff_tendsto.div_const 2).add hconst_tendsto

/-! ### Tauberian deduction: `S_ap q a u → (q.totient)⁻¹` as `u → ∞` -/

private lemma integral_K_Icc_shift {lam : ℝ} (hlam : 0 < lam) (v δ : ℝ) :
    ∫ t in Set.Icc (v - δ) (v + δ), lam * K (lam * (t - v)) =
      ∫ w in Set.Icc (-lam * δ) (lam * δ), K w := by
  rw [integral_const_mul, ← integral_indicator measurableSet_Icc,
    ← integral_indicator measurableSet_Icc]
  have hsub : ∫ t : ℝ, Set.indicator (Set.Icc (v - δ) (v + δ)) (fun t => K (lam * (t - v))) t =
      ∫ s : ℝ, Set.indicator (Set.Icc (-δ) δ) (fun s => K (lam * s)) s := by
    have := integral_sub_right_eq_self (μ := volume)
      (fun s : ℝ => Set.indicator (Set.Icc (-δ) δ) (fun s => K (lam * s)) s) v
    rw [← this]
    congr 1; ext t
    by_cases ht : t ∈ Set.Icc (v - δ) (v + δ)
    · have ht' : t - v ∈ Set.Icc (-δ) δ := by
        simp only [Set.mem_Icc] at ht ⊢; constructor <;> linarith
      simp [ht, ht']
    · have ht' : t - v ∉ Set.Icc (-δ) δ := by
        simp only [Set.mem_Icc] at ht ⊢; intro h; exact ht ⟨by linarith, by linarith⟩
      simp [ht, ht']
  rw [hsub]
  have hmul : lam * ∫ s : ℝ, Set.indicator (Set.Icc (-δ) δ) (fun s => K (lam * s)) s =
      ∫ w : ℝ, Set.indicator (Set.Icc (-lam * δ) (lam * δ)) K w := by
    have hcomp := Measure.integral_comp_mul_left
      (fun w : ℝ => Set.indicator (Set.Icc (-lam * δ) (lam * δ)) K w) lam
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hlam)] at hcomp
    have hind : (fun s : ℝ => Set.indicator (Set.Icc (-δ) δ) (fun s => K (lam * s)) s) =
        (fun s : ℝ => Set.indicator (Set.Icc (-lam * δ) (lam * δ)) K (lam * s)) := by
      ext s
      by_cases hs : s ∈ Set.Icc (-δ) δ
      · have hs' : lam * s ∈ Set.Icc (-lam * δ) (lam * δ) := by
          simp only [Set.mem_Icc] at hs ⊢
          constructor <;> nlinarith
        simp only [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
      · have hs' : lam * s ∉ Set.Icc (-lam * δ) (lam * δ) := by
          simp only [Set.mem_Icc] at hs ⊢
          intro h; exact hs ⟨by nlinarith, by nlinarith⟩
        simp only [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']
    rw [hind, hcomp]
    field_simp [hlam.ne']
  exact hmul

private lemma tendsto_S_ap (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (S_ap q a) atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  set c : ℝ := (q.totient : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  set M : ℝ := ∫ w : ℝ, K w
  have hM : 0 < M := integral_K_pos
  set C₀ : ℝ := Real.log 4 + 4
  have hC₀ : 0 < C₀ := by positivity
  rw [Metric.tendsto_atTop]
  intro eps0 heps0
  let eps : ℝ := min eps0 (c / 2)
  have heps : 0 < eps := lt_min heps0 (by linarith)
  have heps_le : eps ≤ eps0 := min_le_left _ _
  have hce : 0 < c - eps := by
    have : eps ≤ c / 2 := min_le_right _ _
    linarith
  -- Upper bound: eventually S_ap q a u < c + eps
  have hupper : ∀ᶠ u : ℝ in atTop, S_ap q a u < c + eps := by
    have hratio : c / (c + eps) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let r : ℝ := (1 + c / (c + eps)) / 2
    have hr_gt : c / (c + eps) < r := by dsimp [r]; linarith
    have hr_lt : r < 1 := by dsimp [r]; linarith
    have hδ_lim : Tendsto (fun δ : ℝ => (c / (c + eps)) * Real.exp (2 * δ)) (𝓝 0)
        (𝓝 (c / (c + eps))) := by
      have hc1 : Continuous (fun δ : ℝ => (c / (c + eps)) * Real.exp (2 * δ)) := by fun_prop
      simpa using hc1.tendsto 0
    obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (c / (c + eps)) * Real.exp (2 * δ) < r := by
      have hev := hδ_lim.eventually (Iio_mem_nhds hr_gt)
      obtain ⟨ρ, hρpos, hρ⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨ρ / 2, by linarith, hρ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    obtain ⟨A, hA⟩ : ∃ A : ℝ, 0 < A ∧ r * M < ∫ w in Set.Icc (-A) A, K w := by
      have hev := tendsto_setIntegral_Icc_K.eventually (Ioi_mem_nhds (by nlinarith : r * M < M))
      obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp hev
      exact ⟨max A₀ 1, by positivity, hA₀ (max A₀ 1) (le_max_left _ _)⟩
    let lam : ℝ := A / δ
    have hlam : 0 < lam := div_pos hA.1 hδpos
    have hlamδ : lam * δ = A := div_mul_cancel₀ A hδpos.ne'
    let I_A : ℝ := ∫ w in Set.Icc (-A) A, K w
    have hIA_pos : 0 < I_A := lt_trans (by positivity : 0 < r * M) hA.2
    have hthresh : c * M < Real.exp (-2 * δ) * (c + eps) * I_A := by
      have h1 : c * Real.exp (2 * δ) < r * (c + eps) := by
        have := (mul_lt_mul_of_pos_right hδ (by linarith : 0 < c + eps))
        rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ (by linarith : c + eps ≠ 0)] at this
      have h2 : c * M * Real.exp (2 * δ) < (c + eps) * I_A := by
        calc
          c * M * Real.exp (2 * δ) = (c * Real.exp (2 * δ)) * M := by ring
          _ < (r * (c + eps)) * M := mul_lt_mul_of_pos_right h1 hM
          _ = (c + eps) * (r * M) := by ring
          _ < (c + eps) * I_A := mul_lt_mul_of_pos_left hA.2 (by linarith)
      have h3 := mul_lt_mul_of_pos_left h2 (Real.exp_pos (-2 * δ))
      calc
        c * M = Real.exp (-2 * δ) * (c * M * Real.exp (2 * δ)) := by
          rw [← mul_assoc, mul_comm (Real.exp (-2 * δ)), mul_assoc, ← Real.exp_add]
          simp
        _ < Real.exp (-2 * δ) * ((c + eps) * I_A) := h3
        _ = Real.exp (-2 * δ) * (c + eps) * I_A := by ring
    have hlim := (wiener_ikehara_lim_u q ha hlam).comp
      (tendsto_atTop_add_const_right atTop δ tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (Iio_mem_nhds hthresh)] with u hu hlt
    have hIntK : IntegrableOn (fun t : ℝ => lam * K (lam * (t - (u + δ)))) (Set.Ioi (0 : ℝ)) := by
      have h1 := (integrable_K_affine hlam (u + δ)).const_mul (2 : ℝ)⁻¹
      refine h1.integrableOn.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      have hsym : K (lam * (u + δ - t)) = K (lam * (t - (u + δ))) := by
        have : lam * (u + δ - t) = -(lam * (t - (u + δ))) := by ring
        rw [this, K_neg]
      rw [hsym]; ring
    have hIntS : IntegrableOn (fun t : ℝ => S_ap q a t * (lam * K (lam * (t - (u + δ)))))
        (Set.Ioi (0 : ℝ)) := by
      refine (hIntK.const_mul C₀).mono' ?_ ?_
      · exact ((measurable_S_ap q a).mul (continuous_const.mul
          (continuous_K.comp (continuous_const.mul (continuous_id.sub continuous_const)))).measurable).aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_of_nonneg (mul_nonneg (S_ap_nonneg q a t)
          (mul_nonneg hlam.le (K_nonneg _)))]
        exact mul_le_mul_of_nonneg_right (S_ap_le q a t) (mul_nonneg hlam.le (K_nonneg _))
    have hsub : Set.Icc u (u + 2 * δ) ⊆ Set.Ioi (0 : ℝ) := fun t ht =>
      lt_of_lt_of_le hu ht.1
    have hmono_int : ∫ t in Set.Icc u (u + 2 * δ),
          Real.exp (-2 * δ) * S_ap q a u * (lam * K (lam * (t - (u + δ)))) ≤
        ∫ t in Set.Ioi (0 : ℝ), S_ap q a t * (lam * K (lam * (t - (u + δ)))) := by
      calc
        ∫ t in Set.Icc u (u + 2 * δ),
            Real.exp (-2 * δ) * S_ap q a u * (lam * K (lam * (t - (u + δ))))
            ≤ ∫ t in Set.Icc u (u + 2 * δ),
                S_ap q a t * (lam * K (lam * (t - (u + δ)))) := by
              refine setIntegral_mono_on ((hIntK.mono_set hsub).const_mul _)
                (hIntS.mono_set hsub) measurableSet_Icc fun t ht => ?_
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hlam.le (K_nonneg _))
              have hpsi : psiAP q a (Real.exp u) ≤ psiAP q a (Real.exp t) :=
                psiAP_mono q a (Real.exp_le_exp.mpr ht.1)
              have hexp_le : Real.exp (-2 * δ) * Real.exp (-u) ≤ Real.exp (-t) := by
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by linarith [ht.2])
              unfold S_ap
              calc
                Real.exp (-2 * δ) * (Real.exp (-u) * psiAP q a (Real.exp u))
                    = (Real.exp (-2 * δ) * Real.exp (-u)) * psiAP q a (Real.exp u) := by ring
                _ ≤ Real.exp (-t) * psiAP q a (Real.exp u) :=
                      mul_le_mul_of_nonneg_right hexp_le (psiAP_nonneg q a _)
                _ ≤ Real.exp (-t) * psiAP q a (Real.exp t) :=
                      mul_le_mul_of_nonneg_left hpsi (Real.exp_nonneg _)
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), S_ap q a t * (lam * K (lam * (t - (u + δ)))) := by
              refine setIntegral_mono_set hIntS
                (Eventually.of_forall fun t => mul_nonneg (S_ap_nonneg q a t)
                  (mul_nonneg hlam.le (K_nonneg _)))
                (LE.le.eventuallyLE hsub)
    have hlhs_eval : ∫ t in Set.Icc u (u + 2 * δ),
          Real.exp (-2 * δ) * S_ap q a u * (lam * K (lam * (t - (u + δ)))) =
        Real.exp (-2 * δ) * S_ap q a u * I_A := by
      rw [integral_const_mul]
      congr 1
      have h1 : Set.Icc u (u + 2 * δ) = Set.Icc ((u + δ) - δ) ((u + δ) + δ) := by
        congr 1 <;> ring
      rw [h1, integral_K_Icc_shift hlam (u + δ) δ, show -lam * δ = -(lam * δ) by ring, hlamδ]
    rw [hlhs_eval] at hmono_int
    have hstrict : Real.exp (-2 * δ) * S_ap q a u * I_A <
        Real.exp (-2 * δ) * (c + eps) * I_A := lt_of_le_of_lt hmono_int hlt
    have hpos_fac : 0 < Real.exp (-2 * δ) * I_A := mul_pos (Real.exp_pos _) hIA_pos
    have hstrict' : S_ap q a u * (Real.exp (-2 * δ) * I_A) <
        (c + eps) * (Real.exp (-2 * δ) * I_A) := by linarith
    exact lt_of_mul_lt_mul_right hstrict' hpos_fac.le
  -- Lower bound: eventually c - eps < S_ap q a u
  have hlower : ∀ᶠ u : ℝ in atTop, c - eps < S_ap q a u := by
    have hδ_lim : Tendsto (fun δ : ℝ => Real.exp (2 * δ) * (c - eps)) (𝓝 0) (𝓝 (c - eps)) := by
      have hc1 : Continuous (fun δ : ℝ => Real.exp (2 * δ) * (c - eps)) := by fun_prop
      simpa using hc1.tendsto 0
    obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ Real.exp (2 * δ) * (c - eps) < c - eps / 2 := by
      have hev := hδ_lim.eventually (Iio_mem_nhds (by linarith : c - eps < c - eps / 2))
      obtain ⟨ρ, hρpos, hρ⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨ρ / 2, by linarith, hρ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    obtain ⟨A, hApos, hA⟩ : ∃ A : ℝ, 0 < A ∧
        C₀ * (M - ∫ w in Set.Icc (-A) A, K w) < (eps / 4) * M := by
      have hlim_diff : Tendsto (fun A : ℝ => C₀ * (M - ∫ w in Set.Icc (-A) A, K w))
          atTop (𝓝 0) := by
        simpa [M] using (tendsto_const_nhds (x := C₀)).mul
          ((tendsto_const_nhds (x := M)).sub tendsto_setIntegral_Icc_K)
      have hev := hlim_diff.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (eps / 4) * M))
      obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp hev
      exact ⟨max A₀ 1, by positivity, hA₀ (max A₀ 1) (le_max_left _ _)⟩
    let lam : ℝ := A / δ
    have hlam : 0 < lam := div_pos hApos hδpos
    have hlamδ : lam * δ = A := div_mul_cancel₀ A hδpos.ne'
    have hlim := (wiener_ikehara_lim_u q ha hlam).comp
      (tendsto_atTop_add_const_right atTop (-δ) tendsto_id)
    have hthresh : (c - eps / 4) * M < c * M := by nlinarith
    filter_upwards [eventually_gt_atTop (2 * δ), hlim.eventually (Ioi_mem_nhds hthresh)]
      with u hu hgt
    let v : ℝ := u - δ
    have hIntK_full : Integrable (fun t : ℝ => lam * K (lam * (t - v))) := by
      have h1 := (integrable_K_affine hlam v).const_mul (2 : ℝ)⁻¹
      refine h1.congr (Eventually.of_forall fun t => ?_)
      dsimp only
      have hsym : K (lam * (v - t)) = K (lam * (t - v)) := by
        have : lam * (v - t) = -(lam * (t - v)) := by ring
        rw [this, K_neg]
      rw [hsym]; ring
    have hIntK_tot : ∫ t : ℝ, lam * K (lam * (t - v)) = M := by
      rw [integral_const_mul, integral_sub_right_eq_self (μ := volume) (fun s => K (lam * s)) v,
        Measure.integral_comp_mul_left K lam, smul_eq_mul, abs_of_pos (inv_pos.mpr hlam)]
      field_simp [hlam.ne']
      rfl
    have hIntS_Ioi : IntegrableOn (fun t : ℝ => S_ap q a t * (lam * K (lam * (t - v))))
        (Set.Ioi (0 : ℝ)) := by
      refine (hIntK_full.integrableOn.const_mul C₀).mono' ?_ ?_
      · exact ((measurable_S_ap q a).mul (continuous_const.mul
          (continuous_K.comp (continuous_const.mul (continuous_id.sub continuous_const)))).measurable).aestronglyMeasurable
      · filter_upwards with t
        rw [Real.norm_of_nonneg (mul_nonneg (S_ap_nonneg q a t)
          (mul_nonneg hlam.le (K_nonneg _)))]
        exact mul_le_mul_of_nonneg_right (S_ap_le q a t) (mul_nonneg hlam.le (K_nonneg _))
    let sA : Set ℝ := Set.Icc (u - 2 * δ) u
    have hsA_sub : sA ⊆ Set.Ioi (0 : ℝ) := fun t ht => by
      simp only [sA, Set.mem_Icc] at ht
      simp only [Set.mem_Ioi]; linarith
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), S_ap q a t * (lam * K (lam * (t - v))) =
        (∫ t in sA, S_ap q a t * (lam * K (lam * (t - v)))) +
        (∫ t in Set.Ioi (0 : ℝ) \ sA, S_ap q a t * (lam * K (lam * (t - v)))) := by
      rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioi.diff measurableSet_Icc)
        (hIntS_Ioi.mono_set hsA_sub) (hIntS_Ioi.mono_set Set.sdiff_subset),
        Set.union_sdiff_cancel hsA_sub]
    -- Bound part 1 (on sA)
    have hpart1 : ∫ t in sA, S_ap q a t * (lam * K (lam * (t - v))) ≤
        Real.exp (2 * δ) * S_ap q a u * M := by
      calc
        ∫ t in sA, S_ap q a t * (lam * K (lam * (t - v)))
            ≤ ∫ t in sA, Real.exp (2 * δ) * S_ap q a u * (lam * K (lam * (t - v))) := by
              refine setIntegral_mono_on (hIntS_Ioi.mono_set hsA_sub)
                (hIntK_full.integrableOn.const_mul _) measurableSet_Icc fun t ht => ?_
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hlam.le (K_nonneg _))
              have hpsi : psiAP q a (Real.exp t) ≤ psiAP q a (Real.exp u) :=
                psiAP_mono q a (Real.exp_le_exp.mpr ht.2)
              have hexp_le : Real.exp (-t) ≤ Real.exp (2 * δ) * Real.exp (-u) := by
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by linarith [ht.1])
              unfold S_ap
              calc
                Real.exp (-t) * psiAP q a (Real.exp t)
                    ≤ Real.exp (-t) * psiAP q a (Real.exp u) :=
                      mul_le_mul_of_nonneg_left hpsi (Real.exp_nonneg _)
                _ ≤ (Real.exp (2 * δ) * Real.exp (-u)) * psiAP q a (Real.exp u) :=
                      mul_le_mul_of_nonneg_right hexp_le (psiAP_nonneg q a _)
                _ = Real.exp (2 * δ) * (Real.exp (-u) * psiAP q a (Real.exp u)) := by ring
        _ = Real.exp (2 * δ) * S_ap q a u * ∫ t in sA, lam * K (lam * (t - v)) :=
              integral_const_mul _ _
        _ ≤ Real.exp (2 * δ) * S_ap q a u * M := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_nonneg _) (S_ap_nonneg q a u))
              rw [← hIntK_tot]
              exact setIntegral_le_integral hIntK_full
                (Eventually.of_forall fun t => mul_nonneg hlam.le (K_nonneg _))
    -- Bound part 2 (on Ioi 0 \ sA)
    have hpart2 : ∫ t in Set.Ioi (0 : ℝ) \ sA, S_ap q a t * (lam * K (lam * (t - v))) ≤
        C₀ * (M - ∫ w in Set.Icc (-A) A, K w) := by
      have hcomp_sA : ∫ t in sAᶜ, lam * K (lam * (t - v)) =
          M - ∫ w in Set.Icc (-A) A, K w := by
        have hunion := setIntegral_union (disjoint_compl_right : Disjoint sA sAᶜ)
          measurableSet_Icc.compl hIntK_full.integrableOn hIntK_full.integrableOn
        rw [Set.union_compl_self, setIntegral_univ, hIntK_tot] at hunion
        have hsA_eval : ∫ t in sA, lam * K (lam * (t - v)) = ∫ w in Set.Icc (-A) A, K w := by
          have h1 : sA = Set.Icc (v - δ) (v + δ) := by dsimp [sA, v]; congr 1 <;> ring
          rw [h1, integral_K_Icc_shift hlam v δ, show -lam * δ = -(lam * δ) by ring, hlamδ]
        linarith
      calc
        ∫ t in Set.Ioi (0 : ℝ) \ sA, S_ap q a t * (lam * K (lam * (t - v)))
            ≤ ∫ t in Set.Ioi (0 : ℝ) \ sA, C₀ * (lam * K (lam * (t - v))) := by
              refine setIntegral_mono_on (hIntS_Ioi.mono_set Set.sdiff_subset)
                (hIntK_full.integrableOn.const_mul C₀) (measurableSet_Ioi.diff measurableSet_Icc)
                fun t _ => mul_le_mul_of_nonneg_right (S_ap_le q a t)
                  (mul_nonneg hlam.le (K_nonneg _))
        _ = C₀ * ∫ t in Set.Ioi (0 : ℝ) \ sA, lam * K (lam * (t - v)) :=
              integral_const_mul _ _
        _ ≤ C₀ * ∫ t in sAᶜ, lam * K (lam * (t - v)) := by
              refine mul_le_mul_of_nonneg_left ?_ hC₀.le
              refine setIntegral_mono_set hIntK_full.integrableOn
                (Eventually.of_forall fun t => mul_nonneg hlam.le (K_nonneg _))
                (LE.le.eventuallyLE fun t ht => ht.2)
        _ = C₀ * (M - ∫ w in Set.Icc (-A) A, K w) := by rw [hcomp_sA]
    have hgt' : (c - eps / 4) * M <
        ∫ t in Set.Ioi (0 : ℝ), S_ap q a t * (lam * K (lam * (t - v))) := by
      simpa [v, sub_eq_add_neg] using hgt
    have hcomb : (c - eps / 2) * M < Real.exp (2 * δ) * S_ap q a u * M := by
      linarith [hsplit, hpart1, hpart2, hA]
    have hstep : Real.exp (2 * δ) * (c - eps) * M < Real.exp (2 * δ) * S_ap q a u * M :=
      lt_trans (mul_lt_mul_of_pos_right hδ hM) hcomb
    have hpos_fac : 0 < Real.exp (2 * δ) * M := mul_pos (Real.exp_pos _) hM
    have hstep' : (c - eps) * (Real.exp (2 * δ) * M) < S_ap q a u * (Real.exp (2 * δ) * M) := by
      linarith
    exact lt_of_mul_lt_mul_right hstep' hpos_fac.le
  -- Combine upper and lower bounds
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp hupper
  obtain ⟨U₂, hU₂⟩ := eventually_atTop.mp hlower
  refine ⟨max U₁ U₂, fun u hu => ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [hU₂ u (le_trans (le_max_right _ _) hu)]
  · linarith [hU₁ u (le_trans (le_max_left _ _) hu)]

private lemma tendsto_psiAP_div (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ => psiAP q a x / x) atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  have h1 := (tendsto_S_ap q ha).comp Real.tendsto_log_atTop
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  unfold S_ap
  simp only [Function.comp_apply, Real.exp_neg, Real.exp_log hx, inv_mul_eq_div]

/-! ### Existence of two primes `k₁ < k₂` in `((4/9) p, (1/2) p)` with `kᵢ % 840 = 751` -/

private lemma exists_two_primes_751_mod_840 :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → p ≠ 2 →
      ∃ k₁ k₂ : ℕ,
        k₁.Prime ∧ k₁ % 840 = 751 ∧ 4 * p < 9 * k₁ ∧ 2 * k₁ < p ∧
        k₂.Prime ∧ k₂ % 840 = 751 ∧ 4 * p < 9 * k₂ ∧ 2 * k₂ < p ∧
        k₁ < k₂ := by
  have : NeZero (840 : ℕ) := ⟨by decide⟩
  let a : ZMod 840 := (751 : ZMod 840)
  have ha : IsUnit a := by
    rw [show a = ((751 : ℕ) : ZMod 840) from rfl, ZMod.isUnit_iff_coprime]
    decide
  set c : ℝ := ((840 : ℕ).totient : ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (by decide : 0 < 840))
  have hpsi := tendsto_psiAP_div 840 ha
  have hpsi_half : ∀ᶠ x : ℝ in atTop, (c - c / 72) * (x / 2) ≤ psiAP 840 a (x / 2) := by
    have hcomp := hpsi.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hcomp.eventually (Ioi_mem_nhds (by linarith : c - c / 72 < c))] with x hx hgt
    have h1 := (le_div_iff₀ (by linarith : (0 : ℝ) < x / 2)).mp (le_of_lt hgt)
    exact h1
  have hpsi_four_ninths : ∀ᶠ x : ℝ in atTop,
      psiAP 840 a (4 * x / 9) ≤ (c + c / 72) * (4 * x / 9) := by
    have hcomp := hpsi.comp
      ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_div_const
        (by norm_num : (0 : ℝ) < 9))
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hcomp.eventually (Iio_mem_nhds (by linarith : c < c + c / 72))] with x hx hlt
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * x / 9)).mp (le_of_lt hlt)
  have hsmall_err : ∀ᶠ x : ℝ in atTop,
      2 * Real.sqrt (x / 2) * Real.log (x / 2) + Real.log x < (c / 24) * x := by
    have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (1 / 4 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have hbd := hlo.bound (show (0 : ℝ) < c / 192 by positivity)
    filter_upwards [hbd, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hxpos : 0 < x := by linarith
    have hxlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hxr_nonneg : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hxpos.le _
    rw [Real.norm_of_nonneg hxlog_nonneg, Real.norm_of_nonneg hxr_nonneg] at hx
    have hlog_half : Real.log (x / 2) ≤ Real.log x :=
      Real.log_le_log (by linarith) (by linarith)
    have hsqrt_half : Real.sqrt (x / 2) ≤ Real.sqrt x :=
      Real.sqrt_le_sqrt (by linarith)
    have hsqrt_rpow : Real.sqrt x * x ^ (1 / 4 : ℝ) ≤ x := by
      have h1 : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
      rw [h1, ← Real.rpow_add hxpos]
      have h34 : (1 / 2 : ℝ) + 1 / 4 = 3 / 4 := by norm_num
      rw [h34]
      calc
        x ^ (3 / 4 : ℝ) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = x := Real.rpow_one x
    have hx_rpow_le : x ^ (1 / 4 : ℝ) ≤ x := by
      calc
        x ^ (1 / 4 : ℝ) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = x := Real.rpow_one x
    have hterm1 : 2 * Real.sqrt (x / 2) * Real.log (x / 2) ≤ (c / 96) * x := by
      calc
        2 * Real.sqrt (x / 2) * Real.log (x / 2)
            ≤ 2 * Real.sqrt x * Real.log x := by
              nlinarith [Real.sqrt_nonneg (x / 2), Real.log_nonneg (by linarith : (1 : ℝ) ≤ x / 2)]
        _ ≤ 2 * Real.sqrt x * (c / 192 * x ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hx (by positivity)
        _ = (c / 96) * (Real.sqrt x * x ^ (1 / 4 : ℝ)) := by ring
        _ ≤ (c / 96) * x := mul_le_mul_of_nonneg_left hsqrt_rpow (by positivity)
    have hterm2 : Real.log x ≤ (c / 192) * x :=
      hx.trans (mul_le_mul_of_nonneg_left hx_rpow_le (by positivity))
    have hcx : 0 < c * x := mul_pos hc hxpos
    nlinarith
  have hall := (hpsi_half.and hpsi_four_ninths).and
    (hsmall_err.and (eventually_ge_atTop (16 : ℝ)))
  obtain ⟨X, hX⟩ := eventually_atTop.mp hall
  refine ⟨⌈max X 16⌉₊ + 1, fun p hpP hp hp2 => ?_⟩
  have hpX : X ≤ (p : ℝ) := by
    have h1 : max X 16 ≤ (⌈max X 16⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈max X 16⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : ⌈max X 16⌉₊ ≤ p)
    linarith [le_max_left X 16]
  obtain ⟨⟨h1, h2⟩, ⟨herr, hp16⟩⟩ := hX (p : ℝ) hpX
  have hdiff_psi : (c / 24) * (p : ℝ) ≤ psiAP 840 a ((p : ℝ) / 2) - psiAP 840 a (4 * (p : ℝ) / 9) := by
    have hcp : 0 < c * (p : ℝ) := mul_pos hc (by linarith)
    nlinarith
  have herr_psi : psiAP 840 a ((p : ℝ) / 2) - thetaAP 840 a ((p : ℝ) / 2) ≤
      2 * Real.sqrt ((p : ℝ) / 2) * Real.log ((p : ℝ) / 2) :=
    psiAP_sub_thetaAP_le 840 a (by linarith)
  have htheta_le : thetaAP 840 a (4 * (p : ℝ) / 9) ≤ psiAP 840 a (4 * (p : ℝ) / 9) :=
    thetaAP_le_psiAP 840 a _
  have htheta_gt : Real.log (p : ℝ) <
      thetaAP 840 a ((p : ℝ) / 2) - thetaAP 840 a (4 * (p : ℝ) / 9) := by
    linarith
  let S_p : Finset ℕ := (Finset.Ioc ⌊4 * (p : ℝ) / 9⌋₊ ⌊(p : ℝ) / 2⌋₊).filter
    (fun k : ℕ => k.Prime ∧ (k : ZMod 840) = a)
  have htheta_diff : thetaAP 840 a ((p : ℝ) / 2) - thetaAP 840 a (4 * (p : ℝ) / 9) =
      ∑ k ∈ S_p, Real.log (k : ℝ) := by
    unfold thetaAP
    have hfle : ⌊4 * (p : ℝ) / 9⌋₊ ≤ ⌊(p : ℝ) / 2⌋₊ :=
      Nat.floor_mono (by linarith)
    have hdisj : Disjoint
        ((Finset.Ioc 0 ⌊4 * (p : ℝ) / 9⌋₊).filter (fun n : ℕ => n.Prime ∧ (n : ZMod 840) = a))
        S_p := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk1).1).2
      have h2' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk2).1).1
      omega
    have hunion :
        ((Finset.Ioc 0 ⌊4 * (p : ℝ) / 9⌋₊).filter (fun n : ℕ => n.Prime ∧ (n : ZMod 840) = a)) ∪ S_p =
        (Finset.Ioc 0 ⌊(p : ℝ) / 2⌋₊).filter (fun n : ℕ => n.Prime ∧ (n : ZMod 840) = a) := by
      ext k
      simp only [S_p, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro (⟨⟨h0, hle⟩, hp'⟩ | ⟨⟨hlt, hle⟩, hp'⟩)
        · exact ⟨⟨h0, le_trans hle hfle⟩, hp'⟩
        · exact ⟨⟨by omega, hle⟩, hp'⟩
      · rintro ⟨⟨h0, hle⟩, hp'⟩
        by_cases hle' : k ≤ ⌊4 * (p : ℝ) / 9⌋₊
        · exact Or.inl ⟨⟨h0, hle'⟩, hp'⟩
        · exact Or.inr ⟨⟨by omega, hle⟩, hp'⟩
    have hsum := Finset.sum_union hdisj (f := fun n : ℕ => Real.log (n : ℝ))
    rw [hunion] at hsum
    linarith
  have hsum_le : ∑ k ∈ S_p, Real.log (k : ℝ) ≤ (S_p.card : ℝ) * Real.log (p : ℝ) := by
    calc
      ∑ k ∈ S_p, Real.log (k : ℝ) ≤ ∑ _k ∈ S_p, Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hmem := Finset.mem_filter.mp hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hmem.2.1.pos
        have hkle : (k : ℝ) ≤ (p : ℝ) / 2 :=
          (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hmem.1).2
        exact Real.log_le_log hkpos (by linarith)
      _ = (S_p.card : ℝ) * Real.log (p : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hcard_gt1 : 1 < S_p.card := by
    have h1 : (1 : ℝ) * Real.log (p : ℝ) < (S_p.card : ℝ) * Real.log (p : ℝ) := by
      linarith [htheta_gt, htheta_diff, hsum_le]
    have h2 : (1 : ℝ) < (S_p.card : ℝ) := lt_of_mul_lt_mul_right h1 hlogp_pos.le
    exact_mod_cast h2
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard_gt1
  have hprop : ∀ k ∈ S_p, k.Prime ∧ k % 840 = 751 ∧ 4 * p < 9 * k ∧ 2 * k < p := by
    intro k hk
    have hmem := Finset.mem_filter.mp hk
    have hioc := Finset.mem_Ioc.mp hmem.1
    have hmod : k % 840 = 751 := by
      have hcast : ((k : ℕ) : ZMod 840) = ((751 : ℕ) : ZMod 840) := hmem.2.2
      have hmeq : k ≡ 751 [MOD 840] := (ZMod.natCast_eq_natCast_iff k 751 840).mp hcast
      simpa [Nat.ModEq] using hmeq
    have h4p9k : 4 * p < 9 * k := by
      have hlt : 4 * (p : ℝ) / 9 < (k : ℝ) := (Nat.floor_lt (by positivity)).mp hioc.1
      have hlt' : (4 * p : ℝ) < (9 * k : ℝ) := by linarith
      exact_mod_cast hlt'
    have h2kp : 2 * k < p := by
      have hle : (k : ℝ) ≤ (p : ℝ) / 2 := (Nat.le_floor_iff (by linarith)).mp hioc.2
      have hle' : (2 * k : ℝ) ≤ (p : ℝ) := by linarith
      have hle_nat : 2 * k ≤ p := by exact_mod_cast hle'
      have hpodd : Odd p := hp.odd_of_ne_two hp2
      obtain ⟨t, ht⟩ := hpodd
      omega
    exact ⟨hmem.2.1, hmod, h4p9k, h2kp⟩
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · obtain ⟨h1, h2, h3, h4⟩ := hprop u hu
    obtain ⟨h5, h6, h7, h8⟩ := hprop v hv
    exact ⟨u, v, h1, h2, h3, h4, h5, h6, h7, h8, hlt⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hprop v hv
    obtain ⟨h5, h6, h7, h8⟩ := hprop u hu
    exact ⟨v, u, h1, h2, h3, h4, h5, h6, h7, h8, hgt⟩

end PNTInAP

/-! ## Part 3: Final assembly of H2 -/

theorem prove_H2 : OMA.R_oeis_a309387_R2.H2 := by
  obtain ⟨P, hP⟩ := exists_two_primes_751_mod_840
  refine ⟨P, ?_⟩
  intro p q hpP hp hp2 _ _ _ _ _ h4pq
  obtain ⟨k₁, k₂, hk₁, hk₁_840, h4p9k₁, h2k₁p, hk₂, hk₂_840, h4p9k₂, h2k₂p, hklt⟩ :=
    hP p hpP hp hp2
  exact four_mul_p_mem_of_two_primes hp hp2 h4pq hk₁ hk₁_840 h4p9k₁ h2k₁p
    hk₂ hk₂_840 h4p9k₂ h2k₂p hklt

end OMA_A309387_R2_H2

theorem OMA.solution : OMA.R_oeis_a309387_R2.H2 :=
  OMA_A309387_R2_H2.prove_H2
