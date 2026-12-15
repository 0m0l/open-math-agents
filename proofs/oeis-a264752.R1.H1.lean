import OMAReductions.R_oeis_a264752_R1
import Mathlib

private lemma nat_eq_pow_of_mul_eq_pow {a b c k : ℕ} (hcop : Nat.Coprime a b)
    (h : a * b = c ^ k) : ∃ d : ℕ, a = d ^ k :=
  exists_eq_pow_of_mul_eq_pow
    (isUnit_of_dvd_one (hcop ▸ Nat.dvd_gcd (gcd_dvd_left a b) (gcd_dvd_right a b))) h

private lemma succ_pow_ge_pow_add_three {u c : ℕ} (hu : 1 ≤ u) (hc : 2 ≤ c) :
    u ^ c + 3 ≤ (u + 1) ^ c := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
  clear hc
  induction d with
  | zero => simp only [Nat.zero_add]; nlinarith
  | succ d ih =>
    have h1 : (u + 1) * (u ^ (d + 2) + 3) ≤ (u + 1) * (u + 1) ^ (d + 2) :=
      Nat.mul_le_mul_left _ ih
    have h2 : 1 ≤ u ^ (d + 2) := Nat.one_le_pow _ _ hu
    have h3 : (u + 1) ^ (d + 1 + 2) = (u + 1) * (u + 1) ^ (d + 2) := by
      rw [show d + 1 + 2 = d + 2 + 1 by omega, pow_succ']
    have h4 : u ^ (d + 1 + 2) = u * u ^ (d + 2) := by
      rw [show d + 1 + 2 = d + 2 + 1 by omega, pow_succ']
    nlinarith

private lemma coprime_pred_succ_of_even {t : ℕ} (ht : 2 ≤ t) (hte : Even t) :
    Nat.Coprime (t - 1) (t + 1) := by
  refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
  have hdvd : p ∣ 2 := by
    have hsub : t + 1 - (t - 1) = 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub h2 h1
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
  subst hp2
  rcases hte with ⟨k, rfl⟩
  omega

private lemma even_sq_sub_one_not_pow {t y c : ℕ} (ht : 2 ≤ t) (hte : Even t)
    (hc : 2 ≤ c) (h : t ^ 2 - 1 = y ^ c) : False := by
  have h1 : (t - 1) * (t + 1) = t ^ 2 - 1 := by
    zify [show 1 ≤ t by omega, show 1 ≤ t ^ 2 by nlinarith]
    ring
  have hmul : (t - 1) * (t + 1) = y ^ c := h1.trans h
  have hcop : Nat.Coprime (t - 1) (t + 1) := coprime_pred_succ_of_even ht hte
  obtain ⟨u, hu⟩ := nat_eq_pow_of_mul_eq_pow hcop hmul
  obtain ⟨v, hv⟩ := nat_eq_pow_of_mul_eq_pow hcop.symm (by rwa [mul_comm] at hmul)
  have hu1 : 1 ≤ u := by
    by_contra hlt
    have hu0 : u = 0 := by omega
    have h0 : t - 1 = 0 := by rw [hu, hu0, zero_pow (by omega)]
    omega
  have huv_pow : u ^ c < v ^ c := by rw [← hu, ← hv]; omega
  have huv : u < v := by
    by_contra hge
    have : v ^ c ≤ u ^ c := Nat.pow_le_pow_left (by omega) c
    omega
  have hle : u ^ c + 3 ≤ v ^ c :=
    (succ_pow_ge_pow_add_three hu1 hc).trans (Nat.pow_le_pow_left huv c)
  omega

private lemma pow_two_add_one_not_pow {a z d : ℕ} (ha : 4 ≤ a) (hd : 2 ≤ d)
    (h : 2 ^ a + 1 = z ^ d) : False := by
  have hz_odd : Odd z := by
    by_contra he
    rw [Nat.not_odd_iff_even] at he
    have : Even (z ^ d) := he.pow_of_ne_zero (by omega)
    rw [← h] at this
    have h2 : Even (2 ^ a) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    rcases h2 with ⟨k, hk⟩
    rcases this with ⟨m, hm⟩
    omega
  have hz3 : 3 ≤ z := by
    rcases hz_odd with ⟨k, hk⟩
    by_contra hlt
    have hk0 : k = 0 := by omega
    have hz1 : z = 1 := by omega
    have h1 : z ^ d = 1 := by rw [hz1, one_pow]
    have : 16 ≤ 2 ^ a := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    omega
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | hd_odd
  · set w := z ^ k
    have hsq : 2 ^ a + 1 = w ^ 2 := by rw [h]; dsimp [w]; ring
    have hw3 : 3 ≤ w := by
      have hk1 : 1 ≤ k := by omega
      calc 3 ≤ z := hz3
        _ = z ^ 1 := (pow_one z).symm
        _ ≤ z ^ k := Nat.pow_le_pow_right (by omega) hk1
    have hmul : (w - 1) * (w + 1) = 2 ^ a := by
      zify [show 1 ≤ w by omega]
      nlinarith
    have hd1 : w - 1 ∣ 2 ^ a := ⟨w + 1, hmul.symm⟩
    have hd2 : w + 1 ∣ 2 ^ a := ⟨w - 1, by linarith⟩
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
    have hij : 2 ^ i + 2 = 2 ^ j := by omega
    have hi1 : i ≤ 1 := by
      by_contra hgt
      have h4i : 4 ∣ 2 ^ i := by
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
        exact ⟨2 ^ m, by ring⟩
      have hij_lt : i < j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
      have h4j : 4 ∣ 2 ^ j := by
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
        exact ⟨2 ^ m, by ring⟩
      omega
    interval_cases i
    · have hj3 : 2 ^ j = 3 := by omega
      have hjp : j ≠ 0 := by rintro rfl; norm_num at hj3
      have h2 : 2 ∣ 2 ^ j := dvd_pow_self 2 hjp
      omega
    · have hj2 : 2 ^ j = 4 := by omega
      have hi2 : w - 1 = 2 := by rw [hi]; norm_num
      have hj4 : w + 1 = 4 := by rw [hj, hj2]
      have hmul2 : 2 * 4 = 2 ^ a := by conv_lhs => rw [← hi2, ← hj4]; exact hmul
      have ha3 : 2 ^ a = 2 ^ 3 := by norm_num at hmul2 ⊢; exact hmul2.symm
      have : a = 3 := Nat.pow_right_injective (by norm_num) ha3
      omega
  · set S := ∑ i ∈ Finset.range d, z ^ i
    have hsum : (z - 1) * S = 2 ^ a := by
      have hz1 : 1 ≤ z := by omega
      have hpow1 : 1 ≤ z ^ d := Nat.one_le_pow _ _ (by omega)
      have hnat : z ^ d - 1 = 2 ^ a := by omega
      zify [hz1]
      have hzd : (z : ℤ) ^ d - 1 = ((2 ^ a : ℕ) : ℤ) := by
        zify [hpow1] at hnat
        exact hnat
      have hg := geom_sum_mul (z : ℤ) d
      dsimp [S]
      push_cast
      linarith
    have hSdvd : S ∣ 2 ^ a := ⟨z - 1, by linarith⟩
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hSdvd
    have hSodd : S % 2 = 1 := by
      have hmod : S % 2 = (∑ i ∈ Finset.range d, z ^ i % 2) % 2 := by
        dsimp [S]
        rw [Finset.sum_nat_mod]
      have hterm : ∀ i ∈ Finset.range d, z ^ i % 2 = 1 := by
        intro i _
        exact Nat.odd_iff.mp hz_odd.pow
      rw [hmod, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one]
      exact Nat.odd_iff.mp hd_odd
    have hm0 : m = 0 := by
      by_contra hm_ne
      have : 2 ∣ 2 ^ m := dvd_pow_self 2 hm_ne
      omega
    have hS1 : S = 1 := by rw [hm, hm0, pow_zero]
    have hd3 : 3 ≤ d := by
      rcases hd_odd with ⟨t, rfl⟩
      omega
    have hSge : 3 ≤ S := by
      dsimp [S]
      have h0 : 0 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
      have hsub : {0, 1} ⊆ Finset.range d := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun i => z ^ i) hsub
      simp only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hle
      omega
    omega

private lemma not_good_iff {k : ℕ} (hk : 2 ≤ k) (h : ¬ OMA.S_oeis_a264752.IsGood k) :
    k.Prime ∨ ∃ m e : ℕ, 2 ≤ e ∧ k = m ^ e := by
  by_contra hnot
  push Not at hnot
  exact h ⟨by omega, hnot.1, fun ⟨m, e, he, hme⟩ => hnot.2 m e he hme⟩

private lemma four_dvd_pow_of_even {m e : ℕ} (hm : Even m) (he : 2 ≤ e) : 4 ∣ m ^ e := by
  rcases hm with ⟨t, rfl⟩
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
  exact ⟨(t + t) ^ f * t ^ 2, by ring⟩

theorem OMA.solution : OMA.R_oeis_a264752_R1.H1 := by
  intro s hs h0 h1 h2
  rcases Nat.even_or_odd s with hs_even | hs_odd
  · exfalso
    have hnp0 : ¬ s.Prime := fun hp => by
      have : s = 2 := (Nat.Prime.even_iff hp).mp hs_even
      omega
    have hnp2 : ¬ (s + 2).Prime := fun hp => by
      have h2e : Even (s + 2) := by rcases hs_even with ⟨t, rfl⟩; exact ⟨t + 1, by ring⟩
      have : s + 2 = 2 := (Nat.Prime.even_iff hp).mp h2e
      omega
    obtain ⟨y, c, hc, hy⟩ := (not_good_iff (by omega) h0).resolve_left hnp0
    obtain ⟨z, d, hd, hz⟩ := (not_good_iff (by omega) h2).resolve_left hnp2
    have hye : Even y := (Nat.even_pow.mp (hy ▸ hs_even)).1
    have hze : Even z := by
      have h2e : Even (s + 2) := by rcases hs_even with ⟨t, rfl⟩; exact ⟨t + 1, by ring⟩
      exact (Nat.even_pow.mp (hz ▸ h2e)).1
    have hd0 : 4 ∣ s := hy ▸ four_dvd_pow_of_even hye hc
    have hd2 : 4 ∣ s + 2 := hz ▸ four_dvd_pow_of_even hze hd
    omega
  · have hs1e : Even (s + 1) := by rcases hs_odd with ⟨t, rfl⟩; exact ⟨t + 1, by ring⟩
    have hnp1 : ¬ (s + 1).Prime := fun hp => by
      have : s + 1 = 2 := (Nat.Prime.even_iff hp).mp hs1e
      omega
    obtain ⟨m, a, ha2, hma⟩ := (not_good_iff (by omega) h1).resolve_left hnp1
    have hme : Even m := (Nat.even_pow.mp (hma ▸ hs1e)).1
    have hm_ne0 : m ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hma
      omega
    have hm_ne2 : m ≠ 2 := by
      rintro rfl
      have ha4 : 4 ≤ a := by
        by_contra hlt
        have ha3 : a ≤ 3 := by omega
        have : 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) ha3
        omega
      rcases Nat.even_or_odd a with ⟨b, rfl⟩ | ha_odd
      · have hb2 : 2 ≤ b := by omega
        have htb : 4 ≤ 2 ^ b := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb2
        have hsq : s + 1 = (2 ^ b) ^ 2 := by rw [hma]; ring
        have hmul : (2 ^ b - 1) * (2 ^ b + 1) = s := by
          zify [show 1 ≤ 2 ^ b by omega, show 1 ≤ s by omega]
          have : (s : ℤ) + 1 = ((2 ^ b : ℕ) : ℤ) ^ 2 := by exact_mod_cast hsq
          nlinarith
        have hdvd : (2 ^ b - 1) ∣ s := ⟨2 ^ b + 1, hmul.symm⟩
        have hnp0 : ¬ s.Prime := fun hp => by
          rcases hp.eq_one_or_self_of_dvd (2 ^ b - 1) hdvd with h | h
          · omega
          · rw [← hmul] at h
            nlinarith
        obtain ⟨y, c, hc, hy⟩ := (not_good_iff (by omega) h0).resolve_left hnp0
        exact even_sq_sub_one_not_pow (t := 2 ^ b) (by omega)
          (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))) hc (by rw [← hsq, ← hy]; omega)
      · have hs2 : s + 2 = 2 ^ a + 1 := by omega
        have hd3 : 3 ∣ s + 2 := by
          have hd' := Odd.nat_add_dvd_pow_add_pow 2 1 ha_odd
          rw [one_pow, show 2 + 1 = 3 by norm_num] at hd'
          rwa [hs2]
        have hnp2 : ¬ (s + 2).Prime := fun hp => by
          rcases hp.eq_one_or_self_of_dvd 3 hd3 with h | h <;> omega
        obtain ⟨z, d, hd, hz⟩ := (not_good_iff (by omega) h2).resolve_left hnp2
        exact pow_two_add_one_not_pow ha4 hd (by rw [← hs2, hz])
    have hm4 : 4 ≤ m := by
      rcases hme with ⟨t, rfl⟩
      omega
    have ha_odd : Odd a := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      rcases hnot with ⟨b, rfl⟩
      have hb1 : 1 ≤ b := by omega
      set t := m ^ b
      have ht4 : 4 ≤ t := by
        calc 4 ≤ m := hm4
          _ = m ^ 1 := (pow_one m).symm
          _ ≤ m ^ b := Nat.pow_le_pow_right (by omega) hb1
      have hte : Even t := hme.pow_of_ne_zero (by omega)
      have ht2 : s + 1 = t ^ 2 := by rw [hma]; dsimp [t]; ring
      have hmul : (t - 1) * (t + 1) = s := by
        zify [show 1 ≤ t by omega]
        have : (s : ℤ) + 1 = (t : ℤ) ^ 2 := by exact_mod_cast ht2
        nlinarith
      have hdvd : (t - 1) ∣ s := ⟨t + 1, hmul.symm⟩
      have hnp0 : ¬ s.Prime := fun hp => by
        rcases hp.eq_one_or_self_of_dvd (t - 1) hdvd with h | h
        · omega
        · rw [← hmul] at h
          nlinarith
      obtain ⟨y, c, hc, hy⟩ := (not_good_iff (by omega) h0).resolve_left hnp0
      exact even_sq_sub_one_not_pow (by omega) hte hc (by rw [← ht2, ← hy]; omega)
    have ha3 : 3 ≤ a := by
      rcases ha_odd with ⟨t, rfl⟩
      omega
    have hma_gt : m + 1 < m ^ a := by
      have hm3 : m ^ 3 ≤ m ^ a := Nat.pow_le_pow_right (by omega) ha3
      have hcub : m ^ 3 = m * m * m := by ring
      nlinarith
    have hdvd_s : (m - 1) ∣ s := by
      have hd' : ((m - 1 : ℕ) : ℤ) ∣ (s : ℤ) := by
        have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by zify [show 1 ≤ m by omega]
        have hs1 : (s : ℤ) + 1 = (m : ℤ) ^ a := by exact_mod_cast hma
        have hpow : (s : ℤ) = (m : ℤ) ^ a - 1 ^ a := by rw [one_pow]; linarith
        rw [hsub, hpow]
        exact sub_dvd_pow_sub_pow (m : ℤ) 1 a
      exact Int.natCast_dvd_natCast.mp hd'
    have hnp0 : ¬ s.Prime := fun hp => by
      rcases hp.eq_one_or_self_of_dvd (m - 1) hdvd_s with h | h <;> omega
    obtain ⟨y, c, hc, hy⟩ := (not_good_iff (by omega) h0).resolve_left hnp0
    have hdvd_s2 : (m + 1) ∣ s + 2 := by
      have h := Odd.nat_add_dvd_pow_add_pow m 1 ha_odd
      rw [one_pow] at h
      rwa [show m ^ a + 1 = s + 2 by omega] at h
    have hnp2 : ¬ (s + 2).Prime := fun hp => by
      rcases hp.eq_one_or_self_of_dvd (m + 1) hdvd_s2 with h | h <;> omega
    obtain ⟨z, d, hd, hz⟩ := (not_good_iff (by omega) h2).resolve_left hnp2
    exact ⟨m, a, hm4, hme, ha3, ha_odd, hma, ⟨y, c, hc, hy⟩, ⟨z, d, hd, hz⟩⟩
