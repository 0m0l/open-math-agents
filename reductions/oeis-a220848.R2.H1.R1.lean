import OMAReductions.R_oeis_a220848_R2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
Eliminates three infinite classes from `OMA.R_oeis_a220848_R2.H1`:
1. All `m` with `m.divisors.card ≤ 6` (including `D = 4, 5, 6`),
2. All odd `m` with `Even m.divisors.card`,
3. All multiples of `12` (`12 ∣ m`).
-/

namespace OMA.R_oeis_a220848_R2_H1_R1

open Finset OMA.S_oeis_a220848

private lemma cube_poly_mod_four {p : ℕ} (hp : Odd p) : (1 + p + p ^ 3) % 4 = 3 := by
  obtain ⟨k, rfl⟩ := hp
  have h : 1 + (2 * k + 1) + (2 * k + 1) ^ 3 = 4 * (2 * k ^ 3 + 3 * k ^ 2 + 2 * k) + 3 := by ring
  omega

private lemma cube_poly_odd {p : ℕ} (hp : Odd p) : Odd (1 + p + p ^ 3) := by
  have h := cube_poly_mod_four hp
  rw [Nat.odd_iff]
  omega

private lemma a_odd_mod_two {m : ℕ} (hm : Odd m) : a m % 2 = m.divisors.card % 2 := by
  have hprod : ∀ d ∈ m.divisors, (∏ e ∈ m.divisors.filter (· ≤ d), e) % 2 = 1 := by
    intro d _
    apply Finset.prod_induction id (fun y => y % 2 = 1)
    · intro u v hu hv; simp [Nat.mul_mod, hu, hv]
    · rfl
    · intro e he
      have hed : e ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
      exact Nat.odd_iff.mp (hm.of_dvd_nat hed)
  unfold a
  rw [Finset.sum_nat_mod]
  have hsum : (∑ d ∈ m.divisors, (∏ e ∈ m.divisors.filter (· ≤ d), e) % 2) =
      ∑ _ ∈ m.divisors, 1 := Finset.sum_congr rfl hprod
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]

private lemma odd_even_card_elim {m p : ℕ} (hm_odd : Odd m) (hcard_even : Even m.divisors.card)
    (hp_odd : Odd p) (heq : a m = 1 + p + p ^ 3) : False := by
  have h1 : a m % 2 = m.divisors.card % 2 := a_odd_mod_two hm_odd
  have h2 : m.divisors.card % 2 = 0 := Nat.even_iff.mp hcard_even
  have h3 : (1 + p + p ^ 3) % 2 = 1 := Nat.odd_iff.mp (cube_poly_odd hp_odd)
  omega

private lemma twelve_dvd_mod_four {m : ℕ} (hm : 0 < m) (h12 : 12 ∣ m) : a m % 4 = 1 := by
  have hne : m ≠ 0 := hm.ne'
  have h1m : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hne
  have h2m : 2 ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_trans ⟨6, by norm_num⟩ h12, hne⟩
  have h3m : 3 ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_trans ⟨4, by norm_num⟩ h12, hne⟩
  have h4m : 4 ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_trans ⟨3, by norm_num⟩ h12, hne⟩
  have hf1 : (∏ e ∈ m.divisors.filter (· ≤ 1), e) = 1 := by
    have hs : m.divisors.filter (· ≤ 1) = {1} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hle⟩
        have := Nat.pos_of_dvd_of_pos hd hm
        omega
      · rintro rfl
        exact ⟨⟨one_dvd m, hne⟩, le_rfl⟩
    rw [hs, Finset.prod_singleton]
  have hf2 : (∏ e ∈ m.divisors.filter (· ≤ 2), e) = 2 := by
    have hs : m.divisors.filter (· ≤ 2) = {1, 2} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hle⟩
        have := Nat.pos_of_mem_divisors he
        omega
      · rintro (rfl | rfl)
        · exact ⟨h1m, by decide⟩
        · exact ⟨h2m, le_rfl⟩
    rw [hs, Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hf3 : (∏ e ∈ m.divisors.filter (· ≤ 3), e) = 6 := by
    have hs : m.divisors.filter (· ≤ 3) = {1, 2, 3} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hle⟩
        have := Nat.pos_of_mem_divisors he
        omega
      · rintro (rfl | rfl | rfl)
        · exact ⟨h1m, by decide⟩
        · exact ⟨h2m, by decide⟩
        · exact ⟨h3m, le_rfl⟩
    rw [hs, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  let S := ((m.divisors.erase 1).erase 2).erase 3
  have h2s : 2 ∈ m.divisors.erase 1 := Finset.mem_erase.mpr ⟨by decide, h2m⟩
  have h3s : 3 ∈ (m.divisors.erase 1).erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h3m⟩⟩
  have hdvd4 : 4 ∣ ∑ d ∈ S, ∏ e ∈ m.divisors.filter (· ≤ d), e := by
    apply Finset.dvd_sum
    intro d hd
    have hd3 : d ≠ 3 := (Finset.mem_erase.mp hd).1
    have hd2 : d ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    have hd1 : d ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1
    have hdm : d ∈ m.divisors :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hdm
    apply Finset.dvd_prod_of_mem
    exact Finset.mem_filter.mpr ⟨h4m, by omega⟩
  unfold a
  rw [← Finset.add_sum_erase _ _ h1m, ← Finset.add_sum_erase _ _ h2s,
    ← Finset.add_sum_erase _ _ h3s, hf1, hf2, hf3]
  obtain ⟨k, hk⟩ := hdvd4
  change (1 + (2 + (6 + ∑ d ∈ S, ∏ e ∈ m.divisors.filter (· ≤ d), e))) % 4 = 1
  rw [hk]
  omega

private lemma card_le_three_elim {m p : ℕ} (hm : 1024 < m) (hcard : m.divisors.card ≤ 3)
    (hlt : m < p ^ 2) (hp : p.Prime) (heq : a m = 1 + p + p ^ 3) : False := by
  have hup := OMA.T67Bounds.upper m (by omega)
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hm1 : m + 1 ≤ p ^ 2 := hlt
  have h1 : (m + 1) ^ m.divisors.card ≤ (p ^ 2) ^ m.divisors.card :=
    Nat.pow_le_pow_left hm1 _
  have h2 : (p ^ 2) ^ m.divisors.card ≤ (p ^ 2) ^ 3 :=
    Nat.pow_le_pow_right (by positivity) hcard
  have h3 : (p ^ 2) ^ 3 = p ^ 6 := by ring
  have h4 : (a m) ^ 2 ≤ p ^ 6 := hup.trans (h1.trans (h2.trans_eq h3))
  have h5 : p ^ 3 < a m := by rw [heq]; omega
  have h6 : p ^ 6 < (a m) ^ 2 := by
    calc p ^ 6 = (p ^ 3) ^ 2 := by ring
    _ < (a m) ^ 2 := Nat.pow_lt_pow_left h5 (by decide)
  omega

private lemma card_four_elim {m p : ℕ} (hm : 1024 < m) (hcard : m.divisors.card = 4)
    (hp_odd : Odd p) (heq : a m = 1 + p + p ^ 3) : False := by
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · obtain ⟨hp_min, hmul, hshape⟩ := OMA.T67Four.four_divisor_shape hcard
    have h2dvd : 2 ∣ m := even_iff_two_dvd.mp hm_even
    have hmin2 : m.minFac = 2 := by
      apply le_antisymm
      · exact Nat.minFac_le_of_dvd (by decide) h2dvd
      · exact (Nat.minFac_prime (by omega)).two_le
    rw [hmin2] at hmul hshape
    rcases hshape with ⟨hq, h2q⟩ | hq
    · have hval := OMA.T67Four.value_four hcard
      rw [hmin2] at hval
      have hq_odd : Odd (m / 2) := hq.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := hq_odd
      have hm_eq : m = 4 * k + 2 := by omega
      have ha4 : a m % 4 = 1 := by
        rw [hval, hm_eq]
        have hexp : 1 + 2 + (4 * k + 2) + (4 * k + 2) ^ 2 = 4 * (4 * k ^ 2 + 5 * k + 2) + 1 := by
          ring
        omega
      have hp4 : (1 + p + p ^ 3) % 4 = 3 := cube_poly_mod_four hp_odd
      omega
    · have hm8 : m = 8 := by rw [hq] at hmul; omega
      omega
  · exact odd_even_card_elim hm_odd (by rw [hcard]; exact ⟨2, rfl⟩) hp_odd heq

private lemma sum_prod_five {d₁ d₂ d₃ d₄ d₅ m : ℕ}
    (h12 : d₁ < d₂) (h23 : d₂ < d₃) (h34 : d₃ < d₄) (h45 : d₄ < d₅)
    (hdivs : m.divisors = {d₁, d₂, d₃, d₄, d₅}) :
    a m = d₁ + d₁ * d₂ + d₁ * d₂ * d₃ + d₁ * d₂ * d₃ * d₄ + d₁ * d₂ * d₃ * d₄ * d₅ := by
  have h1 : d₁ ∉ ({d₂, d₃, d₄, d₅} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : d₂ ∉ ({d₃, d₄, d₅} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : d₃ ∉ ({d₄, d₅} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h4 : d₄ ∉ ({d₅} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have h12' : d₁ ∉ ({d₂, d₃, d₄} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h22' : d₂ ∉ ({d₃, d₄} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h32' : d₃ ∉ ({d₄} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have h13' : d₁ ∉ ({d₂, d₃} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h23' : d₂ ∉ ({d₃} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have h14' : d₁ ∉ ({d₂} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have f1 : ({d₁, d₂, d₃, d₄, d₅} : Finset ℕ).filter (· ≤ d₁) = {d₁} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have f2 : ({d₁, d₂, d₃, d₄, d₅} : Finset ℕ).filter (· ≤ d₂) = {d₁, d₂} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have f3 : ({d₁, d₂, d₃, d₄, d₅} : Finset ℕ).filter (· ≤ d₃) = {d₁, d₂, d₃} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have f4 : ({d₁, d₂, d₃, d₄, d₅} : Finset ℕ).filter (· ≤ d₄) = {d₁, d₂, d₃, d₄} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have f5 : ({d₁, d₂, d₃, d₄, d₅} : Finset ℕ).filter (· ≤ d₅) = {d₁, d₂, d₃, d₄, d₅} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [a, hdivs, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_singleton]
  rw [f1, f2, f3, f4, f5]
  rw [Finset.prod_singleton,
    Finset.prod_insert h14', Finset.prod_singleton,
    Finset.prod_insert h13', Finset.prod_insert h23', Finset.prod_singleton,
    Finset.prod_insert h12', Finset.prod_insert h22', Finset.prod_insert h32', Finset.prod_singleton,
    Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3, Finset.prod_insert h4,
    Finset.prod_singleton]
  ring

private lemma a_pow_four {q : ℕ} (hq : q.Prime) :
    a (q ^ 4) = 1 + q + q ^ 3 + q ^ 6 + q ^ 10 := by
  have hq_divs : (q ^ 4).divisors = {1, q, q ^ 2, q ^ 3, q ^ 4} := by
    rw [Nat.divisors_prime_pow hq, show Finset.range 5 = {0, 1, 2, 3, 4} by decide]
    simp [Finset.map_insert]
  have hlt1 : 1 < q := hq.one_lt
  have hlt2 : q < q ^ 2 := by nlinarith
  have hlt3 : q ^ 2 < q ^ 3 := by nlinarith
  have hlt4 : q ^ 3 < q ^ 4 := by nlinarith
  rw [sum_prod_five hlt1 hlt2 hlt3 hlt4 hq_divs]
  ring

private lemma card_five_elim {m p : ℕ} (hm : 1024 < m) (hcard : m.divisors.card = 5)
    (hp_odd : Odd p) (heq : a m = 1 + p + p ^ 3) : False := by
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  let k := m.factorization q
  let r := m / q ^ k
  have hqdvd : q ^ k ∣ m := Nat.ordProj_dvd m q
  have hqr : q ^ k * r = m := Nat.mul_div_cancel' hqdvd
  have hnotq : ¬ q ∣ r := by
    intro hqr_dvd
    have hpow : q ^ (k + 1) ∣ m := by
      rw [pow_succ, ← hqr]
      exact mul_dvd_mul_left (q ^ k) hqr_dvd
    have hle := (hq.pow_dvd_iff_le_factorization (by omega)).mp hpow
    omega
  have hcop : Nat.Coprime (q ^ k) r := (hq.coprime_iff_not_dvd.mpr hnotq).pow_left k
  have hcards : (q ^ k).divisors.card * r.divisors.card = 5 := by
    rw [← hcop.card_divisors_mul, hqr, hcard]
  have hkpos : 0 < k := hq.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd m)
  have hqk_card : (q ^ k).divisors.card = k + 1 := by
    rw [Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range]
  rw [hqk_card] at hcards
  have hr_dvd5 : r.divisors.card ∣ 5 := ⟨k + 1, by linarith⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hr_dvd5 with hr1 | hr5
  · have hr_eq1 : r = 1 := by
      have hpos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) (pow_pos hq.pos k)
      have h1 : 1 ∈ r.divisors := Nat.one_mem_divisors.mpr hpos.ne'
      by_contra hne
      have hrmem : r ∈ r.divisors := Nat.mem_divisors_self r hpos.ne'
      have h2le : 2 ≤ r.divisors.card := by
        have hsub : ({1, r} : Finset ℕ) ⊆ r.divisors := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h1
          · rw [Finset.mem_singleton.mp hx]; exact hrmem
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hne]), Finset.card_singleton] at hc
        exact hc
      omega
    have hk4 : k = 4 := by rw [hr1] at hcards; omega
    have hmq4 : m = q ^ 4 := by rw [← hqr, hk4, hr_eq1, mul_one]
    by_cases hq2 : q = 2
    · rw [hq2] at hmq4; omega
    · have hq_odd : Odd q := by
        rcases hq.eq_two_or_odd with h2 | hmod
        · exact absurd h2 hq2
        · exact Nat.odd_iff.mpr hmod
      have hval : a m = 1 + q + q ^ 3 + q ^ 6 + q ^ 10 := hmq4 ▸ a_pow_four hq
      obtain ⟨t, ht⟩ := hq_odd
      have ha4 : a m % 4 = 1 := by
        rw [hval, ht]
        have hexp : 1 + (2 * t + 1) + (2 * t + 1) ^ 3 + (2 * t + 1) ^ 6 + (2 * t + 1) ^ 10 =
            4 * (256 * t ^ 10 + 1280 * t ^ 9 + 2880 * t ^ 8 + 3840 * t ^ 7 + 3376 * t ^ 6 +
              2064 * t ^ 5 + 900 * t ^ 4 + 282 * t ^ 3 + 63 * t ^ 2 + 10 * t + 1) + 1 := by ring
        omega
      have hp4 : (1 + p + p ^ 3) % 4 = 3 := cube_poly_mod_four hp_odd
      omega
  · rw [hr5] at hcards
    have : k + 1 = 1 := by nlinarith
    omega

private lemma between_cubes_ne {m p : ℕ} (hlo : m ^ 3 + m + 1 < a m)
    (hhi : a m < (m + 1) ^ 3 + (m + 1) + 1) : a m ≠ 1 + p + p ^ 3 := by
  intro heq
  by_cases hle : p ≤ m
  · have h1 : p ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  · have hge : m + 1 ≤ p := by omega
    have h1 : (m + 1) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hge 3
    omega

private lemma prime_of_card_divisors_eq_two {r : ℕ} (hrc : r.divisors.card = 2) : r.Prime := by
  have hr1 : 1 < r := by
    have hpos : 0 < r := by
      by_contra h0
      have : r = 0 := by omega
      subst this; simp at hrc
    by_contra hle
    have : r = 1 := by omega
    subst this; simp at hrc
  by_contra hnp
  let q := r.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqlt : q < r := (Nat.not_prime_iff_minFac_lt hr1).mp hnp
  have hqgt : 1 < q := hqp.one_lt
  have hsub : ({1, q, r} : Finset ℕ) ⊆ r.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have h1 : (1 : ℕ) ∉ ({q, r} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : q ∉ ({r} : Finset ℕ) := by simp [hqlt.ne]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton] at hc
  omega

private lemma sum_prod_six {d₁ d₂ d₃ d₄ d₅ d₆ m : ℕ}
    (h12 : d₁ < d₂) (h23 : d₂ < d₃) (h34 : d₃ < d₄) (h45 : d₄ < d₅) (h56 : d₅ < d₆)
    (hdivs : m.divisors = {d₁, d₂, d₃, d₄, d₅, d₆}) :
    a m = d₁ + d₁ * d₂ + d₁ * d₂ * d₃ + d₁ * d₂ * d₃ * d₄ + d₁ * d₂ * d₃ * d₄ * d₅ +
      d₁ * d₂ * d₃ * d₄ * d₅ * d₆ := by
  have h1 : d₁ ∉ ({d₂, d₃, d₄, d₅, d₆} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : d₂ ∉ ({d₃, d₄, d₅, d₆} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h3 : d₃ ∉ ({d₄, d₅, d₆} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h4 : d₄ ∉ ({d₅, d₆} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h5 : d₅ ∉ ({d₆} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have h12' : d₁ ∉ ({d₂, d₃, d₄, d₅} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h22' : d₂ ∉ ({d₃, d₄, d₅} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h32' : d₃ ∉ ({d₄, d₅} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h42' : d₄ ∉ ({d₅} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have h13' : d₁ ∉ ({d₂, d₃, d₄} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h23' : d₂ ∉ ({d₃, d₄} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h33' : d₃ ∉ ({d₄} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have h14' : d₁ ∉ ({d₂, d₃} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h24' : d₂ ∉ ({d₃} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have h15' : d₁ ∉ ({d₂} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have f1 : ({d₁, d₂, d₃, d₄, d₅, d₆} : Finset ℕ).filter (· ≤ d₁) = {d₁} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have f2 : ({d₁, d₂, d₃, d₄, d₅, d₆} : Finset ℕ).filter (· ≤ d₂) = {d₁, d₂} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have f3 : ({d₁, d₂, d₃, d₄, d₅, d₆} : Finset ℕ).filter (· ≤ d₃) = {d₁, d₂, d₃} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have f4 : ({d₁, d₂, d₃, d₄, d₅, d₆} : Finset ℕ).filter (· ≤ d₄) = {d₁, d₂, d₃, d₄} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have f5 : ({d₁, d₂, d₃, d₄, d₅, d₆} : Finset ℕ).filter (· ≤ d₅) = {d₁, d₂, d₃, d₄, d₅} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have f6 : ({d₁, d₂, d₃, d₄, d₅, d₆} : Finset ℕ).filter (· ≤ d₆) = {d₁, d₂, d₃, d₄, d₅, d₆} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [a, hdivs, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  rw [f1, f2, f3, f4, f5, f6]
  rw [Finset.prod_singleton,
    Finset.prod_insert h15', Finset.prod_singleton,
    Finset.prod_insert h14', Finset.prod_insert h24', Finset.prod_singleton,
    Finset.prod_insert h13', Finset.prod_insert h23', Finset.prod_insert h33', Finset.prod_singleton,
    Finset.prod_insert h12', Finset.prod_insert h22', Finset.prod_insert h32', Finset.prod_insert h42',
    Finset.prod_singleton,
    Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3, Finset.prod_insert h4,
    Finset.prod_insert h5, Finset.prod_singleton]
  ring

private lemma a_two_mul_sq {q : ℕ} (hq3 : 3 ≤ q)
    (hdivs : (2 * q ^ 2).divisors = {1, 2, q, 2 * q, q ^ 2, 2 * q ^ 2}) :
    a (2 * q ^ 2) = 1 + 2 + 2 * q + 4 * q ^ 2 + 4 * q ^ 4 + 8 * q ^ 6 := by
  have hlt1 : 1 < 2 := by decide
  have hlt2 : 2 < q := by omega
  have hlt3 : q < 2 * q := by omega
  have hlt4 : 2 * q < q ^ 2 := by nlinarith
  have hlt5 : q ^ 2 < 2 * q ^ 2 := by nlinarith
  rw [sum_prod_six hlt1 hlt2 hlt3 hlt4 hlt5 hdivs]
  ring

private lemma a_four_mul {r : ℕ} (hr5 : 5 ≤ r)
    (hdivs : (4 * r).divisors = {1, 2, 4, r, 2 * r, 4 * r}) :
    a (4 * r) = 1 + 2 + 8 + 8 * r + 16 * r ^ 2 + 64 * r ^ 3 := by
  have hlt1 : 1 < 2 := by decide
  have hlt2 : 2 < 4 := by decide
  have hlt3 : 4 < r := by omega
  have hlt4 : r < 2 * r := by omega
  have hlt5 : 2 * r < 4 * r := by omega
  rw [sum_prod_six hlt1 hlt2 hlt3 hlt4 hlt5 hdivs]
  ring

private lemma card_six_elim {m p : ℕ} (hm : 1024 < m) (hcard : m.divisors.card = 6)
    (hp_odd : Odd p) (heq : a m = 1 + p + p ^ 3) : False := by
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · have h2 : Nat.Prime 2 := by decide
    have h2dvd : 2 ∣ m := even_iff_two_dvd.mp hm_even
    let k := m.factorization 2
    let r := m / 2 ^ k
    have h2kdvd : 2 ^ k ∣ m := Nat.ordProj_dvd m 2
    have hqr : 2 ^ k * r = m := Nat.mul_div_cancel' h2kdvd
    have hnot2 : ¬ 2 ∣ r := by
      intro h2r
      have hpow : 2 ^ (k + 1) ∣ m := by
        rw [pow_succ, ← hqr]
        exact mul_dvd_mul_left (2 ^ k) h2r
      have hle := (h2.pow_dvd_iff_le_factorization (by omega)).mp hpow
      omega
    have hcop : Nat.Coprime (2 ^ k) r := (h2.coprime_iff_not_dvd.mpr hnot2).pow_left k
    have hcards : (2 ^ k).divisors.card * r.divisors.card = 6 := by
      rw [← hcop.card_divisors_mul, hqr, hcard]
    have hkpos : 0 < k := h2.factorization_pos_of_dvd (by omega) h2dvd
    have h2k_card : (2 ^ k).divisors.card = k + 1 := by
      rw [Nat.divisors_prime_pow h2, Finset.card_map, Finset.card_range]
    rw [h2k_card] at hcards
    have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) h2kdvd) (pow_pos h2.pos k)
    have hk_dvd6 : k + 1 ∣ 6 := ⟨r.divisors.card, hcards.symm⟩
    have hk_le6 : k + 1 ≤ 6 := Nat.le_of_dvd (by decide) hk_dvd6
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 5 := by
      have : k + 1 = 1 ∨ k + 1 = 2 ∨ k + 1 = 3 ∨ k + 1 = 4 ∨ k + 1 = 5 ∨ k + 1 = 6 := by omega
      rcases this with h | h | h | h | h | h <;> simp_all
    rcases hk_cases with hk1 | hk2 | hk5
    · -- k = 1, r.divisors.card = 3
      have hrc : r.divisors.card = 3 := by
        rw [hk1] at hcards; omega
      obtain ⟨hq, hr_eq, _⟩ := OMA.T67Four.value_three hrc
      obtain ⟨q, hq_def⟩ : ∃ q, q = r.minFac := ⟨r.minFac, rfl⟩
      rw [← hq_def] at hq hr_eq
      have hq_ne2 : q ≠ 2 := by
        intro hq2
        apply hnot2
        rw [hr_eq, hq2]
        decide
      have hq3 : 3 ≤ q := by have := hq.two_le; omega
      have hm_eq : m = 2 * q ^ 2 := by rw [← hqr, hk1, pow_one, hr_eq]
      have hlt2 : 2 < q := by omega
      have hlt3 : q < 2 * q := by omega
      have hlt4 : 2 * q < q ^ 2 := by nlinarith
      have hlt5 : q ^ 2 < 2 * q ^ 2 := by nlinarith
      have hdivs : (2 * q ^ 2).divisors = {1, 2, q, 2 * q, q ^ 2, 2 * q ^ 2} := by
        have hq_pos : 0 < 2 * q ^ 2 := by positivity
        have hs : ({1, 2, q, 2 * q, q ^ 2, 2 * q ^ 2} : Finset ℕ) ⊆ (2 * q ^ 2).divisors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h | h | h | h | h <;> rw [h]
          · exact Nat.mem_divisors.mpr ⟨one_dvd _, hq_pos.ne'⟩
          · exact Nat.mem_divisors.mpr ⟨⟨q ^ 2, by ring⟩, hq_pos.ne'⟩
          · exact Nat.mem_divisors.mpr ⟨⟨2 * q, by ring⟩, hq_pos.ne'⟩
          · exact Nat.mem_divisors.mpr ⟨⟨q, by ring⟩, hq_pos.ne'⟩
          · exact Nat.mem_divisors.mpr ⟨⟨2, by ring⟩, hq_pos.ne'⟩
          · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hq_pos.ne'⟩
        have h1 : (1 : ℕ) ∉ ({2, q, 2 * q, q ^ 2, 2 * q ^ 2} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have h2' : (2 : ℕ) ∉ ({q, 2 * q, q ^ 2, 2 * q ^ 2} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have h3 : q ∉ ({2 * q, q ^ 2, 2 * q ^ 2} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have h4 : 2 * q ∉ ({q ^ 2, 2 * q ^ 2} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have h5 : q ^ 2 ∉ ({2 * q ^ 2} : Finset ℕ) := by
          simp only [Finset.mem_singleton]; omega
        have hc6 : ({1, 2, q, 2 * q, q ^ 2, 2 * q ^ 2} : Finset ℕ).card = 6 := by
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2',
            Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
            Finset.card_insert_of_notMem h5, Finset.card_singleton]
        rw [hm_eq] at hcard
        exact (Finset.eq_of_subset_of_card_le hs (by omega)).symm
      have hval : a m = 1 + 2 + 2 * q + 4 * q ^ 2 + 4 * q ^ 4 + 8 * q ^ 6 := by
        rw [hm_eq]; exact a_two_mul_sq hq3 hdivs
      have hlo : m ^ 3 + m + 1 < a m := by
        rw [hval, hm_eq]
        have h1 : (2 * q ^ 2) ^ 3 + 2 * q ^ 2 + 1 = 8 * q ^ 6 + 2 * q ^ 2 + 1 := by ring
        have hq4 : 0 < 4 * q ^ 4 := by positivity
        linarith
      have hhi : a m < (m + 1) ^ 3 + (m + 1) + 1 := by
        rw [hval, hm_eq]
        have h1 : (2 * q ^ 2 + 1) ^ 3 + (2 * q ^ 2 + 1) + 1 = 8 * q ^ 6 + 12 * q ^ 4 + 8 * q ^ 2 + 3 := by ring
        have hq2 : 2 * q < 4 * q ^ 2 := by
          have : 2 < 4 * q := by omega
          nlinarith
        have hq4 : 4 * q ^ 4 ≤ 12 * q ^ 4 := by
          have : 0 ≤ q ^ 4 := Nat.zero_le _
          linarith
        linarith
      exact between_cubes_ne hlo hhi heq
    · -- k = 2, r.divisors.card = 2
      have hrc : r.divisors.card = 2 := by
        rw [hk2] at hcards; omega
      have hrp : r.Prime := prime_of_card_divisors_eq_two hrc
      have hr3 : 3 ≤ r := by
        have := hrp.two_le
        have : r ≠ 2 := fun h => hnot2 (h ▸ dvd_rfl)
        omega
      have hr5 : 5 ≤ r := by
        by_contra! hlt
        have hr_le : r = 3 := by omega
        have hm12 : m = 12 := by rw [← hqr, hk2, hr_le]; norm_num
        omega
      have hm_eq : m = 4 * r := by rw [← hqr, hk2]; ring
      have hdivs : (4 * r).divisors = {1, 2, 4, r, 2 * r, 4 * r} := by
        have hr_nz : 4 * r ≠ 0 := by omega
        have hs : ({1, 2, 4, r, 2 * r, 4 * r} : Finset ℕ) ⊆ (4 * r).divisors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h | h | h | h | h <;> rw [h]
          · exact Nat.mem_divisors.mpr ⟨one_dvd _, hr_nz⟩
          · exact Nat.mem_divisors.mpr ⟨⟨2 * r, by ring⟩, hr_nz⟩
          · exact Nat.mem_divisors.mpr ⟨⟨r, by ring⟩, hr_nz⟩
          · exact Nat.mem_divisors.mpr ⟨⟨4, by ring⟩, hr_nz⟩
          · exact Nat.mem_divisors.mpr ⟨⟨2, by ring⟩, hr_nz⟩
          · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hr_nz⟩
        have h1 : (1 : ℕ) ∉ ({2, 4, r, 2 * r, 4 * r} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have h2' : (2 : ℕ) ∉ ({4, r, 2 * r, 4 * r} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have h3 : (4 : ℕ) ∉ ({r, 2 * r, 4 * r} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have h4 : r ∉ ({2 * r, 4 * r} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have h5 : 2 * r ∉ ({4 * r} : Finset ℕ) := by
          simp only [Finset.mem_singleton]; omega
        have hc6 : ({1, 2, 4, r, 2 * r, 4 * r} : Finset ℕ).card = 6 := by
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2',
            Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
            Finset.card_insert_of_notMem h5, Finset.card_singleton]
        rw [hm_eq] at hcard
        exact (Finset.eq_of_subset_of_card_le hs (by omega)).symm
      have hval : a m = 1 + 2 + 8 + 8 * r + 16 * r ^ 2 + 64 * r ^ 3 := by
        rw [hm_eq]; exact a_four_mul hr5 hdivs
      have hlo : m ^ 3 + m + 1 < a m := by
        rw [hval, hm_eq]
        have h1 : (4 * r) ^ 3 + 4 * r + 1 = 64 * r ^ 3 + 4 * r + 1 := by ring
        have hr2 : 0 < 16 * r ^ 2 := by positivity
        linarith
      have hhi : a m < (m + 1) ^ 3 + (m + 1) + 1 := by
        rw [hval, hm_eq]
        have h1 : (4 * r + 1) ^ 3 + (4 * r + 1) + 1 = 64 * r ^ 3 + 48 * r ^ 2 + 16 * r + 3 := by ring
        have hr2 : 8 < 32 * r ^ 2 := by
          have : 1 < r ^ 2 := by nlinarith [hr5]
          linarith
        linarith
      exact between_cubes_ne hlo hhi heq
    · -- k = 5, r.divisors.card = 1
      have hrc : r.divisors.card = 1 := by
        rw [hk5] at hcards; omega
      have hr1 : r = 1 := by
        have h1 : 1 ∈ r.divisors := Nat.one_mem_divisors.mpr hr_pos.ne'
        have hrmem : r ∈ r.divisors := Nat.mem_divisors_self r hr_pos.ne'
        by_contra hne
        have hsub : ({1, r} : Finset ℕ) ⊆ r.divisors := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h1
          · rw [Finset.mem_singleton.mp hx]; exact hrmem
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hne]), Finset.card_singleton] at hc
        omega
      have hm32 : m = 32 := by rw [← hqr, hk5, hr1]; norm_num
      omega
  · exact odd_even_card_elim hm_odd (by rw [hcard]; exact ⟨3, rfl⟩) hp_odd heq

/-- Remaining odd indices in `OMA.R_oeis_a220848_R2.H1`: `7 ≤ m.divisors.card` and odd divisor count. -/
def H1 : Prop :=
  ∀ m : ℕ, 1024 < m → Odd m → 7 ≤ m.divisors.card → Odd m.divisors.card →
    let A := OMA.S_oeis_a220848.a m
    let p := Nat.nthRoot 3 A
    m < p ^ 2 → p.Prime → A ≠ 1 + p + p ^ 3

/-- Remaining even indices in `OMA.R_oeis_a220848_R2.H1`: `7 ≤ m.divisors.card` and not divisible by 12. -/
def H2 : Prop :=
  ∀ m : ℕ, 1024 < m → Even m → 7 ≤ m.divisors.card → ¬ 12 ∣ m →
    let A := OMA.S_oeis_a220848.a m
    let p := Nat.nthRoot 3 A
    m < p ^ 2 → p.Prime → A ≠ 1 + p + p ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a220848_R2.H1 := by
  intro hodd heven m hm
  dsimp only
  intro hlt hp heq
  have hp_odd : Odd (Nat.nthRoot 3 (a m)) := by
    rcases hp.eq_two_or_odd with hp2 | hp_mod
    · rw [hp2] at hlt; omega
    · exact Nat.odd_iff.mpr hp_mod
  by_cases hcard6 : m.divisors.card ≤ 6
  · interval_cases hc : m.divisors.card
    · exact card_le_three_elim hm (by omega) hlt hp heq
    · exact card_le_three_elim hm (by omega) hlt hp heq
    · exact card_le_three_elim hm (by omega) hlt hp heq
    · exact card_le_three_elim hm (by omega) hlt hp heq
    · exact card_four_elim hm hc hp_odd heq
    · exact card_five_elim hm hc hp_odd heq
    · exact card_six_elim hm hc hp_odd heq
  · have hc7 : 7 ≤ m.divisors.card := by omega
    rcases Nat.even_or_odd m with hm_even | hm_odd
    · by_cases h12 : 12 ∣ m
      · have h1 := twelve_dvd_mod_four (by omega) h12
        have h2 := cube_poly_mod_four hp_odd
        rw [heq] at h1
        omega
      · exact heven m hm hm_even hc7 h12 hlt hp heq
    · rcases Nat.even_or_odd m.divisors.card with hce | hco
      · exact odd_even_card_elim hm_odd hce hp_odd heq
      · exact hodd m hm hm_odd hc7 hco hlt hp heq

end OMA.R_oeis_a220848_R2_H1_R1
