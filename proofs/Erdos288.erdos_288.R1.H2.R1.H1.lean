import OMAReductions.R_Erdos288_erdos_288_R1_H2_R1

open Finset

private lemma invNormTwo (n : ℕ) (hn : 0 < n) :
    padicNorm 2 (n : ℚ)⁻¹ = (2 : ℚ) ^ padicValNat 2 n := by
  rw [← one_div, padicNorm.div, padicNorm.one,
    padicNorm.eq_zpow_of_nonzero (by positivity : (n : ℚ) ≠ 0),
    padicValRat.of_nat, zpow_neg, zpow_natCast, one_div, inv_inv]
  norm_num

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R1_H2_R1.H1 := by
  intro a b q x ha hab hq hx
  obtain ⟨m, hm, hmax⟩ := (Icc a b).exists_max_image (padicValNat 2)
    ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩
  obtain ⟨ham, hmb⟩ := mem_Icc.mp hm
  let D := 2 ^ padicValNat 2 m
  have hd : 0 < D := by unfold D; positivity
  have outside (k : ℕ) : D * 2 * k < a ∨ b < D * 2 * k := by
    by_contra! h
    have ht := hmax _ (mem_Icc.mpr h)
    have he : 2 ^ (padicValNat 2 m + 1) ∣ D * 2 * k := by
      rw [pow_succ]
      exact dvd_mul_right _ _
    have := (padicValNat_dvd_iff_le (by omega : D * 2 * k ≠ 0)).mp he
    omega
  obtain ⟨j, hj⟩ : D ∣ m := pow_padicValNat_dvd
  have oddj : j = 2 * (j / 2) + 1 := by
    have h := outside (j / 2)
    rw [mul_assoc] at h
    by_contra hn
    rw [show 2 * (j / 2) = j by omega] at h
    omega
  have mid : m = D * 2 * (j / 2) + D := by
    calc
      m = D * (2 * (j / 2) + 1) := hj.trans (congrArg (D * ·) oddj)
      _ = _ := by ring
  have low := outside (j / 2)
  have high := outside (j / 2 + 1)
  rw [mul_add, mul_one] at high
  have len : b + 1 - a ≤ 2 * D := by omega
  have small : padicNorm 2 (∑ n ∈ (Icc a b).erase m, (n : ℚ)⁻¹) <
      (2 : ℚ) ^ padicValNat 2 m := by
    apply padicNorm.sum_lt' _ (by positivity)
    intro n hn
    obtain ⟨hne, hn'⟩ := mem_erase.mp hn
    obtain ⟨han, hnb⟩ := mem_Icc.mp hn'
    rw [invNormTwo n (by omega)]
    apply pow_lt_pow_right₀ (by norm_num)
    by_contra! h
    obtain ⟨i, hi⟩ : D ∣ n := (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mpr h
    rcases lt_trichotomy i j with hlt | he | hgt
    · have := Nat.mul_le_mul_left D (show i + 1 ≤ j by omega)
      rw [mul_add, mul_one] at this
      omega
    · rw [he] at hi
      omega
    · have := Nat.mul_le_mul_left D (show j + 1 ≤ i by omega)
      rw [mul_add, mul_one] at this
      omega
  have normSum : padicNorm 2 (∑ n ∈ Icc a b, (n : ℚ)⁻¹) =
      (2 : ℚ) ^ padicValNat 2 m := by
    rw [← sum_erase_add _ _ hm]
    have e := invNormTwo m (by omega)
    rw [← e] at small ⊢
    rw [padicNorm.add_eq_max_of_ne small.ne, max_eq_right small.le]
  have bound := padicNorm.of_nat (p := 2) x
  rw [← hx, padicNorm.mul, normSum, padicNorm.eq_zpow_of_nonzero
    (by positivity : (q : ℚ) ≠ 0), padicValRat.of_nat, zpow_neg, zpow_natCast] at bound
  norm_num at bound
  have le : (2 : ℚ) ^ padicValNat 2 m ≤ 2 ^ padicValNat 2 q := by
    simpa using (inv_mul_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ padicValNat 2 q)).mp bound
  have hD : D ≤ 2 ^ padicValNat 2 q := by unfold D; exact_mod_cast le
  exact len.trans (Nat.mul_le_mul_left 2 (hD.trans (Nat.le_of_dvd hq pow_padicValNat_dvd)))
