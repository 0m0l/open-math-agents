import OMAReductions.R_mse_3206134_R2_H1_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R2_H1_R2_H3_R1_H1

open Finset OMA.S_mse_3206134 OMA.R_mse_3206134_R2_H1_R2_H3_R1

private def apProd (a d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => apProd a d n * (a + n * d)

private theorem apProd_eq_prod (a d n : ℕ) :
    apProd a d n = ∏ i ∈ range n, (a + i * d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prod_range_succ, ← ih]
    rfl

private def decDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, m + 1 => ((m + 1) % 10) :: decDigits fuel ((m + 1) / 10)

private theorem decDigits_eq_digits :
    ∀ (fuel m : ℕ), m < 10 ^ fuel → decDigits fuel m = Nat.digits 10 m
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp [decDigits]
  | fuel + 1, 0, _ => by
    simp [decDigits]
  | fuel + 1, m + 1, hm => by
    have hdiv : (m + 1) / 10 < 10 ^ fuel := by
      rw [pow_succ] at hm
      omega
    rw [decDigits, decDigits_eq_digits fuel ((m + 1) / 10) hdiv]
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < m + 1)]

private def checkOne (n a d : ℕ) : Bool :=
  if ((n - 1) * d - 1) ^ 2 < 4 * a then
    let p := apProd a d n
    if 10 ^ 18 ≤ p then true
    else if p % 10 = 0 then true
    else if p % 11 ≠ 0 then true
    else !(decide ((decDigits 18 p).reverse = decDigits 18 p))
  else true

private theorem checkOne_sound {n a d : ℕ} (hchk : checkOne n a d = true)
    (hnarrow : ((n - 1) * d - 1) ^ 2 < 4 * a) (hlt18 : apProd a d n < 10 ^ 18)
    (h10 : apProd a d n % 10 ≠ 0) (h11 : apProd a d n % 11 = 0) :
    ¬ IsPalindrome (apProd a d n) := by
  unfold checkOne at hchk
  dsimp only at hchk
  rw [if_pos hnarrow, if_neg (by omega), if_neg h10, if_neg (by omega)] at hchk
  have hpal_bool : decide ((decDigits 18 (apProd a d n)).reverse = decDigits 18 (apProd a d n)) = false := by
    cases h : decide ((decDigits 18 (apProd a d n)).reverse = decDigits 18 (apProd a d n)) <;> simp_all
  rw [decDigits_eq_digits 18 _ hlt18] at hpal_bool
  intro hpal
  unfold IsPalindrome at hpal
  simp [hpal] at hpal_bool

private def checkARange (n d startA count : ℕ) : Bool :=
  (List.range count).all fun j => checkOne n (startA + j) d

private def checkADRange (n startA countA maxD : ℕ) : Bool :=
  (List.range maxD).all fun j => checkARange n (j + 1) startA countA

private theorem checkADRange_sound {n startA countA maxD a d : ℕ}
    (hchk : checkADRange n startA countA maxD = true)
    (hd1 : 1 ≤ d) (hdmax : d ≤ maxD) (ha1 : startA ≤ a) (ha2 : a < startA + countA)
    (hnarrow : ((n - 1) * d - 1) ^ 2 < 4 * a) (hlt18 : apProd a d n < 10 ^ 18)
    (h10 : apProd a d n % 10 ≠ 0) (h11 : apProd a d n % 11 = 0) :
    ¬ IsPalindrome (apProd a d n) := by
  unfold checkADRange at hchk
  rw [List.all_eq_true] at hchk
  have hAR := hchk (d - 1) (List.mem_range.mpr (by omega))
  unfold checkARange at hAR
  rw [List.all_eq_true] at hAR
  have hOne := hAR (a - startA) (List.mem_range.mpr (by omega))
  rw [show (d - 1) + 1 = d by omega, show startA + (a - startA) = a by omega] at hOne
  exact checkOne_sound hOne hnarrow hlt18 h10 h11

private theorem chunk_6_1 : checkADRange 6 101 100 12 = true := by decide +kernel
private theorem chunk_6_2 : checkADRange 6 201 100 12 = true := by decide +kernel
private theorem chunk_6_3 : checkADRange 6 301 100 12 = true := by decide +kernel
private theorem chunk_6_4 : checkADRange 6 401 100 12 = true := by decide +kernel
private theorem chunk_6_5 : checkADRange 6 501 100 12 = true := by decide +kernel
private theorem chunk_6_6 : checkADRange 6 601 100 12 = true := by decide +kernel
private theorem chunk_6_7 : checkADRange 6 701 100 12 = true := by decide +kernel
private theorem chunk_6_8 : checkADRange 6 801 100 12 = true := by decide +kernel
private theorem chunk_6_9 : checkADRange 6 901 100 12 = true := by decide +kernel
private theorem chunk_7_1 : checkADRange 7 101 100 6 = true := by decide +kernel
private theorem chunk_7_2 : checkADRange 7 201 100 6 = true := by decide +kernel
private theorem chunk_7_3 : checkADRange 7 301 75 6 = true := by decide +kernel
private theorem chunk_8_1 : checkADRange 8 101 80 3 = true := by decide +kernel

private theorem pow_le_prod {n a d : ℕ} : a ^ n ≤ ∏ i ∈ range n, (a + i * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, pow_succ]
    exact Nat.mul_le_mul ih (by omega)

private theorem prod_mono_len {m n a d : ℕ} (hmn : m ≤ n) (ha : 1 ≤ a) :
    ∏ i ∈ range m, (a + i * d) ≤ ∏ i ∈ range n, (a + i * d) := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [prod_range_succ]
    exact ih.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem result : OMA.R_mse_3206134_R2_H1_R2_H3_R1.H1 := by
  intro n a d k hn ha hd narrow hk hk9 hnotPow
  dsimp only
  intro hlo hhi h10 h11
  let p := ∏ i ∈ range n, (a + i * d)
  change p < 10 ^ (2 * k) at hhi
  change p % 10 ≠ 0 at h10
  change p % 11 = 0 at h11
  have hp18 : p < 10 ^ 18 := by
    have hpow : 10 ^ (2 * k) ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) (by omega)
    exact hhi.trans_le hpow
  have h101n : 101 ^ n ≤ p := by
    have h1 : 101 ^ n ≤ a ^ n := Nat.pow_le_pow_left (by omega) n
    exact h1.trans pow_le_prod
  have hn8 : n ≤ 8 := by
    by_contra! hn9
    have h101_9 : 101 ^ 9 ≤ 101 ^ n := Nat.pow_le_pow_right (by decide) hn9
    have hbig : (10 ^ 18 : ℕ) ≤ 101 ^ 9 := by decide
    omega
  have ha_pow : a ^ n < 10 ^ 18 := (pow_le_prod.trans_lt hp18)
  change (∏ i ∈ range n, (a + i * d)) < 10 ^ 18 at hp18
  change (∏ i ∈ range n, (a + i * d)) % 10 ≠ 0 at h10
  change (∏ i ∈ range n, (a + i * d)) % 11 = 0 at h11
  rw [← apProd_eq_prod] at hp18 h10 h11 ⊢
  have hn_cases : n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · have ha_lt : a < 1000 := by
      by_contra! ha_ge
      have hpow : 1000 ^ 6 ≤ a ^ 6 := Nat.pow_le_pow_left ha_ge 6
      have hbig : (10 ^ 18 : ℕ) ≤ 1000 ^ 6 := by decide
      omega
    have hd_le : d ≤ 12 := by
      by_contra! hd13
      have h1 : 64 ≤ 5 * d - 1 := by omega
      have hsq : 64 ^ 2 ≤ ((6 - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left h1 2
      omega
    rcases (by omega : a < 201 ∨ (201 ≤ a ∧ a < 301) ∨ (301 ≤ a ∧ a < 401) ∨
        (401 ≤ a ∧ a < 501) ∨ (501 ≤ a ∧ a < 601) ∨ (601 ≤ a ∧ a < 701) ∨
        (701 ≤ a ∧ a < 801) ∨ (801 ≤ a ∧ a < 901) ∨ 901 ≤ a) with
        h | h | h | h | h | h | h | h | h
    · exact checkADRange_sound chunk_6_1 hd hd_le (by omega) h narrow hp18 h10 h11
    · exact checkADRange_sound chunk_6_2 hd hd_le h.1 h.2 narrow hp18 h10 h11
    · exact checkADRange_sound chunk_6_3 hd hd_le h.1 h.2 narrow hp18 h10 h11
    · exact checkADRange_sound chunk_6_4 hd hd_le h.1 h.2 narrow hp18 h10 h11
    · exact checkADRange_sound chunk_6_5 hd hd_le h.1 h.2 narrow hp18 h10 h11
    · exact checkADRange_sound chunk_6_6 hd hd_le h.1 h.2 narrow hp18 h10 h11
    · exact checkADRange_sound chunk_6_7 hd hd_le h.1 h.2 narrow hp18 h10 h11
    · exact checkADRange_sound chunk_6_8 hd hd_le h.1 h.2 narrow hp18 h10 h11
    · exact checkADRange_sound chunk_6_9 hd hd_le h (by omega) narrow hp18 h10 h11
  · have ha_lt : a < 373 := by
      by_contra! ha_ge
      have hpow : 373 ^ 7 ≤ a ^ 7 := Nat.pow_le_pow_left ha_ge 7
      have hbig : (10 ^ 18 : ℕ) ≤ 373 ^ 7 := by decide
      omega
    have hd_le : d ≤ 6 := by
      by_contra! hd7
      have h1 : 41 ≤ 6 * d - 1 := by omega
      have hsq : 41 ^ 2 ≤ ((7 - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left h1 2
      omega
    rcases (by omega : a < 201 ∨ (201 ≤ a ∧ a < 301) ∨ 301 ≤ a) with h | h | h
    · exact checkADRange_sound chunk_7_1 hd hd_le (by omega) h narrow hp18 h10 h11
    · exact checkADRange_sound chunk_7_2 hd hd_le h.1 h.2 narrow hp18 h10 h11
    · exact checkADRange_sound chunk_7_3 hd hd_le h (by omega) narrow hp18 h10 h11
  · have ha_lt : a < 178 := by
      by_contra! ha_ge
      have hpow : 178 ^ 8 ≤ a ^ 8 := Nat.pow_le_pow_left ha_ge 8
      have hbig : (10 ^ 18 : ℕ) ≤ 178 ^ 8 := by decide
      omega
    have hd_le : d ≤ 3 := by
      by_contra! hd4
      have h1 : 27 ≤ 7 * d - 1 := by omega
      have hsq : 27 ^ 2 ≤ ((8 - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left h1 2
      omega
    exact checkADRange_sound chunk_8_1 hd hd_le (by omega) (by omega) narrow hp18 h10 h11

end OMA.P_mse_3206134_R2_H1_R2_H3_R1_H1

theorem OMA.solution : OMA.R_mse_3206134_R2_H1_R2_H3_R1.H1 :=
  OMA.P_mse_3206134_R2_H1_R2_H3_R1_H1.result
