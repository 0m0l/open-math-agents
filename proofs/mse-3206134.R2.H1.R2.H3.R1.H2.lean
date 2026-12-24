import OMAReductions.R_mse_3206134_R2_H1_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R2_H1_R2_H3_R1_H2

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
    if p % 10 = 0 then true
    else if p % 11 ≠ 0 then true
    else !(decide ((decDigits 46 p).reverse = decDigits 46 p))
  else true

private theorem checkOne_sound {n a d : ℕ} (hchk : checkOne n a d = true)
    (hnarrow : ((n - 1) * d - 1) ^ 2 < 4 * a) (hlt46 : apProd a d n < 10 ^ 46)
    (h10 : apProd a d n % 10 ≠ 0) (h11 : apProd a d n % 11 = 0) :
    ¬ IsPalindrome (apProd a d n) := by
  unfold checkOne at hchk
  dsimp only at hchk
  rw [if_pos hnarrow, if_neg h10, if_neg (by omega)] at hchk
  have hpal_bool : decide ((decDigits 46 (apProd a d n)).reverse = decDigits 46 (apProd a d n)) = false := by
    cases h : decide ((decDigits 46 (apProd a d n)).reverse = decDigits 46 (apProd a d n)) <;> simp_all
  rw [decDigits_eq_digits 46 _ hlt46] at hpal_bool
  intro hpal
  unfold IsPalindrome at hpal
  simp [hpal] at hpal_bool

private def checkARange (n d startA count : ℕ) : Bool :=
  (List.range count).all fun j => checkOne n (startA + j) d

private def checkADRange (n startA countA minD countD : ℕ) : Bool :=
  (List.range countD).all fun j => checkARange n (minD + j) startA countA

private theorem checkADRange_sound {n startA countA minD countD a d : ℕ}
    (hchk : checkADRange n startA countA minD countD = true)
    (hd1 : minD ≤ d) (hdmax : d < minD + countD) (ha1 : startA ≤ a) (ha2 : a < startA + countA)
    (hnarrow : ((n - 1) * d - 1) ^ 2 < 4 * a) (hlt46 : apProd a d n < 10 ^ 46)
    (h10 : apProd a d n % 10 ≠ 0) (h11 : apProd a d n % 11 = 0) :
    ¬ IsPalindrome (apProd a d n) := by
  unfold checkADRange at hchk
  rw [List.all_eq_true] at hchk
  have hAR := hchk (d - minD) (List.mem_range.mpr (by omega))
  unfold checkARange at hAR
  rw [List.all_eq_true] at hAR
  have hOne := hAR (a - startA) (List.mem_range.mpr (by omega))
  rw [show minD + (d - minD) = d by omega, show startA + (a - startA) = a by omega] at hOne
  exact checkOne_sound hOne hnarrow hlt46 h10 h11

private theorem chunk_6_1 : checkADRange 6 101 100 2 6 = true := by decide +kernel
private theorem chunk_6_2 : checkADRange 6 201 100 2 6 = true := by decide +kernel
private theorem chunk_7_1 : checkADRange 7 101 100 2 6 = true := by decide +kernel
private theorem chunk_7_2 : checkADRange 7 201 100 2 6 = true := by decide +kernel
private theorem chunk_8 : checkADRange 8 101 200 2 6 = true := by decide +kernel
private theorem chunk_9 : checkADRange 9 101 200 2 6 = true := by decide +kernel
private theorem chunk_10 : checkADRange 10 101 200 2 6 = true := by decide +kernel
private theorem chunk_11 : checkADRange 11 101 200 2 6 = true := by decide +kernel
private theorem chunk_12 : checkADRange 12 101 200 2 6 = true := by decide +kernel
private theorem chunk_13 : checkADRange 13 101 200 2 6 = true := by decide +kernel
private theorem chunk_14 : checkADRange 14 101 200 2 6 = true := by decide +kernel
private theorem chunk_15 : checkADRange 15 101 200 2 6 = true := by decide +kernel
private theorem chunk_16 : checkADRange 16 101 200 2 6 = true := by decide +kernel
private theorem chunk_17 : checkADRange 17 101 200 2 6 = true := by decide +kernel
private theorem chunk_18 : checkADRange 18 101 200 2 6 = true := by decide +kernel

private theorem mod_ten_zero_of_step_one {n a : ℕ} (hn : 6 ≤ n) :
    (∏ i ∈ range n, (a + i * 1)) % 10 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  have h2 : 2 ∣ ∏ i ∈ range n, (a + i * 1) := by
    by_cases ha2 : a % 2 = 0
    · have h0 : 2 ∣ a + 0 * 1 := by simpa using Nat.dvd_of_mod_eq_zero ha2
      exact h0.trans (dvd_prod_of_mem _ (mem_range.mpr (by omega)))
    · have h1 : 2 ∣ a + 1 * 1 := by
        apply Nat.dvd_of_mod_eq_zero
        omega
      exact h1.trans (dvd_prod_of_mem _ (mem_range.mpr (by omega)))
  have h5 : 5 ∣ ∏ i ∈ range n, (a + i * 1) := by
    have small : ∀ u : Fin 5, ∃ i : Fin 5, (u.val + i.val) % 5 = 0 := by decide
    obtain ⟨i, hi⟩ := small ⟨a % 5, Nat.mod_lt _ (by decide)⟩
    have hr : a % 5 + i.val ≡ a + i.val * 1 [MOD 5] := by
      simpa using (Nat.mod_modEq a 5).add_right i.val
    unfold Nat.ModEq at hr
    have hd : 5 ∣ a + i.val * 1 := Nat.dvd_of_mod_eq_zero (hr.symm.trans hi)
    exact hd.trans (dvd_prod_of_mem _ (mem_range.mpr (by have := i.isLt; omega)))
  exact (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5

private theorem prod_lt_pow46 {n a d : ℕ} (ha : a ≤ 300) (hspan : (n - 1) * d ≤ 35)
    (hn : n ≤ 18) : (∏ i ∈ range n, (a + i * d)) < 10 ^ 46 := by
  have hle : (∏ i ∈ range n, (a + i * d)) ≤ ∏ _i ∈ range n, (335 : ℕ) := by
    refine prod_le_prod' fun i hi => ?_
    have hi_lt : i < n := mem_range.mp hi
    have hmul : i * d ≤ (n - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  rw [prod_const, card_range] at hle
  have hpow : 335 ^ n ≤ 335 ^ 18 := Nat.pow_le_pow_right (by decide) hn
  have hbig : 335 ^ 18 < 10 ^ 46 := by decide
  omega

theorem result : OMA.R_mse_3206134_R2_H1_R2_H3_R1.H2 := by
  intro n a d k hn ha ha300 hd narrow hk10 hnotPow
  dsimp only
  intro hlo hhi h10 h11
  change (∏ i ∈ range n, (a + i * d)) % 10 ≠ 0 at h10
  change (∏ i ∈ range n, (a + i * d)) % 11 = 0 at h11
  have hd2 : 2 ≤ d := by
    by_contra! hd_lt
    have hd1 : d = 1 := by omega
    subst hd1
    exact h10 (mod_ten_zero_of_step_one hn)
  have hspan : (n - 1) * d ≤ 35 := by
    by_contra! hbig
    have h1 : 35 ≤ (n - 1) * d - 1 := by omega
    have hsq : 35 ^ 2 ≤ ((n - 1) * d - 1) ^ 2 := Nat.pow_le_pow_left h1 2
    omega
  have hn18 : n ≤ 18 := by
    have h2 : (n - 1) * 2 ≤ (n - 1) * d := Nat.mul_le_mul_left (n - 1) hd2
    omega
  have hd7 : d ≤ 7 := by
    have h5 : 5 * d ≤ (n - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hlt46 : apProd a d n < 10 ^ 46 := by
    rw [apProd_eq_prod]
    exact prod_lt_pow46 ha300 hspan hn18
  change ¬ IsPalindrome (∏ i ∈ range n, (a + i * d))
  rw [← apProd_eq_prod] at h10 h11 ⊢
  have hn_cases : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨
      n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (by omega : a < 201 ∨ 201 ≤ a) with ha1 | ha2
    · exact checkADRange_sound chunk_6_1 hd2 (by omega) (by omega) ha1 narrow hlt46 h10 h11
    · exact checkADRange_sound chunk_6_2 hd2 (by omega) ha2 (by omega) narrow hlt46 h10 h11
  · rcases (by omega : a < 201 ∨ 201 ≤ a) with ha1 | ha2
    · exact checkADRange_sound chunk_7_1 hd2 (by omega) (by omega) ha1 narrow hlt46 h10 h11
    · exact checkADRange_sound chunk_7_2 hd2 (by omega) ha2 (by omega) narrow hlt46 h10 h11
  · exact checkADRange_sound chunk_8 hd2 (by omega) (by omega) (by omega) narrow hlt46 h10 h11
  · exact checkADRange_sound chunk_9 hd2 (by omega) (by omega) (by omega) narrow hlt46 h10 h11
  · exact checkADRange_sound chunk_10 hd2 (by omega) (by omega) (by omega) narrow hlt46 h10 h11
  · exact checkADRange_sound chunk_11 hd2 (by omega) (by omega) (by omega) narrow hlt46 h10 h11
  · exact checkADRange_sound chunk_12 hd2 (by omega) (by omega) (by omega) narrow hlt46 h10 h11
  · exact checkADRange_sound chunk_13 hd2 (by omega) (by omega) (by omega) narrow hlt46 h10 h11
  · exact checkADRange_sound chunk_14 hd2 (by omega) (by omega) (by omega) narrow hlt46 h10 h11
  · exact checkADRange_sound chunk_15 hd2 (by omega) (by omega) (by omega) narrow hlt46 h10 h11
  · exact checkADRange_sound chunk_16 hd2 (by omega) (by omega) (by omega) narrow hlt46 h10 h11
  · exact checkADRange_sound chunk_17 hd2 (by omega) (by omega) (by omega) narrow hlt46 h10 h11
  · exact checkADRange_sound chunk_18 hd2 (by omega) (by omega) (by omega) narrow hlt46 h10 h11

end OMA.P_mse_3206134_R2_H1_R2_H3_R1_H2

theorem OMA.solution : OMA.R_mse_3206134_R2_H1_R2_H3_R1.H2 :=
  OMA.P_mse_3206134_R2_H1_R2_H3_R1_H2.result
