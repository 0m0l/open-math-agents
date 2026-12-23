import OMAReductions.R_mse_3206134_R2_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R2_H1_R2_H2

open Finset OMA.S_mse_3206134 OMA.R_mse_3206134_R2_H1_R2

private theorem five_at_center {n a d : ℕ} (hn : 6 ≤ n)
    (center : (2 * a + (n - 1) * d) % 5 = 0) : 5 ∣ (∏ i ∈ range n, (a + i * d)) := by
  have check : ∀ u v w : Fin 5, (2 * u.val + w.val * v.val) % 5 = 0 →
      ∃ i : Fin 5, (u.val + i.val * v.val) % 5 = 0 := by decide +kernel
  let u : Fin 5 := ⟨a % 5, Nat.mod_lt _ (by decide)⟩
  let v : Fin 5 := ⟨d % 5, Nat.mod_lt _ (by decide)⟩
  let w : Fin 5 := ⟨(n - 1) % 5, Nat.mod_lt _ (by decide)⟩
  have hc := ((Nat.mod_modEq a 5).mul_left 2).add
    ((Nat.mod_modEq (n - 1) 5).mul (Nat.mod_modEq d 5))
  have hc' : (2 * u.val + w.val * v.val) % 5 = (2 * a + (n - 1) * d) % 5 := hc
  obtain ⟨i, hi⟩ := check u v w (hc'.trans center)
  have hterm : 5 ∣ a + i.val * d := by
    apply Nat.dvd_of_mod_eq_zero
    have congruent : (u.val + i.val * v.val) % 5 = (a + i.val * d) % 5 :=
      (Nat.mod_modEq a 5).add ((Nat.mod_modEq d 5).mul_left i.val)
    exact congruent.symm.trans hi
  exact hterm.trans (Finset.dvd_prod_of_mem _ (mem_range.mpr (by have := i.isLt; omega)))

private theorem center_size {n a d : ℕ} (hn : 6 ≤ n) (hd : 0 < d)
    (narrow : ((n - 1) * d - 1) ^ 2 < 4 * a) :
    5 * n ≤ 2 * (2 * a + (n - 1) * d) := by
  let span := (n - 1) * d
  have spanGe : n - 1 ≤ span := by
    simpa [span] using Nat.mul_le_mul_left (n - 1) hd
  change (span - 1) ^ 2 < 4 * a at narrow
  change 5 * n ≤ 2 * (2 * a + span)
  by_cases h : span = 5
  · rw [h] at narrow ⊢
    norm_num at narrow
    omega
  · have hs : 6 ≤ span := by omega
    have square := Nat.mul_le_mul_right span hs
    have expand : (span - 1) ^ 2 + 2 * span = span * span + 1 := by
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show 1 ≤ span by omega)
      rw [hb, Nat.add_comm 1 b, Nat.add_sub_cancel]
      ring
    omega

private theorem three_fifths {n c : ℕ} (hn : 0 < n) (hc : 0 < c) (size : 5 * n ≤ 2 * c) :
    3 * c ^ n ≤ 5 * (c - 1) ^ n := by
  have size' : (5 : ℤ) * n ≤ 2 * c := by exact_mod_cast size
  have cPos : (0 : ℤ) < c := by exact_mod_cast hc
  have bern := pow_add_mul_le_add_pow (a := (c : ℤ)) (b := -1)
    cPos.le (by omega) n
  have scale := mul_le_mul_of_nonneg_right size' (pow_nonneg cPos.le (n - 1))
  have expand : (c : ℤ) * (c : ℤ) ^ (n - 1) = (c : ℤ) ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [mul_assoc 2, expand] at scale
  rw [← sub_eq_add_neg] at bern
  have bound : (3 : ℤ) * (c : ℤ) ^ n ≤ 5 * ((c : ℤ) - 1) ^ n := by
    linarith only [bern, scale]
  have cast : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by
    exact_mod_cast Nat.cast_sub (show 1 ≤ c by omega) (R := ℤ)
  rw [← cast] at bound
  exact_mod_cast bound

private theorem reverse_unit (p : ℕ) : Nat.ofDigits 10 (Nat.digitsAppend 10 1 (p % 10 ^ 1)).reverse = p % 10 := by
  have h : p % 10 < 10 := Nat.mod_lt _ (by decide)
  have repr :
      Nat.digitsAppend 10 1 (Nat.ofDigits 10 [p % 10]) = [p % 10] :=
    (Nat.setInvOn_digitsAppend_ofDigits (by decide) 1).1 ⟨rfl, by simpa using h⟩
  rw [Nat.ofDigits_singleton] at repr
  rw [pow_one, repr, List.reverse_singleton, Nat.ofDigits_singleton]

theorem result : H2 := by
  intro n a d e hn ha hd narrow center pal
  let c := 2 * a + (n - 1) * d
  let p := (∏ i ∈ range n, (a + i * d))
  change c = 2 * 10 ^ e at center
  have size : 5 * n ≤ 2 * c := center_size hn hd narrow
  have cPos : 0 < c := by omega
  have ePos : 0 < e := by
    by_contra! ez
    rw [Nat.eq_zero_of_le_zero ez, pow_zero, Nat.mul_one] at center
    omega
  have hnPos : 0 < n := by omega
  obtain ⟨lower, upper⟩ :=
    OMA.R_mse_3206134_R2.center_bracket n a d (by omega) ha hd narrow
  change (c - 1) ^ n < 2 ^ n * p at lower
  change 2 ^ n * p < c ^ n at upper
  have b := (three_fifths hnPos cPos size).trans_lt ((Nat.mul_lt_mul_left (by decide : 0 < 5)).mpr lower)
  have centerPow : c ^ n = 2 ^ n * 10 ^ (e * n) := by rw [center, mul_pow, ← pow_mul]
  rw [centerPow] at b upper
  have hi : p < 10 ^ (e * n) := Nat.lt_of_mul_lt_mul_left upper
  have lo : 3 * 10 ^ (e * n) < 5 * p := by
    rw [mul_left_comm 3, mul_left_comm 5] at b
    exact Nat.lt_of_mul_lt_mul_left b
  let j := e * n - 1
  have next : j + 1 = e * n := Nat.sub_add_cancel (Nat.mul_pos ePos hnPos)
  let place := 10 ^ j
  have power : 10 ^ (e * n) = 10 * place := by rw [← next, pow_succ']
  rw [power] at lo
  have lo' : 6 * place < p := by omega
  have digitsHi : (Nat.digits 10 p).length ≤ e * n :=
    (Nat.digits_length_le_iff (by decide) p).mpr hi
  have digitsLo : j < (Nat.digits 10 p).length :=
    (Nat.lt_digits_length_iff (by decide) p).mpr (by change place ≤ p; omega)
  have count : (Nat.digits 10 p).length = j + 1 := by omega
  have pPos : 0 < p := by omega
  have nonzero := nonzeroSuffix pPos pal
  have fiveC : c % 5 = 0 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ePos.ne'
    rw [center, pow_succ]
    omega
  have five := five_at_center hn fiveC
  have fiveUnits : (p % 10) % 5 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10)]
    exact Nat.mod_eq_zero_of_dvd five
  have units : p % 10 = 5 := by omega
  have mirrored := palindromePrefix pal (show 1 ≤ (Nat.digits 10 p).length by omega)
  rw [count, Nat.add_sub_cancel, reverse_unit, units] at mirrored
  change p / place = 5 at mirrored
  have below : p < 6 * place := by
    apply (Nat.div_lt_iff_lt_mul (by dsimp [place]; positivity)).mp
    omega
  omega

end OMA.P_mse_3206134_R2_H1_R2_H2

theorem OMA.solution : OMA.R_mse_3206134_R2_H1_R2.H2 :=
  OMA.P_mse_3206134_R2_H1_R2_H2.result
