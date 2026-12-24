import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Four-prime-factor cofactors in `3 || b`: eliminating `73 ≤ p1 ≤ 101`, strengthening Euler exclusions, and splitting `[29, 71]`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1`:
1. Proves the universal Euler obstruction `¬ q ∣ σ(m^2)` for any prime `q > 3` with
   `(3 : ZMod q) ^ ((q - 1) / 2) ≠ 1`.
2. Completely eliminates `73 ≤ p1 ≤ 101` (`p1 ∈ {73, 79, 83, 89, 97, 101}`), tightening
   the smallest-prime bound to `p1 ≤ 71`.
3. When `p1 = 29`, eliminates all second prime factors `≤ 373` and bounds `p2 ≤ 1117`.
4. Splits the remaining cofactors into `H1` (`p1 = 29`, `379 ≤ q`), `H2` (`31 ≤ p1 ≤ 43`),
   and `H3` (`47 ≤ p1 ≤ 71`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma zmul_step {q a b c : ℕ} (h : (a * b) % q = c) :
    (a : ZMod q) * (b : ZMod q) = (c : ZMod q) := by
  calc ((a : ZMod q) * (b : ZMod q)) = (((a * b : ℕ) : ZMod q)) := by push_cast; rfl
    _ = (((((a * b) % q : ℕ) : ZMod q))) := (ZMod.natCast_mod (a * b) q).symm
    _ = (c : ZMod q) := by rw [h]

private lemma not_dvd_sigma_euler27 {m : ℕ} (q : ℕ) (hq : q.Prime) (_hq3 : 3 < q)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hbad : (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1) : ¬ q ∣ sigma 1 (m ^ 2) := by
  intro ⟨k, hk⟩
  have : Fact q.Prime := ⟨hq⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 27 * m ^ 2 = 1 + q * (26 * k) := by
    rw [hk] at heq hsig_ge
    zify [hm1, hsig_ge, h27m] at heq ⊢
    linarith only [heq]
  have hz' : 3 * (3 * (m : ZMod q)) ^ 2 = 1 := by
    have hz := congrArg (Nat.cast : ℕ → ZMod q) h27
    push_cast at hz
    simp only [ZMod.natCast_self, zero_mul, add_zero] at hz
    linear_combination hz
  have hne : (3 * (m : ZMod q)) ≠ 0 := by
    intro h0
    rw [h0] at hz'
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hz'
    exact zero_ne_one hz'
  have hflt : (3 * (m : ZMod q)) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hpow2 : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hpow := congrArg (fun x : ZMod q => x ^ ((q - 1) / 2)) hz'
  rw [mul_pow, ← pow_mul, hpow2, hflt, mul_one, one_pow] at hpow
  exact hbad hpow

private lemma euler_bad_101 : (3 : ZMod 101) ^ ((101 - 1) / 2) ≠ 1 := by
  have : NeZero 101 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 101) ^ 2 = (9 : ZMod 101) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 101 = 9)
  have p_4 : (3 : ZMod 101) ^ 4 = (81 : ZMod 101) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 101 = 81)
  have p_8 : (3 : ZMod 101) ^ 8 = (97 : ZMod 101) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 101 = 97)
  have p_16 : (3 : ZMod 101) ^ 16 = (16 : ZMod 101) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (97 * 97) % 101 = 16)
  have p_32 : (3 : ZMod 101) ^ 32 = (54 : ZMod 101) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (16 * 16) % 101 = 54)
  have hval : (3 : ZMod 101) ^ ((101 - 1) / 2) = (100 : ZMod 101) := by
    rw [show (101 - 1) / 2 = 2 + 16 + 32 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_16]
    rw [p_32]
    rw [show (9 : ZMod 101) * (16 : ZMod 101) = (43 : ZMod 101) from zmul_step (by norm_num : (9 * 16) % 101 = 43)]
    rw [show (43 : ZMod 101) * (54 : ZMod 101) = (100 : ZMod 101) from zmul_step (by norm_num : (43 * 54) % 101 = 100)]
  intro h; rw [hval] at h
  change ((100 : ℕ) : ZMod 101) = ((1 : ℕ) : ZMod 101) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_113 : (3 : ZMod 113) ^ ((113 - 1) / 2) ≠ 1 := by
  have : NeZero 113 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 113) ^ 2 = (9 : ZMod 113) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 113 = 9)
  have p_4 : (3 : ZMod 113) ^ 4 = (81 : ZMod 113) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 113 = 81)
  have p_8 : (3 : ZMod 113) ^ 8 = (7 : ZMod 113) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 113 = 7)
  have p_16 : (3 : ZMod 113) ^ 16 = (49 : ZMod 113) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (7 * 7) % 113 = 49)
  have p_32 : (3 : ZMod 113) ^ 32 = (28 : ZMod 113) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (49 * 49) % 113 = 28)
  have hval : (3 : ZMod 113) ^ ((113 - 1) / 2) = (112 : ZMod 113) := by
    rw [show (113 - 1) / 2 = 8 + 16 + 32 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [show (7 : ZMod 113) * (49 : ZMod 113) = (4 : ZMod 113) from zmul_step (by norm_num : (7 * 49) % 113 = 4)]
    rw [show (4 : ZMod 113) * (28 : ZMod 113) = (112 : ZMod 113) from zmul_step (by norm_num : (4 * 28) % 113 = 112)]
  intro h; rw [hval] at h
  change ((112 : ℕ) : ZMod 113) = ((1 : ℕ) : ZMod 113) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_211 : (3 : ZMod 211) ^ ((211 - 1) / 2) ≠ 1 := by
  have : NeZero 211 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 211) ^ 2 = (9 : ZMod 211) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 211 = 9)
  have p_4 : (3 : ZMod 211) ^ 4 = (81 : ZMod 211) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 211 = 81)
  have p_8 : (3 : ZMod 211) ^ 8 = (20 : ZMod 211) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 211 = 20)
  have p_16 : (3 : ZMod 211) ^ 16 = (189 : ZMod 211) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (20 * 20) % 211 = 189)
  have p_32 : (3 : ZMod 211) ^ 32 = (62 : ZMod 211) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (189 * 189) % 211 = 62)
  have p_64 : (3 : ZMod 211) ^ 64 = (46 : ZMod 211) := by
    rw [show 64 = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by norm_num : (62 * 62) % 211 = 46)
  have hval : (3 : ZMod 211) ^ ((211 - 1) / 2) = (210 : ZMod 211) := by
    rw [show (211 - 1) / 2 = 1 + 8 + 32 + 64 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_8]
    rw [p_32]
    rw [p_64]
    rw [show (3 : ZMod 211) * (20 : ZMod 211) = (60 : ZMod 211) from zmul_step (by norm_num : (3 * 20) % 211 = 60)]
    rw [show (60 : ZMod 211) * (62 : ZMod 211) = (133 : ZMod 211) from zmul_step (by norm_num : (60 * 62) % 211 = 133)]
    rw [show (133 : ZMod 211) * (46 : ZMod 211) = (210 : ZMod 211) from zmul_step (by norm_num : (133 * 46) % 211 = 210)]
  intro h; rw [hval] at h
  change ((210 : ℕ) : ZMod 211) = ((1 : ℕ) : ZMod 211) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_691 : (3 : ZMod 691) ^ ((691 - 1) / 2) ≠ 1 := by
  have : NeZero 691 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 691) ^ 2 = (9 : ZMod 691) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 691 = 9)
  have p_4 : (3 : ZMod 691) ^ 4 = (81 : ZMod 691) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 691 = 81)
  have p_8 : (3 : ZMod 691) ^ 8 = (342 : ZMod 691) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 691 = 342)
  have p_16 : (3 : ZMod 691) ^ 16 = (185 : ZMod 691) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (342 * 342) % 691 = 185)
  have p_32 : (3 : ZMod 691) ^ 32 = (366 : ZMod 691) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (185 * 185) % 691 = 366)
  have p_64 : (3 : ZMod 691) ^ 64 = (593 : ZMod 691) := by
    rw [show 64 = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by norm_num : (366 * 366) % 691 = 593)
  have p_128 : (3 : ZMod 691) ^ 128 = (621 : ZMod 691) := by
    rw [show 128 = 64 + 64 by rfl, pow_add, p_64]
    exact zmul_step (by norm_num : (593 * 593) % 691 = 621)
  have p_256 : (3 : ZMod 691) ^ 256 = (63 : ZMod 691) := by
    rw [show 256 = 128 + 128 by rfl, pow_add, p_128]
    exact zmul_step (by norm_num : (621 * 621) % 691 = 63)
  have hval : (3 : ZMod 691) ^ ((691 - 1) / 2) = (690 : ZMod 691) := by
    rw [show (691 - 1) / 2 = 1 + 8 + 16 + 64 + 256 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_8]
    rw [p_16]
    rw [p_64]
    rw [p_256]
    rw [show (3 : ZMod 691) * (342 : ZMod 691) = (335 : ZMod 691) from zmul_step (by norm_num : (3 * 342) % 691 = 335)]
    rw [show (335 : ZMod 691) * (185 : ZMod 691) = (476 : ZMod 691) from zmul_step (by norm_num : (335 * 185) % 691 = 476)]
    rw [show (476 : ZMod 691) * (593 : ZMod 691) = (340 : ZMod 691) from zmul_step (by norm_num : (476 * 593) % 691 = 340)]
    rw [show (340 : ZMod 691) * (63 : ZMod 691) = (690 : ZMod 691) from zmul_step (by norm_num : (340 * 63) % 691 = 690)]
  intro h; rw [hval] at h
  change ((690 : ℕ) : ZMod 691) = ((1 : ℕ) : ZMod 691) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_991 : (3 : ZMod 991) ^ ((991 - 1) / 2) ≠ 1 := by
  have : NeZero 991 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 991) ^ 2 = (9 : ZMod 991) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 991 = 9)
  have p_4 : (3 : ZMod 991) ^ 4 = (81 : ZMod 991) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 991 = 81)
  have p_8 : (3 : ZMod 991) ^ 8 = (615 : ZMod 991) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 991 = 615)
  have p_16 : (3 : ZMod 991) ^ 16 = (654 : ZMod 991) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (615 * 615) % 991 = 654)
  have p_32 : (3 : ZMod 991) ^ 32 = (595 : ZMod 991) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (654 * 654) % 991 = 595)
  have p_64 : (3 : ZMod 991) ^ 64 = (238 : ZMod 991) := by
    rw [show 64 = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by norm_num : (595 * 595) % 991 = 238)
  have p_128 : (3 : ZMod 991) ^ 128 = (157 : ZMod 991) := by
    rw [show 128 = 64 + 64 by rfl, pow_add, p_64]
    exact zmul_step (by norm_num : (238 * 238) % 991 = 157)
  have p_256 : (3 : ZMod 991) ^ 256 = (865 : ZMod 991) := by
    rw [show 256 = 128 + 128 by rfl, pow_add, p_128]
    exact zmul_step (by norm_num : (157 * 157) % 991 = 865)
  have hval : (3 : ZMod 991) ^ ((991 - 1) / 2) = (990 : ZMod 991) := by
    rw [show (991 - 1) / 2 = 1 + 2 + 4 + 8 + 32 + 64 + 128 + 256 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_8]
    rw [p_32]
    rw [p_64]
    rw [p_128]
    rw [p_256]
    rw [show (3 : ZMod 991) * (9 : ZMod 991) = (27 : ZMod 991) from zmul_step (by norm_num : (3 * 9) % 991 = 27)]
    rw [show (27 : ZMod 991) * (81 : ZMod 991) = (205 : ZMod 991) from zmul_step (by norm_num : (27 * 81) % 991 = 205)]
    rw [show (205 : ZMod 991) * (615 : ZMod 991) = (218 : ZMod 991) from zmul_step (by norm_num : (205 * 615) % 991 = 218)]
    rw [show (218 : ZMod 991) * (595 : ZMod 991) = (880 : ZMod 991) from zmul_step (by norm_num : (218 * 595) % 991 = 880)]
    rw [show (880 : ZMod 991) * (238 : ZMod 991) = (339 : ZMod 991) from zmul_step (by norm_num : (880 * 238) % 991 = 339)]
    rw [show (339 : ZMod 991) * (157 : ZMod 991) = (700 : ZMod 991) from zmul_step (by norm_num : (339 * 157) % 991 = 700)]
    rw [show (700 : ZMod 991) * (865 : ZMod 991) = (990 : ZMod 991) from zmul_step (by norm_num : (700 * 865) % 991 = 990)]
  intro h; rw [hval] at h
  change ((990 : ℕ) : ZMod 991) = ((1 : ℕ) : ZMod 991) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_8011 : (3 : ZMod 8011) ^ ((8011 - 1) / 2) ≠ 1 := by
  have : NeZero 8011 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 8011) ^ 2 = (9 : ZMod 8011) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 8011 = 9)
  have p_4 : (3 : ZMod 8011) ^ 4 = (81 : ZMod 8011) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 8011 = 81)
  have p_8 : (3 : ZMod 8011) ^ 8 = (6561 : ZMod 8011) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 8011 = 6561)
  have p_16 : (3 : ZMod 8011) ^ 16 = (3618 : ZMod 8011) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (6561 * 6561) % 8011 = 3618)
  have p_32 : (3 : ZMod 8011) ^ 32 = (7961 : ZMod 8011) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (3618 * 3618) % 8011 = 7961)
  have p_64 : (3 : ZMod 8011) ^ 64 = (2500 : ZMod 8011) := by
    rw [show 64 = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by norm_num : (7961 * 7961) % 8011 = 2500)
  have p_128 : (3 : ZMod 8011) ^ 128 = (1420 : ZMod 8011) := by
    rw [show 128 = 64 + 64 by rfl, pow_add, p_64]
    exact zmul_step (by norm_num : (2500 * 2500) % 8011 = 1420)
  have p_256 : (3 : ZMod 8011) ^ 256 = (5639 : ZMod 8011) := by
    rw [show 256 = 128 + 128 by rfl, pow_add, p_128]
    exact zmul_step (by norm_num : (1420 * 1420) % 8011 = 5639)
  have p_512 : (3 : ZMod 8011) ^ 512 = (2662 : ZMod 8011) := by
    rw [show 512 = 256 + 256 by rfl, pow_add, p_256]
    exact zmul_step (by norm_num : (5639 * 5639) % 8011 = 2662)
  have p_1024 : (3 : ZMod 8011) ^ 1024 = (4520 : ZMod 8011) := by
    rw [show 1024 = 512 + 512 by rfl, pow_add, p_512]
    exact zmul_step (by norm_num : (2662 * 2662) % 8011 = 4520)
  have p_2048 : (3 : ZMod 8011) ^ 2048 = (2350 : ZMod 8011) := by
    rw [show 2048 = 1024 + 1024 by rfl, pow_add, p_1024]
    exact zmul_step (by norm_num : (4520 * 4520) % 8011 = 2350)
  have hval : (3 : ZMod 8011) ^ ((8011 - 1) / 2) = (8010 : ZMod 8011) := by
    rw [show (8011 - 1) / 2 = 1 + 4 + 32 + 128 + 256 + 512 + 1024 + 2048 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_4]
    rw [p_32]
    rw [p_128]
    rw [p_256]
    rw [p_512]
    rw [p_1024]
    rw [p_2048]
    rw [show (3 : ZMod 8011) * (81 : ZMod 8011) = (243 : ZMod 8011) from zmul_step (by norm_num : (3 * 81) % 8011 = 243)]
    rw [show (243 : ZMod 8011) * (7961 : ZMod 8011) = (3872 : ZMod 8011) from zmul_step (by norm_num : (243 * 7961) % 8011 = 3872)]
    rw [show (3872 : ZMod 8011) * (1420 : ZMod 8011) = (2694 : ZMod 8011) from zmul_step (by norm_num : (3872 * 1420) % 8011 = 2694)]
    rw [show (2694 : ZMod 8011) * (5639 : ZMod 8011) = (2610 : ZMod 8011) from zmul_step (by norm_num : (2694 * 5639) % 8011 = 2610)]
    rw [show (2610 : ZMod 8011) * (2662 : ZMod 8011) = (2283 : ZMod 8011) from zmul_step (by norm_num : (2610 * 2662) % 8011 = 2283)]
    rw [show (2283 : ZMod 8011) * (4520 : ZMod 8011) = (992 : ZMod 8011) from zmul_step (by norm_num : (2283 * 4520) % 8011 = 992)]
    rw [show (992 : ZMod 8011) * (2350 : ZMod 8011) = (8010 : ZMod 8011) from zmul_step (by norm_num : (992 * 2350) % 8011 = 8010)]
  intro h; rw [hval] at h
  change ((8010 : ℕ) : ZMod 8011) = ((1 : ℕ) : ZMod 8011) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_8933 : (3 : ZMod 8933) ^ ((8933 - 1) / 2) ≠ 1 := by
  have : NeZero 8933 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 8933) ^ 2 = (9 : ZMod 8933) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 8933 = 9)
  have p_4 : (3 : ZMod 8933) ^ 4 = (81 : ZMod 8933) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 8933 = 81)
  have p_8 : (3 : ZMod 8933) ^ 8 = (6561 : ZMod 8933) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 8933 = 6561)
  have p_16 : (3 : ZMod 8933) ^ 16 = (7527 : ZMod 8933) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (6561 * 6561) % 8933 = 7527)
  have p_32 : (3 : ZMod 8933) ^ 32 = (2643 : ZMod 8933) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (7527 * 7527) % 8933 = 2643)
  have p_64 : (3 : ZMod 8933) ^ 64 = (8776 : ZMod 8933) := by
    rw [show 64 = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by norm_num : (2643 * 2643) % 8933 = 8776)
  have p_128 : (3 : ZMod 8933) ^ 128 = (6783 : ZMod 8933) := by
    rw [show 128 = 64 + 64 by rfl, pow_add, p_64]
    exact zmul_step (by norm_num : (8776 * 8776) % 8933 = 6783)
  have p_256 : (3 : ZMod 8933) ^ 256 = (4139 : ZMod 8933) := by
    rw [show 256 = 128 + 128 by rfl, pow_add, p_128]
    exact zmul_step (by norm_num : (6783 * 6783) % 8933 = 4139)
  have p_512 : (3 : ZMod 8933) ^ 512 = (6760 : ZMod 8933) := by
    rw [show 512 = 256 + 256 by rfl, pow_add, p_256]
    exact zmul_step (by norm_num : (4139 * 4139) % 8933 = 6760)
  have p_1024 : (3 : ZMod 8933) ^ 1024 = (5305 : ZMod 8933) := by
    rw [show 1024 = 512 + 512 by rfl, pow_add, p_512]
    exact zmul_step (by norm_num : (6760 * 6760) % 8933 = 5305)
  have p_2048 : (3 : ZMod 8933) ^ 2048 = (4075 : ZMod 8933) := by
    rw [show 2048 = 1024 + 1024 by rfl, pow_add, p_1024]
    exact zmul_step (by norm_num : (5305 * 5305) % 8933 = 4075)
  have p_4096 : (3 : ZMod 8933) ^ 4096 = (8111 : ZMod 8933) := by
    rw [show 4096 = 2048 + 2048 by rfl, pow_add, p_2048]
    exact zmul_step (by norm_num : (4075 * 4075) % 8933 = 8111)
  have hval : (3 : ZMod 8933) ^ ((8933 - 1) / 2) = (8932 : ZMod 8933) := by
    rw [show (8933 - 1) / 2 = 2 + 16 + 32 + 64 + 256 + 4096 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_16]
    rw [p_32]
    rw [p_64]
    rw [p_256]
    rw [p_4096]
    rw [show (9 : ZMod 8933) * (7527 : ZMod 8933) = (5212 : ZMod 8933) from zmul_step (by norm_num : (9 * 7527) % 8933 = 5212)]
    rw [show (5212 : ZMod 8933) * (2643 : ZMod 8933) = (630 : ZMod 8933) from zmul_step (by norm_num : (5212 * 2643) % 8933 = 630)]
    rw [show (630 : ZMod 8933) * (8776 : ZMod 8933) = (8286 : ZMod 8933) from zmul_step (by norm_num : (630 * 8776) % 8933 = 8286)]
    rw [show (8286 : ZMod 8933) * (4139 : ZMod 8933) = (1967 : ZMod 8933) from zmul_step (by norm_num : (8286 * 4139) % 8933 = 1967)]
    rw [show (1967 : ZMod 8933) * (8111 : ZMod 8933) = (8932 : ZMod 8933) from zmul_step (by norm_num : (1967 * 8111) % 8933 = 8932)]
  intro h; rw [hval] at h
  change ((8932 : ℕ) : ZMod 8933) = ((1 : ℕ) : ZMod 8933) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_10303 : (3 : ZMod 10303) ^ ((10303 - 1) / 2) ≠ 1 := by
  have : NeZero 10303 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 10303) ^ 2 = (9 : ZMod 10303) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 10303 = 9)
  have p_4 : (3 : ZMod 10303) ^ 4 = (81 : ZMod 10303) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 10303 = 81)
  have p_8 : (3 : ZMod 10303) ^ 8 = (6561 : ZMod 10303) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 10303 = 6561)
  have p_16 : (3 : ZMod 10303) ^ 16 = (787 : ZMod 10303) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (6561 * 6561) % 10303 = 787)
  have p_32 : (3 : ZMod 10303) ^ 32 = (1189 : ZMod 10303) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (787 * 787) % 10303 = 1189)
  have p_64 : (3 : ZMod 10303) ^ 64 = (2210 : ZMod 10303) := by
    rw [show 64 = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by norm_num : (1189 * 1189) % 10303 = 2210)
  have p_128 : (3 : ZMod 10303) ^ 128 = (478 : ZMod 10303) := by
    rw [show 128 = 64 + 64 by rfl, pow_add, p_64]
    exact zmul_step (by norm_num : (2210 * 2210) % 10303 = 478)
  have p_256 : (3 : ZMod 10303) ^ 256 = (1818 : ZMod 10303) := by
    rw [show 256 = 128 + 128 by rfl, pow_add, p_128]
    exact zmul_step (by norm_num : (478 * 478) % 10303 = 1818)
  have p_512 : (3 : ZMod 10303) ^ 512 = (8164 : ZMod 10303) := by
    rw [show 512 = 256 + 256 by rfl, pow_add, p_256]
    exact zmul_step (by norm_num : (1818 * 1818) % 10303 = 8164)
  have p_1024 : (3 : ZMod 10303) ^ 1024 = (789 : ZMod 10303) := by
    rw [show 1024 = 512 + 512 by rfl, pow_add, p_512]
    exact zmul_step (by norm_num : (8164 * 8164) % 10303 = 789)
  have p_2048 : (3 : ZMod 10303) ^ 2048 = (4341 : ZMod 10303) := by
    rw [show 2048 = 1024 + 1024 by rfl, pow_add, p_1024]
    exact zmul_step (by norm_num : (789 * 789) % 10303 = 4341)
  have p_4096 : (3 : ZMod 10303) ^ 4096 = (94 : ZMod 10303) := by
    rw [show 4096 = 2048 + 2048 by rfl, pow_add, p_2048]
    exact zmul_step (by norm_num : (4341 * 4341) % 10303 = 94)
  have hval : (3 : ZMod 10303) ^ ((10303 - 1) / 2) = (10302 : ZMod 10303) := by
    rw [show (10303 - 1) / 2 = 1 + 2 + 4 + 8 + 16 + 1024 + 4096 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_8]
    rw [p_16]
    rw [p_1024]
    rw [p_4096]
    rw [show (3 : ZMod 10303) * (9 : ZMod 10303) = (27 : ZMod 10303) from zmul_step (by norm_num : (3 * 9) % 10303 = 27)]
    rw [show (27 : ZMod 10303) * (81 : ZMod 10303) = (2187 : ZMod 10303) from zmul_step (by norm_num : (27 * 81) % 10303 = 2187)]
    rw [show (2187 : ZMod 10303) * (6561 : ZMod 10303) = (7131 : ZMod 10303) from zmul_step (by norm_num : (2187 * 6561) % 10303 = 7131)]
    rw [show (7131 : ZMod 10303) * (787 : ZMod 10303) = (7265 : ZMod 10303) from zmul_step (by norm_num : (7131 * 787) % 10303 = 7265)]
    rw [show (7265 : ZMod 10303) * (789 : ZMod 10303) = (3617 : ZMod 10303) from zmul_step (by norm_num : (7265 * 789) % 10303 = 3617)]
    rw [show (3617 : ZMod 10303) * (94 : ZMod 10303) = (10302 : ZMod 10303) from zmul_step (by norm_num : (3617 * 94) % 10303 = 10302)]
  intro h; rw [hval] at h
  change ((10302 : ℕ) : ZMod 10303) = ((1 : ℕ) : ZMod 10303) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_30103 : (3 : ZMod 30103) ^ ((30103 - 1) / 2) ≠ 1 := by
  have : NeZero 30103 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 30103) ^ 2 = (9 : ZMod 30103) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 30103 = 9)
  have p_4 : (3 : ZMod 30103) ^ 4 = (81 : ZMod 30103) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 30103 = 81)
  have p_8 : (3 : ZMod 30103) ^ 8 = (6561 : ZMod 30103) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 30103 = 6561)
  have p_16 : (3 : ZMod 30103) ^ 16 = (29534 : ZMod 30103) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (6561 * 6561) % 30103 = 29534)
  have p_32 : (3 : ZMod 30103) ^ 32 = (22731 : ZMod 30103) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (29534 * 29534) % 30103 = 22731)
  have p_64 : (3 : ZMod 30103) ^ 64 = (10469 : ZMod 30103) := by
    rw [show 64 = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by norm_num : (22731 * 22731) % 30103 = 10469)
  have p_128 : (3 : ZMod 30103) ^ 128 = (25041 : ZMod 30103) := by
    rw [show 128 = 64 + 64 by rfl, pow_add, p_64]
    exact zmul_step (by norm_num : (10469 * 10469) % 30103 = 25041)
  have p_256 : (3 : ZMod 30103) ^ 256 = (6191 : ZMod 30103) := by
    rw [show 256 = 128 + 128 by rfl, pow_add, p_128]
    exact zmul_step (by norm_num : (25041 * 25041) % 30103 = 6191)
  have p_512 : (3 : ZMod 30103) ^ 512 = (7362 : ZMod 30103) := by
    rw [show 512 = 256 + 256 by rfl, pow_add, p_256]
    exact zmul_step (by norm_num : (6191 * 6191) % 30103 = 7362)
  have p_1024 : (3 : ZMod 30103) ^ 1024 = (13644 : ZMod 30103) := by
    rw [show 1024 = 512 + 512 by rfl, pow_add, p_512]
    exact zmul_step (by norm_num : (7362 * 7362) % 30103 = 13644)
  have p_2048 : (3 : ZMod 30103) ^ 2048 = (1784 : ZMod 30103) := by
    rw [show 2048 = 1024 + 1024 by rfl, pow_add, p_1024]
    exact zmul_step (by norm_num : (13644 * 13644) % 30103 = 1784)
  have p_4096 : (3 : ZMod 30103) ^ 4096 = (21841 : ZMod 30103) := by
    rw [show 4096 = 2048 + 2048 by rfl, pow_add, p_2048]
    exact zmul_step (by norm_num : (1784 * 1784) % 30103 = 21841)
  have p_8192 : (3 : ZMod 30103) ^ 8192 = (17143 : ZMod 30103) := by
    rw [show 8192 = 4096 + 4096 by rfl, pow_add, p_4096]
    exact zmul_step (by norm_num : (21841 * 21841) % 30103 = 17143)
  have hval : (3 : ZMod 30103) ^ ((30103 - 1) / 2) = (30102 : ZMod 30103) := by
    rw [show (30103 - 1) / 2 = 1 + 2 + 8 + 64 + 128 + 512 + 2048 + 4096 + 8192 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_8]
    rw [p_64]
    rw [p_128]
    rw [p_512]
    rw [p_2048]
    rw [p_4096]
    rw [p_8192]
    rw [show (3 : ZMod 30103) * (9 : ZMod 30103) = (27 : ZMod 30103) from zmul_step (by norm_num : (3 * 9) % 30103 = 27)]
    rw [show (27 : ZMod 30103) * (6561 : ZMod 30103) = (26632 : ZMod 30103) from zmul_step (by norm_num : (27 * 6561) % 30103 = 26632)]
    rw [show (26632 : ZMod 30103) * (10469 : ZMod 30103) = (26525 : ZMod 30103) from zmul_step (by norm_num : (26632 * 10469) % 30103 = 26525)]
    rw [show (26525 : ZMod 30103) * (25041 : ZMod 30103) = (19933 : ZMod 30103) from zmul_step (by norm_num : (26525 * 25041) % 30103 = 19933)]
    rw [show (19933 : ZMod 30103) * (7362 : ZMod 30103) = (24724 : ZMod 30103) from zmul_step (by norm_num : (19933 * 7362) % 30103 = 24724)]
    rw [show (24724 : ZMod 30103) * (1784 : ZMod 30103) = (6721 : ZMod 30103) from zmul_step (by norm_num : (24724 * 1784) % 30103 = 6721)]
    rw [show (6721 : ZMod 30103) * (21841 : ZMod 30103) = (11133 : ZMod 30103) from zmul_step (by norm_num : (6721 * 21841) % 30103 = 11133)]
    rw [show (11133 : ZMod 30103) * (17143 : ZMod 30103) = (30102 : ZMod 30103) from zmul_step (by norm_num : (11133 * 17143) % 30103 = 30102)]
  intro h; rw [hval] at h
  change ((30102 : ℕ) : ZMod 30103) = ((1 : ℕ) : ZMod 30103) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma dvd_sigma_of_factorization_eq {m p q k : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hfa : m.factorization p = k) (hq : q ∣ sigma 1 (p ^ (2 * k))) : q ∣ sigma 1 (m ^ 2) := by
  let r := m / p ^ k
  have hmr : m = p ^ k * r := by
    dsimp [r]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
  have hpnd : ¬ p ∣ r := by simpa [r, hfa] using Nat.not_dvd_ordCompl hp hm0
  have hcop2 : Nat.Coprime (p ^ (2 * k)) (r ^ 2) := by
    convert (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hmsq : m ^ 2 = p ^ (2 * k) * r ^ 2 := by rw [hmr]; ring
  rw [hmsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  exact dvd_mul_of_dvd_left hq _

private lemma sigma_p2e_lower {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
    (∑ i ∈ Finset.range (2 * k + 1), p ^ i) * p ^ (2 * e) ≤
      p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  let f : ℕ → ℕ := fun i => p ^ i
  have h2k : 2 * k ≤ 2 * e := by omega
  have hsplit : ∑ i ∈ Finset.range (2 * e + 1), f i =
      (∑ i ∈ Finset.range (2 * e - 2 * k), f i) +
      ∑ j ∈ Finset.range (2 * k + 1), f ((2 * e - 2 * k) + j) := by
    rw [← Finset.sum_range_add f (2 * e - 2 * k) (2 * k + 1),
      show (2 * e - 2 * k) + (2 * k + 1) = 2 * e + 1 by omega]
  change (∑ i ∈ Finset.range (2 * k + 1), f i) * p ^ (2 * e) ≤
    p ^ (2 * k) * ∑ i ∈ Finset.range (2 * e + 1), f i
  rw [hsplit, Finset.sum_mul, mul_add]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp [f]
  have hp1 : p ^ j * p ^ (2 * e) = p ^ (2 * k) * p ^ ((2 * e - 2 * k) + j) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  exact hp1.le

private lemma lo_mono {p e N : ℕ} (hp : p.Prime) (he1 : 1 ≤ e) (hpN : p ≤ N) :
    (N ^ 2 + N + 1) * p ^ (2 * e) ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_p2e_lower hp he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hpow : (1 + p + p ^ 2) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
    simpa [Nat.zero_add, pow_zero, pow_one, add_assoc] using h
  have hineq : (N ^ 2 + N + 1) * p ^ 2 ≤ N ^ 2 * (1 + p + p ^ 2) := by
    have a1 : N * p ^ 2 ≤ N ^ 2 * p := by
      calc N * p ^ 2 = (N * p) * p := by ring
        _ ≤ (N * N) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left N hpN)
        _ = N ^ 2 * p := by ring
    have a2 : p ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hpN 2
    linarith only [a1, a2]
  have hmul : (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2 ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by
    calc (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2
        = ((N ^ 2 + N + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (N ^ 2 * (1 + p + p ^ 2)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hineq
      _ = N ^ 2 * ((1 + p + p ^ 2) * p ^ (2 * e)) := by ring
      _ ≤ N ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ hpow
      _ = N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma geom_sum_step {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
    rw [pow_succ']; zify [hp]; ring

private lemma sigma_p2e_upper {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_step hp.one_le (2 * e + 1)
  rw [pow_succ'] at h
  omega

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_p2e_upper (e := e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma up_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

private lemma factor_m4 {m p1 p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 : p1 < p3 := h12.trans h23
  have h14 : p1 < p4 := h13.trans h34
  have h24 : p2 < p4 := h23.trans h34
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4)) :=
    Nat.Coprime.mul_right (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3)) (p4 ^ (2 * m.factorization p4)) :=
    hcop hp3 hp4 h34 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime c3]

private lemma prod_toFinset_of_nodup {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℕ) :
    ∏ x ∈ L.toFinset, f x = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simp [hnd.1]
    rw [List.toFinset_cons, Finset.prod_insert ha, ih hnd.2, List.map_cons, List.prod_cons]

private lemma omega4_decompose {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 4) :
    ∃ p1 p2 p3 p4 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) ∧
      (∏ p ∈ m.primeFactors, p) = p1 * p2 * p3 * p4 ∧
      (∏ p ∈ m.primeFactors, (p - 1)) = (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, t⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have ht : t = [] := by
      rw [hL] at hlen; simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst ht
    rw [hL] at hnd0 hsorted
    have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
    have hmem : ∀ q, q ∈ ({p1, p2, p3, p4} : Finset ℕ) ↔ q ∈ m.primeFactors := by
      intro q
      have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4] := by
        rw [← hL, Finset.mem_sort (r := (· ≤ ·))]
      rw [hs]; simp [Finset.mem_insert, eq_comm]
    have hpf_eq : m.primeFactors = ({p1, p2, p3, p4} : Finset ℕ) :=
      Finset.ext fun q => (hmem q).symm
    have hpr : ∀ q ∈ ({p1, p2, p3, p4} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
       Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
    have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp)
    have h3 := hpr p3 (by simp); have h4 := hpr p4 (by simp)
    have hto : ([p1, p2, p3, p4] : List ℕ).toFinset = m.primeFactors := by
      rw [← hL]; exact m.primeFactors.sort_toFinset (· ≤ ·)
    have hP := prod_toFinset_of_nodup hnd0 id; rw [hto] at hP
    have hQ := prod_toFinset_of_nodup hnd0 (fun q => q - 1); rw [hto] at hQ
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, id_eq] at hP hQ
    refine ⟨p1, p2, p3, p4, h12, h23, h34,
      h1.1, h2.1, h3.1, h4.1, h1.2, h2.2, h3.2, h4.2, hpf_eq, ?_, ?_⟩
    · rw [hP]; ring
    · rw [hQ]; ring

private lemma elim_lower27 {m N D : ℕ} (hD : 0 < D) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by
    zify [h27m] at h27 ⊢; linarith only [h27]
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_upper27 {m N D : ℕ} (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [h27]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma elim_upper_m4 {m p1 p2 p3 p4 q1 q2 q3 q4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hq1 : 1 < q1) (hq2 : 1 < q2) (hq3 : 1 < q3) (hq4 : 1 < q4)
    (hle1 : q1 ≤ p1) (hle2 : q2 ≤ p2) (hle3 : q3 ≤ p3) (hle4 : q4 ≤ p4)
    (hrat : 26 * (q1 * q2 * q3 * q4) < 27 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he1 : 1 ≤ m.factorization p1 := hm_ge hp1 (by rw [hpf]; simp)
  have he2 : 1 ≤ m.factorization p2 := hm_ge hp2 (by rw [hpf]; simp)
  have he3 : 1 ≤ m.factorization p3 := hm_ge hp3 (by rw [hpf]; simp)
  have he4 : 1 ≤ m.factorization p4 := hm_ge hp4 (by rw [hpf]; simp)
  have hu1 := up_mono (e := m.factorization p1) hp1 hq1 hle1
  have hu2 := up_mono (e := m.factorization p2) hp2 hq2 hle2
  have hu3 := up_mono (e := m.factorization p3) hp3 hq3 hle3
  have hu4 := up_mono (e := m.factorization p4) hp4 hq4 hle4
  have hU := up_step (up_step (up_step hu1 hu2) hu3) hu4
  rw [← hmsq, ← hs0] at hU
  have h1p : q1 - 1 < p1 ^ (2 * m.factorization p1) :=
    lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
      (le_trans hle1 (Nat.le_self_pow (by linarith only [he1]) p1))
  have h2p : q2 - 1 ≤ p2 ^ (2 * m.factorization p2) :=
    le_trans (Nat.sub_le q2 1) (le_trans hle2 (Nat.le_self_pow (by linarith only [he2]) p2))
  have h3p : q3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
    le_trans (Nat.sub_le q3 1) (le_trans hle3 (Nat.le_self_pow (by linarith only [he3]) p3))
  have h4p : q4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
    le_trans (Nat.sub_le q4 1) (le_trans hle4 (Nat.le_self_pow (by linarith only [he4]) p4))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _))
      h4p (pow_pos hp4.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private lemma close_lo3 {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hr_lo : 27 * (d1 * d2 * d3 * 1) ≤ 26 * (n1 * n2 * n3 * 1)) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hl4 : 1 * p4 ^ (2 * m.factorization p4) ≤ 1 * sigma 1 (p4 ^ (2 * m.factorization p4)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  have hL := lo_step (lo_step (lo_step hl1 hl2) hl3) hl4
  rw [← hmsq, ← hs0] at hL
  exact elim_lower27 (by positivity) heq hm0 hL hr_lo

private lemma close_mono4 {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 : ℕ}
    (Nlo Mup : ℕ)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hp1_1 : 1 < p1) (hp2_1 : 1 < p2) (hp3_1 : 1 < p3) (hM1 : 1 < Mup)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hr_lo : 27 * (d1 * d2 * d3 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * (Nlo ^ 2 + Nlo + 1)))
    (hr_up : 26 * (p1 * p2 * p3 * Mup) < 27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (Mup - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he4 : 1 ≤ m.factorization p4 := hm_ge hp4 (by rw [hpf]; simp)
  rcases hsplit with hlo | hup
  · have hl4 := lo_mono hp4 he4 hlo
    have hL := lo_step (lo_step (lo_step hl1 hl2) hl3) hl4
    rw [← hmsq, ← hs0] at hL
    have hNlo : 0 < Nlo := lt_of_lt_of_le hp4.pos hlo
    exact elim_lower27 (by positivity) heq hm0 hL hr_lo
  · exact elim_upper_m4 hm0 heq hp1 hp2 hp3 hp4 h12 h23 h34 hpf hp1_1 hp2_1 hp3_1 hM1
      le_rfl le_rfl le_rfl hup hr_up

private lemma odd_ge_of_gt {a b : ℕ} (h : a < b) (ha : a % 2 = 1) (hb : b % 2 = 1) : a + 2 ≤ b := by
  omega

private lemma odd_step {p q : ℕ} (hodd_p : p % 2 = 1) (hodd_q : q % 2 = 1) (hlt : p < q) :
    p + 2 ≤ q := by omega

private lemma gap_113_127 {q : ℕ} (hq : q.Prime) : q ≤ 113 ∨ 127 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_127_131 {q : ℕ} (hq : q.Prime) : q ≤ 127 ∨ 131 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_131_137 {q : ℕ} (hq : q.Prime) : q ≤ 131 ∨ 137 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_137_139 {q : ℕ} (hq : q.Prime) : q ≤ 137 ∨ 139 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_139_149 {q : ℕ} (hq : q.Prime) : q ≤ 139 ∨ 149 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_149_151 {q : ℕ} (hq : q.Prime) : q ≤ 149 ∨ 151 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_151_157 {q : ℕ} (hq : q.Prime) : q ≤ 151 ∨ 157 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_157_163 {q : ℕ} (hq : q.Prime) : q ≤ 157 ∨ 163 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_163_167 {q : ℕ} (hq : q.Prime) : q ≤ 163 ∨ 167 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_167_173 {q : ℕ} (hq : q.Prime) : q ≤ 167 ∨ 173 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_173_179 {q : ℕ} (hq : q.Prime) : q ≤ 173 ∨ 179 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_179_181 {q : ℕ} (hq : q.Prime) : q ≤ 179 ∨ 181 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_181_191 {q : ℕ} (hq : q.Prime) : q ≤ 181 ∨ 191 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_191_193 {q : ℕ} (hq : q.Prime) : q ≤ 191 ∨ 193 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_193_197 {q : ℕ} (hq : q.Prime) : q ≤ 193 ∨ 197 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_197_199 {q : ℕ} (hq : q.Prime) : q ≤ 197 ∨ 199 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_199_211 {q : ℕ} (hq : q.Prime) : q ≤ 199 ∨ 211 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_211_223 {q : ℕ} (hq : q.Prime) : q ≤ 211 ∨ 223 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_223_227 {q : ℕ} (hq : q.Prime) : q ≤ 223 ∨ 227 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_229_233 {q : ℕ} (hq : q.Prime) : q ≤ 229 ∨ 233 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_233_239 {q : ℕ} (hq : q.Prime) : q ≤ 233 ∨ 239 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_239_241 {q : ℕ} (hq : q.Prime) : q ≤ 239 ∨ 241 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_251_257 {q : ℕ} (hq : q.Prime) : q ≤ 251 ∨ 257 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_257_263 {q : ℕ} (hq : q.Prime) : q ≤ 257 ∨ 263 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_263_269 {q : ℕ} (hq : q.Prime) : q ≤ 263 ∨ 269 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_271_277 {q : ℕ} (hq : q.Prime) : q ≤ 271 ∨ 277 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_281_283 {q : ℕ} (hq : q.Prime) : q ≤ 281 ∨ 283 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_283_293 {q : ℕ} (hq : q.Prime) : q ≤ 283 ∨ 293 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_293_307 {q : ℕ} (hq : q.Prime) : q ≤ 293 ∨ 307 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_307_311 {q : ℕ} (hq : q.Prime) : q ≤ 307 ∨ 311 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_317_331 {q : ℕ} (hq : q.Prime) : q ≤ 317 ∨ 331 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_337_347 {q : ℕ} (hq : q.Prime) : q ≤ 337 ∨ 347 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_367_373 {q : ℕ} (hq : q.Prime) : q ≤ 367 ∨ 373 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_383_389 {q : ℕ} (hq : q.Prime) : q ≤ 383 ∨ 389 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_397_401 {q : ℕ} (hq : q.Prime) : q ≤ 397 ∨ 401 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_409_419 {q : ℕ} (hq : q.Prime) : q ≤ 409 ∨ 419 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_431_433 {q : ℕ} (hq : q.Prime) : q ≤ 431 ∨ 433 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_433_439 {q : ℕ} (hq : q.Prime) : q ≤ 433 ∨ 439 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_479_487 {q : ℕ} (hq : q.Prime) : q ≤ 479 ∨ 487 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_499_503 {q : ℕ} (hq : q.Prime) : q ≤ 499 ∨ 503 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_523_541 {q : ℕ} (hq : q.Prime) : q ≤ 523 ∨ 541 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_547_557 {q : ℕ} (hq : q.Prime) : q ≤ 547 ∨ 557 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_631_641 {q : ℕ} (hq : q.Prime) : q ≤ 631 ∨ 641 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_683_691 {q : ℕ} (hq : q.Prime) : q ≤ 683 ∨ 691 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_787_797 {q : ℕ} (hq : q.Prime) : q ≤ 787 ∨ 797 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1181_1187 {q : ℕ} (hq : q.Prime) : q ≤ 1181 ∨ 1187 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1901_1907 {q : ℕ} (hq : q.Prime) : q ≤ 1901 ∨ 1907 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma primes_103_103 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 103) (_hq : q.Prime) :
    q ∈ ({103} : Finset ℕ) := by
  rw [Nat.le_antisymm h2 h1]; simp

private lemma primes_105_109 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 109) (hq : q.Prime) :
    q ∈ ({107, 109} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_99_107 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 107) (hq : q.Prime) :
    q ∈ ({101, 103, 107} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_103_113 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_105_113 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_109_109 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 109) (_hq : q.Prime) :
    q ∈ ({109} : Finset ℕ) := by
  rw [Nat.le_antisymm h2 h1]; simp

private lemma primes_91_109 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 109) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_99_113 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_109_113 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_111_113 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_85_113 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_91_115 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 115) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_116_139 {q : ℕ} (h1 : 116 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_91_139 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  by_cases hm : q ≤ 115
  · have h := primes_91_115 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_116_139 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma primes_99_127 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 127) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113, 127} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_103_127 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 127) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113, 127} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_81_113 {q : ℕ} (h1 : 81 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({83, 89, 97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_85_118 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 118) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_119_151 {q : ℕ} (h1 : 119 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_85_151 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  by_cases hm : q ≤ 118
  · have h := primes_85_118 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_119_151 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_99_131 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 131) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_103_131 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 131) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_105_127 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 127) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_109_127 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 127) (hq : q.Prime) :
    q ∈ ({109, 113, 127} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_75_94 {q : ℕ} (h1 : 75 ≤ q) (h2 : q ≤ 94) (hq : q.Prime) :
    q ∈ ({79, 83, 89} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_95_113 {q : ℕ} (h1 : 95 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_75_113 {q : ℕ} (h1 : 75 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({79, 83, 89, 97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  by_cases hm : q ≤ 94
  · have h := primes_75_94 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp
  · have h := primes_95_113 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_81_104 {q : ℕ} (h1 : 81 ≤ q) (h2 : q ≤ 104) (hq : q.Prime) :
    q ∈ ({83, 89, 97, 101, 103} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_81_127 {q : ℕ} (h1 : 81 ≤ q) (h2 : q ≤ 127) (hq : q.Prime) :
    q ∈ ({83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) := by
  by_cases hm : q ≤ 104
  · have h := primes_81_104 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_105_127 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma primes_128_150 {q : ℕ} (h1 : 128 ≤ q) (h2 : q ≤ 150) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_151_173 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_128_173 {q : ℕ} (h1 : 128 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 150
  · have h := primes_128_150 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp
  · have h := primes_151_173 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_81_173 {q : ℕ} (h1 : 81 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 127
  · have h := primes_81_127 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_128_173 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_85_105 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 105) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_106_126 {q : ℕ} (h1 : 106 ≤ q) (h2 : q ≤ 126) (hq : q.Prime) :
    q ∈ ({107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_85_126 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 126) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  by_cases hm : q ≤ 105
  · have h := primes_85_105 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp
  · have h := primes_106_126 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp

private lemma primes_127_147 {q : ℕ} (h1 : 127 ≤ q) (h2 : q ≤ 147) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_148_167 {q : ℕ} (h1 : 148 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_127_167 {q : ℕ} (h1 : 127 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  by_cases hm : q ≤ 147
  · have h := primes_127_147 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp
  · have h := primes_148_167 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_85_167 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  by_cases hm : q ≤ 126
  · have h := primes_85_126 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_127_167 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_91_124 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 124) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_125_157 {q : ℕ} (h1 : 125 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_91_157 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 124
  · have h := primes_91_124 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_125_157 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_99_119 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 119) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_120_139 {q : ℕ} (h1 : 120 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_99_139 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  by_cases hm : q ≤ 119
  · have h := primes_99_119 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_120_139 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma primes_103_121 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 121) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_122_139 {q : ℕ} (h1 : 122 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_103_139 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  by_cases hm : q ≤ 121
  · have h := primes_103_121 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp
  · have h := primes_122_139 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma primes_105_139 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_109_131 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 131) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_111_131 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 131) (hq : q.Prime) :
    q ∈ ({113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_115_131 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 131) (hq : q.Prime) :
    q ∈ ({127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma lo_101_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 101 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1072135352107 * 101 ^ (2 * m.factorization 101) ≤ 1061520150601 * sigma 1 (101 ^ (2 * m.factorization 101)) := by
  have he1 : 1 ≤ m.factorization 101 := ((by norm_num : Nat.Prime 101).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 101 := by
    by_contra hlt
    have heqk : m.factorization 101 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 10303 ∣ sigma 1 (101 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 101), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 10303 (by norm_num) (by norm_num) euler_bad_10303 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 101 := by
    by_contra hlt
    have heqk : m.factorization 101 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (101 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 101), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5 (by norm_num) (by norm_num) (by have : NeZero 5 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 101) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_103_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 103 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    113654321 * 103 ^ (2 * m.factorization 103) ≤ 112550881 * sigma 1 (103 ^ (2 * m.factorization 103)) := by
  have he1 : 1 ≤ m.factorization 103 := ((by norm_num : Nat.Prime 103).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 103 := by
    by_contra hlt
    have heqk : m.factorization 103 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (103 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 103), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 103) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_107_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 107 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    198570938896210839157 * 107 ^ (2 * m.factorization 107) ≤ 196715135728956532249 * sigma 1 (107 ^ (2 * m.factorization 107)) := by
  have he1 : 1 ≤ m.factorization 107 := ((by norm_num : Nat.Prime 107).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 107 := by
    by_contra hlt
    have heqk : m.factorization 107 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (107 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) (by have : NeZero 7 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 107 := by
    by_contra hlt
    have heqk : m.factorization 107 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 211 ∣ sigma 1 (107 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 211 (by norm_num) (by norm_num) euler_bad_211 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 107 := by
    by_contra hlt
    have heqk : m.factorization 107 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (107 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) (by have : NeZero 29 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 107 := by
    by_contra hlt
    have heqk : m.factorization 107 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (107 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) (by have : NeZero 7 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 107) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_109_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 109 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109)) := by
  have he1 : 1 ≤ m.factorization 109 := ((by norm_num : Nat.Prime 109).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 109 := by
    by_contra hlt
    have heqk : m.factorization 109 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (109 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 109 := by
    by_contra hlt
    have heqk : m.factorization 109 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (109 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 31 (by norm_num) (by norm_num) (by have : NeZero 31 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 109 := by
    by_contra hlt
    have heqk : m.factorization 109 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 113 ∣ sigma 1 (109 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 113 (by norm_num) (by norm_num) euler_bad_113 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 109 := by
    by_contra hlt
    have heqk : m.factorization 109 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (109 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 109) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_97_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 97 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    74510562821675042987 * 97 ^ (2 * m.factorization 97) ≤ 73742412689492826049 * sigma 1 (97 ^ (2 * m.factorization 97)) := by
  have he1 : 1 ≤ m.factorization 97 := ((by norm_num : Nat.Prime 97).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 97 := by
    by_contra hlt
    have heqk : m.factorization 97 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (97 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 97 := by
    by_contra hlt
    have heqk : m.factorization 97 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (97 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 31 (by norm_num) (by norm_num) (by have : NeZero 31 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 97 := by
    by_contra hlt
    have heqk : m.factorization 97 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (97 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 43 (by norm_num) (by norm_num) (by have : NeZero 43 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 97 := by
    by_contra hlt
    have heqk : m.factorization 97 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (97 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 97) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_113_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 113 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    164503141 * 113 ^ (2 * m.factorization 113) ≤ 163047361 * sigma 1 (113 ^ (2 * m.factorization 113)) := by
  have he1 : 1 ≤ m.factorization 113 := ((by norm_num : Nat.Prime 113).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 113 := by
    by_contra hlt
    have heqk : m.factorization 113 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 991 ∣ sigma 1 (113 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 113), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 991 (by norm_num) (by norm_num) euler_bad_991 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 113) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_89_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 89 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    502628805631 * 89 ^ (2 * m.factorization 89) ≤ 496981290961 * sigma 1 (89 ^ (2 * m.factorization 89)) := by
  have he1 : 1 ≤ m.factorization 89 := ((by norm_num : Nat.Prime 89).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 89 := by
    by_contra hlt
    have heqk : m.factorization 89 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 8011 ∣ sigma 1 (89 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 89), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 8011 (by norm_num) (by norm_num) euler_bad_8011 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 89 := by
    by_contra hlt
    have heqk : m.factorization 89 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 691 ∣ sigma 1 (89 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 89), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 691 (by norm_num) (by norm_num) euler_bad_691 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 89) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_83_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 83 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    48037081 * 83 ^ (2 * m.factorization 83) ≤ 47458321 * sigma 1 (83 ^ (2 * m.factorization 83)) := by
  have he1 : 1 ≤ m.factorization 83 := ((by norm_num : Nat.Prime 83).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 83 := by
    by_contra hlt
    have heqk : m.factorization 83 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (83 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 83), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 19 (by norm_num) (by norm_num) (by have : NeZero 19 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 83) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_127_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 127 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    262209281 * 127 ^ (2 * m.factorization 127) ≤ 260144641 * sigma 1 (127 ^ (2 * m.factorization 127)) := by
  have he1 : 1 ≤ m.factorization 127 := ((by norm_num : Nat.Prime 127).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 127 := by
    by_contra hlt
    have heqk : m.factorization 127 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (127 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 127), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 127) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_131_1 {m : ℕ} (hm0 : m ≠ 0) (hd : 131 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    17293 * 131 ^ (2 * m.factorization 131) ≤ 17161 * sigma 1 (131 ^ (2 * m.factorization 131)) := by
  have he1 : 1 ≤ m.factorization 131 := ((by norm_num : Nat.Prime 131).dvd_iff_one_le_factorization hm0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 131) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_137_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 137 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    2346320474383711003267 * 137 ^ (2 * m.factorization 137) ≤ 2329194047563391944849 * sigma 1 (137 ^ (2 * m.factorization 137)) := by
  have he1 : 1 ≤ m.factorization 137 := ((by norm_num : Nat.Prime 137).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 137 := by
    by_contra hlt
    have heqk : m.factorization 137 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (137 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 137), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) (by have : NeZero 7 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 137 := by
    by_contra hlt
    have heqk : m.factorization 137 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 101 ∣ sigma 1 (137 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 137), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 101 (by norm_num) (by norm_num) euler_bad_101 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 137 := by
    by_contra hlt
    have heqk : m.factorization 137 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 8933 ∣ sigma 1 (137 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 137), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 8933 (by norm_num) (by norm_num) euler_bad_8933 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 137 := by
    by_contra hlt
    have heqk : m.factorization 137 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (137 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 137), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) (by have : NeZero 7 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 137) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_139_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 139 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    2711962727415758809301 * 139 ^ (2 * m.factorization 139) ≤ 2692452204196940400601 * sigma 1 (139 ^ (2 * m.factorization 139)) := by
  have he1 : 1 ≤ m.factorization 139 := ((by norm_num : Nat.Prime 139).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 139 := by
    by_contra hlt
    have heqk : m.factorization 139 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (139 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 139 := by
    by_contra hlt
    have heqk : m.factorization 139 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (139 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 41 (by norm_num) (by norm_num) (by have : NeZero 41 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 139 := by
    by_contra hlt
    have heqk : m.factorization 139 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (139 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) (by have : NeZero 29 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 139 := by
    by_contra hlt
    have heqk : m.factorization 139 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (139 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 139) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_79_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 79 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    39449441 * 79 ^ (2 * m.factorization 79) ≤ 38950081 * sigma 1 (79 ^ (2 * m.factorization 79)) := by
  have he1 : 1 ≤ m.factorization 79 := ((by norm_num : Nat.Prime 79).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 79 := by
    by_contra hlt
    have heqk : m.factorization 79 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (79 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 79), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 79) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_149_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 149 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    11016462577051 * 149 ^ (2 * m.factorization 149) ≤ 10942526586601 * sigma 1 (149 ^ (2 * m.factorization 149)) := by
  have he1 : 1 ≤ m.factorization 149 := ((by norm_num : Nat.Prime 149).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 149 := by
    by_contra hlt
    have heqk : m.factorization 149 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (149 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 149), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) (by have : NeZero 7 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 149 := by
    by_contra hlt
    have heqk : m.factorization 149 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 691 ∣ sigma 1 (149 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 149), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 691 (by norm_num) (by norm_num) euler_bad_691 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 149) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_151_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 151 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    11932937665657 * 151 ^ (2 * m.factorization 151) ≤ 11853911588401 * sigma 1 (151 ^ (2 * m.factorization 151)) := by
  have he1 : 1 ≤ m.factorization 151 := ((by norm_num : Nat.Prime 151).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 151 := by
    by_contra hlt
    have heqk : m.factorization 151 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (151 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 151 := by
    by_contra hlt
    have heqk : m.factorization 151 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (151 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5 (by norm_num) (by norm_num) (by have : NeZero 5 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 151) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_73_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 73 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    28792661 * 73 ^ (2 * m.factorization 73) ≤ 28398241 * sigma 1 (73 ^ (2 * m.factorization 73)) := by
  have he1 : 1 ≤ m.factorization 73 := ((by norm_num : Nat.Prime 73).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 73 := by
    by_contra hlt
    have heqk : m.factorization 73 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (73 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 73), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 73) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_157_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 157 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    15072072291907 * 157 ^ (2 * m.factorization 157) ≤ 14976071831449 * sigma 1 (157 ^ (2 * m.factorization 157)) := by
  have he1 : 1 ≤ m.factorization 157 := ((by norm_num : Nat.Prime 157).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 157 := by
    by_contra hlt
    have heqk : m.factorization 157 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (157 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 157), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 157 := by
    by_contra hlt
    have heqk : m.factorization 157 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (157 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 157), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 31 (by norm_num) (by norm_num) (by have : NeZero 31 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 157) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_163_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 163 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    18871143464293 * 163 ^ (2 * m.factorization 163) ≤ 18755369578009 * sigma 1 (163 ^ (2 * m.factorization 163)) := by
  have he1 : 1 ≤ m.factorization 163 := ((by norm_num : Nat.Prime 163).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 163 := by
    by_contra hlt
    have heqk : m.factorization 163 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (163 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 163), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 163 := by
    by_contra hlt
    have heqk : m.factorization 163 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (163 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 163), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 31 (by norm_num) (by norm_num) (by have : NeZero 31 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 163) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_167_1 {m : ℕ} (hm0 : m ≠ 0) (hd : 167 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    28057 * 167 ^ (2 * m.factorization 167) ≤ 27889 * sigma 1 (167 ^ (2 * m.factorization 167)) := by
  have he1 : 1 ≤ m.factorization 167 := ((by norm_num : Nat.Prime 167).dvd_iff_one_le_factorization hm0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 167) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_173_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 173 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    900952861 * 173 ^ (2 * m.factorization 173) ≤ 895745041 * sigma 1 (173 ^ (2 * m.factorization 173)) := by
  have he1 : 1 ≤ m.factorization 173 := ((by norm_num : Nat.Prime 173).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 173 := by
    by_contra hlt
    have heqk : m.factorization 173 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 30103 ∣ sigma 1 (173 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 173), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 30103 (by norm_num) (by norm_num) euler_bad_30103 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 173) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma elim_101_103 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 103 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 103 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {101, 103, p3, p4}) : False := by
  have hl1 := lo_101_3 hm0 h1d heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 113 ≤ p3
  · have h4_cut : 115 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 105 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 109 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 113 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_105_109 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 113 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_113_127 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 113 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_113_127 hp4) (by norm_num) (by norm_num)

private lemma elim_97_101 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 101 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {97, 101, p3, p4}) : False := by
  have hl1 := lo_97_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_101_3 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 127 ≤ p3
  · have h4_cut : 129 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 103 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 127 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_103_113 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 127 131 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_127_131 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 113 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_113_127 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 113 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_113_127 hp4) (by norm_num) (by norm_num)
    · exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_113_127 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_97_103 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 103 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 103 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {97, 103, p3, p4}) : False := by
  have hl1 := lo_97_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 127 ≤ p3
  · have h4_cut : 129 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 105 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 127 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_105_113 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 113 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_113_127 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 113 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_113_127 hp4) (by norm_num) (by norm_num)
    · exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_113_127 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_97_107 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 107 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 107 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {97, 107, p3, p4}) : False := by
  have hl1 := lo_97_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 113 ≤ p3
  · have h4_cut : 115 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 109 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 109 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 113 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_109_109 hp3_lo hp3_hi hp3
    simp only [Finset.mem_singleton] at hp3_list
    subst hp3_list
    have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
    exact close_mono4 113 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
      (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 (gap_113_127 hp4) (by norm_num) (by norm_num)

private lemma elim_89_97 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 97 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 89 ∣ m) (h2d : 97 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {89, 97, p3, p4}) : False := by
  have hl1 := lo_89_3 hm0 h1d heq hs_e hs3
  have hl2 := lo_97_5 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 127 ≤ p3
  · have h4_cut : 129 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 99 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 127 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_99_113 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_101_3 hm0 h3d heq hs_e hs3
      exact close_mono4 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_163_167 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 149 151 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_149_151 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)

private lemma elim_89_101 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 101 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 89 ∣ m) (h2d : 101 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {89, 101, p3, p4}) : False := by
  have hl1 := lo_89_3 hm0 h1d heq hs_e hs3
  have hl2 := lo_101_3 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 127 ≤ p3
  · have h4_cut : 129 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 103 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 127 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_103_113 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 137 139 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_137_139 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 131 137 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_131_137 hp4) (by norm_num) (by norm_num)

private lemma elim_89_103 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 103 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 89 ∣ m) (h2d : 103 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {89, 103, p3, p4}) : False := by
  have hl1 := lo_89_3 hm0 h1d heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 127 ≤ p3
  · have h4_cut : 129 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 105 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 127 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_105_113 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 137 139 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_137_139 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 131 137 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_131_137 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 127 131 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_127_131 hp4) (by norm_num) (by norm_num)

private lemma elim_89_107 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 107 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 89 ∣ m) (h2d : 107 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {89, 107, p3, p4}) : False := by
  have hl1 := lo_89_3 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 127 ≤ p3
  · have h4_cut : 129 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 109 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 127 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_109_113 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 127 131 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_127_131 hp4) (by norm_num) (by norm_num)
    · exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_113_127 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_89_109 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 109 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 89 ∣ m) (h2d : 109 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {89, 109, p3, p4}) : False := by
  have hl1 := lo_89_3 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 127 ≤ p3
  · have h4_cut : 129 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 111 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 127 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_111_113 hp3_lo hp3_hi hp3
    simp only [Finset.mem_singleton] at hp3_list
    subst hp3_list
    exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_113_127 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_83_89 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 89 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 83 ∣ m) (h2d : 89 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {83, 89, p3, p4}) : False := by
  have hl1 := lo_83_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_89_3 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 91 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_91_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_97_5 hm0 h3d heq hs_e hs3
      exact close_mono4 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_251_257 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_101_3 hm0 h3d heq hs_e hs3
      exact close_mono4 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_229_233 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_193_197 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
      exact close_mono4 149 151 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_149_151 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)
    · exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_139_149 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_83_97 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 97 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 83 ∣ m) (h2d : 97 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {83, 97, p3, p4}) : False := by
  have hl1 := lo_83_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_97_5 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 131 ≤ p3
  · have h4_cut : 133 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 99 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 127 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 131 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_99_127 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_101_3 hm0 h3d heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_163_167 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 131 137 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_131_137 hp4) (by norm_num) (by norm_num)

private lemma elim_83_101 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 101 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 83 ∣ m) (h2d : 101 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {83, 101, p3, p4}) : False := by
  have hl1 := lo_83_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_101_3 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 131 ≤ p3
  · have h4_cut : 133 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 103 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 127 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 131 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_103_127 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)
    · exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_127_131 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_83_103 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 103 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 83 ∣ m) (h2d : 103 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {83, 103, p3, p4}) : False := by
  have hl1 := lo_83_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 127 ≤ p3
  · have h4_cut : 129 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 105 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 127 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_105_113 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 149 151 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_149_151 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)

private lemma elim_83_107 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 107 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 83 ∣ m) (h2d : 107 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {83, 107, p3, p4}) : False := by
  have hl1 := lo_83_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 127 ≤ p3
  · have h4_cut : 129 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 109 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 127 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_109_113 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 131 137 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_131_137 hp4) (by norm_num) (by norm_num)

private lemma elim_83_109 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 109 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 83 ∣ m) (h2d : 109 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {83, 109, p3, p4}) : False := by
  have hl1 := lo_83_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 127 ≤ p3
  · have h4_cut : 129 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 111 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 127 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_111_113 hp3_lo hp3_hi hp3
    simp only [Finset.mem_singleton] at hp3_list
    subst hp3_list
    have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
    exact close_mono4 131 137 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
      (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 (gap_131_137 hp4) (by norm_num) (by norm_num)

private lemma elim_83_113 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 113 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (_hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (_h1d : 83 ∣ m) (_h2d : 113 ∣ m) (_h3d : p3 ∣ m)
    (hpf : m.primeFactors = {83, 113, p3, p4}) : False := by
  have h3_cut : 127 ≤ p3 := (gap_113_127 hp3).resolve_left (not_le_of_gt h23)
  have h4_cut : 129 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
  exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl h3_cut h4_cut (by norm_num)

private lemma elim_79_83 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 83 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 79 ∣ m) (h2d : 83 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {79, 83, p3, p4}) : False := by
  have hl1 := lo_79_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_83_2 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 157 ≤ p3
  · have h4_cut : 159 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 85 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 157 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_85_151 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_89_3 hm0 h3d heq hs_e hs3
      exact close_mono4 631 641 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_631_641 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_97_5 hm0 h3d heq hs_e hs3
      exact close_mono4 397 401 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_397_401 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_101_3 hm0 h3d heq hs_e hs3
      exact close_mono4 337 347 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_337_347 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_317_331 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_283_293 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 271 277 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_271_277 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_251_257 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
      exact close_mono4 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_191_193 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
      exact close_mono4 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_179_181 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_149_3 hm0 h3d heq hs_e hs3
      exact close_mono4 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_163_167 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_151_3 hm0 h3d heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)

private lemma elim_79_89 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 89 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 79 ∣ m) (h2d : 89 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {79, 89, p3, p4}) : False := by
  have hl1 := lo_79_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_89_3 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 91 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_91_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_97_5 hm0 h3d heq hs_e hs3
      exact close_mono4 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_293_307 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_101_3 hm0 h3d heq hs_e hs3
      exact close_mono4 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_263_269 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_251_257 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_229_233 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_223_227 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
      exact close_mono4 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_163_167 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)

private lemma elim_79_97 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 97 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 79 ∣ m) (h2d : 97 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {79, 97, p3, p4}) : False := by
  have hl1 := lo_79_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_97_5 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 137 ≤ p3
  · have h4_cut : 139 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 99 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 131 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 137 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_99_131 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_101_3 hm0 h3d heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_191_193 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 149 151 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_149_151 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)

private lemma elim_79_101 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 101 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 79 ∣ m) (h2d : 101 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {79, 101, p3, p4}) : False := by
  have hl1 := lo_79_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_101_3 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 137 ≤ p3
  · have h4_cut : 139 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 103 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 131 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 137 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_103_131 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)
    · exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_131_137 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_79_103 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 103 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 79 ∣ m) (h2d : 103 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {79, 103, p3, p4}) : False := by
  have hl1 := lo_79_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 131 ≤ p3
  · have h4_cut : 133 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 105 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 127 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 131 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_105_127 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_163_167 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 131 137 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_131_137 hp4) (by norm_num) (by norm_num)

private lemma elim_79_107 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 107 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 79 ∣ m) (h2d : 107 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {79, 107, p3, p4}) : False := by
  have hl1 := lo_79_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 131 ≤ p3
  · have h4_cut : 133 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 109 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 127 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 131 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_109_127 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 149 151 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_149_151 hp4) (by norm_num) (by norm_num)
    · exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_127_131 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_79_109 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 109 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 79 ∣ m) (h2d : 109 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {79, 109, p3, p4}) : False := by
  have hl1 := lo_79_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 127 ≤ p3
  · have h4_cut : 129 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 111 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 127 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_111_113 hp3_lo hp3_hi hp3
    simp only [Finset.mem_singleton] at hp3_list
    subst hp3_list
    have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
    exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
      (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)

private lemma elim_79_113 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 113 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (_hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (_h1d : 79 ∣ m) (_h2d : 113 ∣ m) (_h3d : p3 ∣ m)
    (hpf : m.primeFactors = {79, 113, p3, p4}) : False := by
  have h3_cut : 127 ≤ p3 := (gap_113_127 hp3).resolve_left (not_le_of_gt h23)
  have h4_cut : 129 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
  exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl h3_cut h4_cut (by norm_num)

private lemma elim_73_79 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 79 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 73 ∣ m) (h2d : 79 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {73, 79, p3, p4}) : False := by
  have hl1 := lo_73_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_79_2 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 179 ≤ p3
  · have h4_cut : 181 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 81 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 173 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 179 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_81_173 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_83_2 hm0 h3d heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    · have hl3 := lo_89_3 hm0 h3d heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    · have hl3 := lo_97_5 hm0 h3d heq hs_e hs3
      exact close_mono4 1181 1187 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1181_1187 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_101_3 hm0 h3d heq hs_e hs3
      exact close_mono4 787 797 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_787_797 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 683 691 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_683_691 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 547 557 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_547_557 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 499 503 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_499_503 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 431 433 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_431_433 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_293_307 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
      exact close_mono4 281 283 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_281_283 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
      exact close_mono4 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_257_263 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
      exact close_mono4 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_251_257 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_149_3 hm0 h3d heq hs_e hs3
      exact close_mono4 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_223_227 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_151_3 hm0 h3d heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_157_3 hm0 h3d heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_163_3 hm0 h3d heq hs_e hs3
      exact close_mono4 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_197_199 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_167_1 hm0 h3d heq hs_e hs3
      exact close_mono4 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_191_193 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_173_2 hm0 h3d heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)

private lemma elim_73_83 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 83 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 73 ∣ m) (h2d : 83 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {73, 83, p3, p4}) : False := by
  have hl1 := lo_73_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_83_2 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 173 ≤ p3
  · have h4_cut : 175 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 85 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 167 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 173 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_85_167 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_89_3 hm0 h3d heq hs_e hs3
      exact close_mono4 1901 1907 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1901_1907 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_97_5 hm0 h3d heq hs_e hs3
      exact close_mono4 683 691 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_683_691 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_101_3 hm0 h3d heq hs_e hs3
      exact close_mono4 523 541 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_523_541 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 479 487 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_479_487 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 409 419 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_409_419 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 383 389 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_383_389 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 337 347 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_337_347 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_251_257 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
      exact close_mono4 239 241 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_239_241 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_149_3 hm0 h3d heq hs_e hs3
      exact close_mono4 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_193_197 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_151_3 hm0 h3d heq hs_e hs3
      exact close_mono4 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_193_197 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_157_3 hm0 h3d heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_163_3 hm0 h3d heq hs_e hs3
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    · exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_167_173 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_73_89 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 89 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 73 ∣ m) (h2d : 89 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {73, 89, p3, p4}) : False := by
  have hl1 := lo_73_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_89_3 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 165 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 91 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 157 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 163 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_91_157 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_97_5 hm0 h3d heq hs_e hs3
      exact close_mono4 433 439 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_433_439 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_101_3 hm0 h3d heq hs_e hs3
      exact close_mono4 367 373 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_367_373 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 337 347 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_337_347 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 307 311 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_307_311 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_283_293 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_263_269 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_149_3 hm0 h3d heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_151_3 hm0 h3d heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    · exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_157_163 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_73_97 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 97 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 73 ∣ m) (h2d : 97 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {73, 97, p3, p4}) : False := by
  have hl1 := lo_73_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_97_5 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 99 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_99_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_101_3 hm0 h3d heq hs_e hs3
      exact close_mono4 271 277 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_271_277 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_257_263 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_233_239 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_229_233 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)

private lemma elim_73_101 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 101 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 73 ∣ m) (h2d : 101 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {73, 101, p3, p4}) : False := by
  have hl1 := lo_73_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_101_3 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 103 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_103_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_103_2 hm0 h3d heq hs_e hs3
      exact close_mono4 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_233_239 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_193_197 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_163_167 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
      exact close_mono4 149 151 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_149_151 hp4) (by norm_num) (by norm_num)
    · exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_139_149 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_73_103 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 103 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 73 ∣ m) (h2d : 103 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {73, 103, p3, p4}) : False := by
  have hl1 := lo_73_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 105 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_105_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl3 := lo_107_5 hm0 h3d heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)
    · exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_139_149 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_73_107 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 107 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 73 ∣ m) (h2d : 107 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {73, 107, p3, p4}) : False := by
  have hl1 := lo_73_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 137 ≤ p3
  · have h4_cut : 139 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 109 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 131 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 137 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_109_131 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl
    · have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 149 151 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_149_151 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)

private lemma elim_73_109 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 109 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 73 ∣ m) (h2d : 109 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {73, 109, p3, p4}) : False := by
  have hl1 := lo_73_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 137 ≤ p3
  · have h4_cut : 139 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 111 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 131 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 137 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_111_131 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl
    · have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)
    · have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)

private lemma elim_73_113 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 113 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 73 ∣ m) (h2d : 113 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {73, 113, p3, p4}) : False := by
  have hl1 := lo_73_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  by_cases h3_cut : 137 ≤ p3
  · have h4_cut : 139 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 115 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 131 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 137 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_115_131 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl
    · have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)
    · exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_131_137 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_p1_101 {m p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 101 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {101, p2, p3, p4}) : False := by
  by_cases h2_cut : 107 ≤ p2
  · have h3_cut : 109 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_cut h23) (by decide) hp3_o
    have h4_cut : 111 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) hp2 hp3 hp4 h12 h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h2_cut h3_cut h4_cut (by norm_num)
  · have hp2_lo : 103 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hp2_hi : p2 ≤ 103 := by
      by_contra hlt; push Not at hlt
      have h2e : p2 % 2 = 1 := hp2_o
      have h_le : p2 < 107 := Nat.lt_of_not_ge h2_cut
      interval_cases p2 <;> first | exact absurd h2e (by decide) | exact absurd hp2 (by norm_num)
    have hp2_list := primes_103_103 hp2_lo hp2_hi hp2
    simp only [Finset.mem_singleton] at hp2_list
    subst hp2_list
    exact elim_101_103 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf

private lemma elim_p1_97 {m p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 97 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {97, p2, p3, p4}) : False := by
  by_cases h2_cut : 109 ≤ p2
  · have h3_cut : 111 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_cut h23) (by decide) hp3_o
    have h4_cut : 113 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) hp2 hp3 hp4 h12 h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h2_cut h3_cut h4_cut (by norm_num)
  · have hp2_lo : 99 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hp2_hi : p2 ≤ 107 := by
      omega
    have hp2_list := primes_99_107 hp2_lo hp2_hi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
    rcases hp2_list with rfl | rfl | rfl
    · exact elim_97_101 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_97_103 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_97_107 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf

private lemma elim_p1_89 {m p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 89 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 89 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {89, p2, p3, p4}) : False := by
  by_cases h2_cut : 113 ≤ p2
  · have h3_cut : 115 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_cut h23) (by decide) hp3_o
    have h4_cut : 117 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) hp2 hp3 hp4 h12 h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h2_cut h3_cut h4_cut (by norm_num)
  · have hp2_lo : 91 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hp2_hi : p2 ≤ 109 := by
      by_contra hlt; push Not at hlt
      have h2e : p2 % 2 = 1 := hp2_o
      have h_le : p2 < 113 := Nat.lt_of_not_ge h2_cut
      interval_cases p2 <;> first | exact absurd h2e (by decide) | exact absurd hp2 (by norm_num)
    have hp2_list := primes_91_109 hp2_lo hp2_hi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
    rcases hp2_list with rfl | rfl | rfl | rfl | rfl
    · exact elim_89_97 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_89_101 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_89_103 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_89_107 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_89_109 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf

private lemma elim_p1_83 {m p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 83 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 83 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {83, p2, p3, p4}) : False := by
  by_cases h2_cut : 127 ≤ p2
  · have h3_cut : 129 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_cut h23) (by decide) hp3_o
    have h4_cut : 131 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) hp2 hp3 hp4 h12 h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h2_cut h3_cut h4_cut (by norm_num)
  · have hp2_lo : 85 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hp2_hi : p2 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h2e : p2 % 2 = 1 := hp2_o
      have h_le : p2 < 127 := Nat.lt_of_not_ge h2_cut
      interval_cases p2 <;> first | exact absurd h2e (by decide) | exact absurd hp2 (by norm_num)
    have hp2_list := primes_85_113 hp2_lo hp2_hi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
    rcases hp2_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_83_89 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_83_97 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_83_101 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_83_103 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_83_107 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_83_109 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_83_113 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf

private lemma elim_p1_79 {m p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 79 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 79 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {79, p2, p3, p4}) : False := by
  by_cases h2_cut : 127 ≤ p2
  · have h3_cut : 129 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_cut h23) (by decide) hp3_o
    have h4_cut : 131 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) hp2 hp3 hp4 h12 h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h2_cut h3_cut h4_cut (by norm_num)
  · have hp2_lo : 81 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hp2_hi : p2 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h2e : p2 % 2 = 1 := hp2_o
      have h_le : p2 < 127 := Nat.lt_of_not_ge h2_cut
      interval_cases p2 <;> first | exact absurd h2e (by decide) | exact absurd hp2 (by norm_num)
    have hp2_list := primes_81_113 hp2_lo hp2_hi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
    rcases hp2_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_79_83 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_79_89 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_79_97 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_79_101 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_79_103 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_79_107 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_79_109 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_79_113 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf

private lemma elim_p1_73 {m p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 73 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 73 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {73, p2, p3, p4}) : False := by
  by_cases h2_cut : 127 ≤ p2
  · have h3_cut : 129 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_cut h23) (by decide) hp3_o
    have h4_cut : 131 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) hp2 hp3 hp4 h12 h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h2_cut h3_cut h4_cut (by norm_num)
  · have hp2_lo : 75 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hp2_hi : p2 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h2e : p2 % 2 = 1 := hp2_o
      have h_le : p2 < 127 := Nat.lt_of_not_ge h2_cut
      interval_cases p2 <;> first | exact absurd h2e (by decide) | exact absurd hp2 (by norm_num)
    have hp2_list := primes_75_113 hp2_lo hp2_hi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
    rcases hp2_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_73_79 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_73_83 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_73_89 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_73_97 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_73_101 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_73_103 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_73_107 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_73_109 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_73_113 hm0 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf

private lemma primes_73_101 {q : ℕ} (h1 : 73 ≤ q) (h2 : q ≤ 101) (hq : q.Prime) :
    q ∈ ({73, 79, 83, 89, 97, 101} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma ge_1129_of_gt_1123 {q : ℕ} (hq : q.Prime) (h : 1123 < q) : 1129 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma ge_1151_of_gt_1129 {q : ℕ} (hq : q.Prime) (h : 1129 < q) : 1151 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

/-- Subcase `p1 = 29`: every other prime factor satisfies `379 ≤ q`, and some prime `q ≠ 29` satisfies `q ≤ 1117`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1117) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `31 ≤ p1 ≤ 43`: smallest prime factor in `{31, 37, 41, 43}`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    (∀ p : ℕ, p.Prime → p ∣ m → 31 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 43) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `47 ≤ p1 ≤ 71`: smallest prime factor in `{47, 53, 59, 61, 67, 71}`. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    (∀ p : ℕ, p.Prime → p ∣ m → 47 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 71) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 m hodd hc4 hge29 hle101 hm3 hm7 h841 _h6889
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2) :=
    fun q hq hq3 hbad => not_dvd_sigma_euler27 q hq hq3 hm0 heq hbad
  obtain ⟨p1, p2, p3, p4, h12, h23, h34, hp1, hp2, hp3, hp4, h1d, h2d, h3d, h4d, hpf, _, _⟩ :=
    omega4_decompose hm0 hc4
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp1_o := hodd_p hp1 h1d
  have hp2_o := hodd_p hp2 h2d
  have hp3_o := hodd_p hp3 h3d
  have hp4_o := hodd_p hp4 h4d
  have hp1_ge : 29 ≤ p1 := hge29 p1 hp1 h1d
  have hp1_le : p1 ≤ 101 := by
    obtain ⟨q, hqp, hqd, hq101⟩ := hle101
    have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl <;> linarith only [h12, h23, h34, hq101]
  by_cases h29 : p1 = 29
  · subst h29
    have h29d : 29 ∣ m := h1d
    have h841d : 841 ∣ m := h841 h29d
    have hge379 : ∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q := by
      intro q hqp hqd
      by_cases hq29 : q = 29
      · exact Or.inl hq29
      · right
        by_contra hq378; push Not at hq378
        have hq31 : 31 ≤ q := by
          have := hge29 q hqp hqd
          have hqo := hodd_p hqp hqd
          omega
        have hq373 : q ≤ 373 := by
          by_contra hgt; push Not at hgt
          interval_cases q <;> exact absurd hqp (by norm_num)
        have he29 : 2 ≤ m.factorization 29 := by
          rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at h841d
          exact ((by decide : Nat.Prime 29).pow_dvd_iff_le_factorization hm0).mp h841d
        have hl29 : 732541 * 29 ^ (2 * m.factorization 29) ≤ 707281 * sigma 1 (29 ^ (2 * m.factorization 29)) := by
          have h := sigma_p2e_lower (by decide : Nat.Prime 29) he29
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
        rw [hpf] at hqm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
        have heq_f : ∀ r, r.Prime → r ∣ m → 1 ≤ m.factorization r := fun r hr hrd =>
          (hr.dvd_iff_one_le_factorization hm0).mp hrd
        obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
        have h_triv : ∀ r : ℕ, r ≠ 0 → 1 * r ^ (2 * m.factorization r) ≤ 1 * sigma 1 (r ^ (2 * m.factorization r)) := by
          intro r hr; simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hr)
        have hlq := lo_mono hqp (heq_f q hqp hqd) hq373
        rcases hqm with rfl | rfl | rfl | rfl
        · exact hq29 rfl
        · have hL := lo_step (lo_step (lo_step hl29 hlq) (h_triv p3 hp3.ne_zero)) (h_triv p4 hp4.ne_zero)
          rw [← hmsq, ← hs0] at hL
          exact elim_lower27 (by positivity) heq hm0 hL (by norm_num)
        · have hL := lo_step (lo_step (lo_step hl29 (h_triv p2 hp2.ne_zero)) hlq) (h_triv p4 hp4.ne_zero)
          rw [← hmsq, ← hs0] at hL
          exact elim_lower27 (by positivity) heq hm0 hL (by norm_num)
        · have hL := lo_step (lo_step (lo_step hl29 (h_triv p2 hp2.ne_zero)) (h_triv p3 hp3.ne_zero)) hlq
          rw [← hmsq, ← hs0] at hL
          exact elim_lower27 (by positivity) heq hm0 hL (by norm_num)
    have hq_1117 : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1117 := by
      by_contra hnone; push Not at hnone
      have hp2_gt : 1123 ≤ p2 := by
        have h1118 : 1118 ≤ p2 := hnone p2 hp2 h2d h12.ne'
        have h1119 : 1119 ≤ p2 := by omega
        by_contra hlt; push Not at hlt
        interval_cases p2 <;> first | exact absurd hp2_o (by decide) | exact absurd hp2 (by norm_num)
      have hp3_gt : 1129 ≤ p3 := ge_1129_of_gt_1123 hp3 (lt_of_le_of_lt hp2_gt h23)
      have hp4_gt : 1151 ≤ p4 := ge_1151_of_gt_1129 hp4 (lt_of_le_of_lt hp3_gt h34)
      exact elim_upper_m4 hm0 heq (by decide) hp2 hp3 hp4 h12 h23 h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl hp2_gt hp3_gt hp4_gt (by norm_num)
    exact h1 m hodd hc4 h29d h841d hge379 hq_1117 hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · have hp1_31 : 31 ≤ p1 := by omega
    by_cases h43 : p1 ≤ 43
    · have hge31 : ∀ p : ℕ, p.Prime → p ∣ m → 31 ≤ p := by
        intro p hpp hpd
        have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpd, hm0⟩
        rw [hpf] at hpm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
        rcases hpm with rfl | rfl | rfl | rfl <;> omega
      exact h2 m hodd hc4 hge31 ⟨p1, hp1, h1d, h43⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
    · have hp1_47 : 47 ≤ p1 := by
        have h45 : 45 ≤ p1 := by omega
        by_contra hlt; push Not at hlt
        interval_cases p1 <;> first | exact absurd hp1_o (by decide) | exact absurd hp1 (by norm_num)
      by_cases h71 : p1 ≤ 71
      · have hge47 : ∀ p : ℕ, p.Prime → p ∣ m → 47 ≤ p := by
          intro p hpp hpd
          have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpd, hm0⟩
          rw [hpf] at hpm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
          rcases hpm with rfl | rfl | rfl | rfl <;> omega
        exact h3 m hodd hc4 hge47 ⟨p1, hp1, h1d, h71⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · have hp1_73 : 73 ≤ p1 := by omega
        have hp1_list := primes_73_101 hp1_73 hp1_le hp1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_list
        rcases hp1_list with rfl | rfl | rfl | rfl | rfl | rfl
        · exact elim_p1_73 hm0 heq hs_e hs3 h12 h23 h34 hp2 hp3 hp4 hp2_o hp3_o hp4_o h1d h2d h3d hpf
        · exact elim_p1_79 hm0 heq hs_e hs3 h12 h23 h34 hp2 hp3 hp4 hp2_o hp3_o hp4_o h1d h2d h3d hpf
        · exact elim_p1_83 hm0 heq hs_e hs3 h12 h23 h34 hp2 hp3 hp4 hp2_o hp3_o hp4_o h1d h2d h3d hpf
        · exact elim_p1_89 hm0 heq hs_e hs3 h12 h23 h34 hp2 hp3 hp4 hp2_o hp3_o hp4_o h1d h2d h3d hpf
        · exact elim_p1_97 hm0 heq hs_e hs3 h12 h23 h34 hp2 hp3 hp4 hp2_o hp3_o hp4_o h1d h2d h3d hpf
        · exact elim_p1_101 hm0 heq hs_e hs3 h12 h23 h34 hp2 hp3 hp4 hp2_o hp3_o hp4_o h1d h2d h3d hpf

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
