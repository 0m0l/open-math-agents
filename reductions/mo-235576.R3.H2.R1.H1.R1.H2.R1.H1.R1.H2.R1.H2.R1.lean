import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Five-prime-factor cofactors in `3 || b`: eliminating `103 ≤ p1 ≤ 113`, strengthening Euler exclusions, and splitting `[29, 101]`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2`:
1. Proves the universal Euler obstruction `¬ q ∣ σ(m^2)` for any prime `q > 3` with
   `(3 : ZMod q) ^ ((q - 1) / 2) ≠ 1`.
2. Completely eliminates `103 ≤ p1 ≤ 113` (`p1 ∈ {103, 107, 109, 113}`), tightening
   the smallest-prime bound to `p1 ≤ 101`.
3. When `p1 = 29`, eliminates all second prime factors `≤ 373` and bounds `p2 ≤ 1493`.
4. Splits the remaining cofactors into `H1` (`p1 = 29`, `379 ≤ q ≤ 1493`), `H2` (`31 ≤ p1 ≤ 47`),
   and `H3` (`53 ≤ p1 ≤ 101`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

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

private lemma factor_m5 {m p1 p2 p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 * p5 ^ m.factorization p5 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3, Finset.prod_insert hn4, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23
  have h14 := h13.trans h34
  have h15 := h14.trans h45
  have h24 := h23.trans h34
  have h25 := h24.trans h45
  have h35 := h34.trans h45
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5)) :=
    Nat.Coprime.mul_right (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4)) (p5 ^ (2 * m.factorization p5)) :=
    hcop hp4 hp5 h45 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime c4]

private lemma prod_toFinset_of_nodup {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℕ) :
    ∏ x ∈ L.toFinset, f x = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simp [hnd.1]
    rw [List.toFinset_cons, Finset.prod_insert ha, ih hnd.2, List.map_cons, List.prod_cons]

private lemma omega5_decompose {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 5) :
    ∃ p1 p2 p3 p4 p5 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 5 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, t⟩⟩⟩⟩⟩
  · simp [hL] at hlen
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
    have h45 : p4 < p5 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
    have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5} : Finset ℕ) ↔ q ∈ m.primeFactors := by
      intro q
      have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5] := by
        rw [← hL, Finset.mem_sort (r := (· ≤ ·))]
      rw [hs]; simp [Finset.mem_insert, eq_comm]
    have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5} : Finset ℕ) :=
      Finset.ext fun q => (hmem q).symm
    have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
       Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
    have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp)
    have h3 := hpr p3 (by simp); have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp)
    exact ⟨p1, p2, p3, p4, p5, h12, h23, h34, h45,
      h1.1, h2.1, h3.1, h4.1, h5.1, h1.2, h2.2, h3.2, h4.2, h5.2, hpf_eq⟩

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

private lemma elim_upper_m5 {m p1 p2 p3 p4 p5 q1 q2 q3 q4 q5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5})
    (hq1 : 1 < q1) (hq2 : 1 < q2) (hq3 : 1 < q3) (hq4 : 1 < q4) (hq5 : 1 < q5)
    (hle1 : q1 ≤ p1) (hle2 : q2 ≤ p2) (hle3 : q3 ≤ p3) (hle4 : q4 ≤ p4) (hle5 : q5 ≤ p5)
    (hrat : 26 * (q1 * q2 * q3 * q4 * q5) < 27 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m5 hm0 hp1 hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he1 : 1 ≤ m.factorization p1 := hm_ge hp1 (by rw [hpf]; simp)
  have he2 : 1 ≤ m.factorization p2 := hm_ge hp2 (by rw [hpf]; simp)
  have he3 : 1 ≤ m.factorization p3 := hm_ge hp3 (by rw [hpf]; simp)
  have he4 : 1 ≤ m.factorization p4 := hm_ge hp4 (by rw [hpf]; simp)
  have he5 : 1 ≤ m.factorization p5 := hm_ge hp5 (by rw [hpf]; simp)
  have hu1 := up_mono (e := m.factorization p1) hp1 hq1 hle1
  have hu2 := up_mono (e := m.factorization p2) hp2 hq2 hle2
  have hu3 := up_mono (e := m.factorization p3) hp3 hq3 hle3
  have hu4 := up_mono (e := m.factorization p4) hp4 hq4 hle4
  have hu5 := up_mono (e := m.factorization p5) hp5 hq5 hle5
  have hU := up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5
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
  have h5p : q5 - 1 ≤ p5 ^ (2 * m.factorization p5) :=
    le_trans (Nat.sub_le q5 1) (le_trans hle5 (Nat.le_self_pow (by linarith only [he5]) p5))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _))
      h5p (pow_pos hp5.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private lemma close_lo4 {m p1 p2 p3 p4 p5 n1 d1 n2 d2 n3 d3 n4 d4 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hr_lo : 27 * (d1 * d2 * d3 * d4 * 1) ≤ 26 * (n1 * n2 * n3 * n4 * 1)) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m5 hm0 hp1 hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
  have hl5 : 1 * p5 ^ (2 * m.factorization p5) ≤ 1 * sigma 1 (p5 ^ (2 * m.factorization p5)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp5.ne_zero)
  have hL := lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5
  rw [← hmsq, ← hs0] at hL
  exact elim_lower27 (by positivity) heq hm0 hL hr_lo

private lemma close_mono5 {m p1 p2 p3 p4 p5 n1 d1 n2 d2 n3 d3 n4 d4 : ℕ}
    (Nlo Mup : ℕ)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4)
    (hp1_1 : 1 < p1) (hp2_1 : 1 < p2) (hp3_1 : 1 < p3) (hp4_1 : 1 < p4) (hM1 : 1 < Mup)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hsplit : p5 ≤ Nlo ∨ Mup ≤ p5)
    (hr_lo : 27 * (d1 * d2 * d3 * d4 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * n4 * (Nlo ^ 2 + Nlo + 1)))
    (hr_up : 26 * (p1 * p2 * p3 * p4 * Mup) < 27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (Mup - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m5 hm0 hp1 hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he5 : 1 ≤ m.factorization p5 := hm_ge hp5 (by rw [hpf]; simp)
  rcases hsplit with hlo | hup
  · have hl5 := lo_mono hp5 he5 hlo
    have hL := lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5
    rw [← hmsq, ← hs0] at hL
    have hNlo : 0 < Nlo := lt_of_lt_of_le hp5.pos hlo
    exact elim_lower27 (by positivity) heq hm0 hL hr_lo
  · exact elim_upper_m5 hm0 heq hp1 hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf hp1_1 hp2_1 hp3_1 hp4_1 hM1
      le_rfl le_rfl le_rfl le_rfl hup hr_up

private lemma odd_ge_of_gt {a b : ℕ} (h : a < b) (ha : a % 2 = 1) (hb : b % 2 = 1) : a + 2 ≤ b := by
  omega

private lemma gap_139_149 {q : ℕ} (hq : q.Prime) : q ≤ 139 ∨ 149 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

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

private lemma gap_227_229 {q : ℕ} (hq : q.Prime) : q ≤ 227 ∨ 229 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_229_233 {q : ℕ} (hq : q.Prime) : q ≤ 229 ∨ 233 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_233_239 {q : ℕ} (hq : q.Prime) : q ≤ 233 ∨ 239 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_239_241 {q : ℕ} (hq : q.Prime) : q ≤ 239 ∨ 241 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_241_251 {q : ℕ} (hq : q.Prime) : q ≤ 241 ∨ 251 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_251_257 {q : ℕ} (hq : q.Prime) : q ≤ 251 ∨ 257 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_257_263 {q : ℕ} (hq : q.Prime) : q ≤ 257 ∨ 263 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_263_269 {q : ℕ} (hq : q.Prime) : q ≤ 263 ∨ 269 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_269_271 {q : ℕ} (hq : q.Prime) : q ≤ 269 ∨ 271 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_271_277 {q : ℕ} (hq : q.Prime) : q ≤ 271 ∨ 277 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_277_281 {q : ℕ} (hq : q.Prime) : q ≤ 277 ∨ 281 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_281_283 {q : ℕ} (hq : q.Prime) : q ≤ 281 ∨ 283 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_283_293 {q : ℕ} (hq : q.Prime) : q ≤ 283 ∨ 293 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_293_307 {q : ℕ} (hq : q.Prime) : q ≤ 293 ∨ 307 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_307_311 {q : ℕ} (hq : q.Prime) : q ≤ 307 ∨ 311 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_313_317 {q : ℕ} (hq : q.Prime) : q ≤ 313 ∨ 317 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_317_331 {q : ℕ} (hq : q.Prime) : q ≤ 317 ∨ 331 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_331_337 {q : ℕ} (hq : q.Prime) : q ≤ 331 ∨ 337 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_337_347 {q : ℕ} (hq : q.Prime) : q ≤ 337 ∨ 347 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_359_367 {q : ℕ} (hq : q.Prime) : q ≤ 359 ∨ 367 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_373_379 {q : ℕ} (hq : q.Prime) : q ≤ 373 ∨ 379 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_383_389 {q : ℕ} (hq : q.Prime) : q ≤ 383 ∨ 389 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_389_397 {q : ℕ} (hq : q.Prime) : q ≤ 389 ∨ 397 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_401_409 {q : ℕ} (hq : q.Prime) : q ≤ 401 ∨ 409 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_419_421 {q : ℕ} (hq : q.Prime) : q ≤ 419 ∨ 421 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_421_431 {q : ℕ} (hq : q.Prime) : q ≤ 421 ∨ 431 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_449_457 {q : ℕ} (hq : q.Prime) : q ≤ 449 ∨ 457 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_463_467 {q : ℕ} (hq : q.Prime) : q ≤ 463 ∨ 467 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_487_491 {q : ℕ} (hq : q.Prime) : q ≤ 487 ∨ 491 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_503_509 {q : ℕ} (hq : q.Prime) : q ≤ 503 ∨ 509 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_547_557 {q : ℕ} (hq : q.Prime) : q ≤ 547 ∨ 557 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_577_587 {q : ℕ} (hq : q.Prime) : q ≤ 577 ∨ 587 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_677_683 {q : ℕ} (hq : q.Prime) : q ≤ 677 ∨ 683 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2039_2053 {q : ℕ} (hq : q.Prime) : q ≤ 2039 ∨ 2053 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma primes_115_131 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 131) (hq : q.Prime) :
    q ∈ ({127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_129_139 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_133_149 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 149) (hq : q.Prime) :
    q ∈ ({137, 139, 149} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_139_139 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 139) (_hq : q.Prime) :
    q ∈ ({139} : Finset ℕ) := by
  rw [Nat.le_antisymm h2 h1]; simp

private lemma primes_133_139 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_111_137 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 137) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_115_133 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 133) (hq : q.Prime) :
    q ∈ ({127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_134_151 {q : ℕ} (h1 : 134 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_115_151 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  by_cases hm : q ≤ 133
  · have h := primes_115_133 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> simp
  · have h := primes_134_151 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma primes_129_148 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 148) (hq : q.Prime) :
    q ∈ ({131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_149_167 {q : ℕ} (h1 : 149 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_129_167 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  by_cases hm : q ≤ 148
  · have h := primes_129_148 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp
  · have h := primes_149_167 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_133_163 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_139_157 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_157 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_151_151 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 151) (_hq : q.Prime) :
    q ∈ ({151} : Finset ℕ) := by
  rw [Nat.le_antisymm h2 h1]; simp

private lemma primes_133_151 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_139_149 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 149) (hq : q.Prime) :
    q ∈ ({139, 149} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_109_137 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 137) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_111_131 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 131) (hq : q.Prime) :
    q ∈ ({113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_132_151 {q : ℕ} (h1 : 132 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_111_151 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  by_cases hm : q ≤ 131
  · have h := primes_111_131 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp
  · have h := primes_132_151 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma primes_115_134 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 134) (hq : q.Prime) :
    q ∈ ({127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_135_154 {q : ℕ} (h1 : 135 ≤ q) (h2 : q ≤ 154) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_115_154 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 154) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  by_cases hm : q ≤ 134
  · have h := primes_115_134 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> simp
  · have h := primes_135_154 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma primes_155_174 {q : ℕ} (h1 : 155 ≤ q) (h2 : q ≤ 174) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_175_193 {q : ℕ} (h1 : 175 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_155_193 {q : ℕ} (h1 : 155 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181, 191, 193} : Finset ℕ) := by
  by_cases hm : q ≤ 174
  · have h := primes_155_174 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp
  · have h := primes_175_193 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma primes_115_193 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193} : Finset ℕ) := by
  by_cases hm : q ≤ 154
  · have h := primes_115_154 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_155_193 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_129_151 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_152_173 {q : ℕ} (h1 : 152 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_129_173 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 151
  · have h := primes_129_151 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_152_173 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma primes_133_153 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 153) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_154_173 {q : ℕ} (h1 : 154 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_133_173 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 153
  · have h := primes_133_153 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp
  · have h := primes_154_173 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp

private lemma primes_139_167 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_167 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_151_157 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_153_157 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_133_167 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_139_163 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_139_151 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_149 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 149) (hq : q.Prime) :
    q ∈ ({149} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_105_139 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_109_133 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 133) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_134_157 {q : ℕ} (h1 : 134 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_109_157 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 133
  · have h := primes_109_133 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp
  · have h := primes_134_157 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_111_136 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 136) (hq : q.Prime) :
    q ∈ ({113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_137_161 {q : ℕ} (h1 : 137 ≤ q) (h2 : q ≤ 161) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_111_161 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 161) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 136
  · have h := primes_111_136 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp
  · have h := primes_137_161 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_162_186 {q : ℕ} (h1 : 162 ≤ q) (h2 : q ≤ 186) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_187_211 {q : ℕ} (h1 : 187 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_162_211 {q : ℕ} (h1 : 162 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  by_cases hm : q ≤ 186
  · have h := primes_162_186 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_187_211 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_111_211 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  by_cases hm : q ≤ 161
  · have h := primes_111_161 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_162_211 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_115_136 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 136) (hq : q.Prime) :
    q ∈ ({127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_137_157 {q : ℕ} (h1 : 137 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_115_157 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 136
  · have h := primes_115_136 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> simp
  · have h := primes_137_157 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_158_178 {q : ℕ} (h1 : 158 ≤ q) (h2 : q ≤ 178) (hq : q.Prime) :
    q ∈ ({163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_179_199 {q : ℕ} (h1 : 179 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_158_199 {q : ℕ} (h1 : 158 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 178
  · have h := primes_158_178 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp
  · have h := primes_179_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_115_199 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 157
  · have h := primes_115_157 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_158_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_129_155 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 155) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_156_181 {q : ℕ} (h1 : 156 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_129_181 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 155
  · have h := primes_129_155 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_156_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_133_157 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_158_181 {q : ℕ} (h1 : 158 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_133_181 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 157
  · have h := primes_133_157 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_158_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_139_173 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_173 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_151_167 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_153_163 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_159_163 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_111_134 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 134) (hq : q.Prime) :
    q ∈ ({113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_135_157 {q : ℕ} (h1 : 135 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_111_157 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 134
  · have h := primes_111_134 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp
  · have h := primes_135_157 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_133_156 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 156) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_157_179 {q : ℕ} (h1 : 157 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_133_179 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179} : Finset ℕ) := by
  by_cases hm : q ≤ 156
  · have h := primes_133_156 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp
  · have h := primes_157_179 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_151_163 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_151 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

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

private lemma lo_179_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 179 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1032393241 * 179 ^ (2 * m.factorization 179) ≤ 1026625681 * sigma 1 (179 ^ (2 * m.factorization 179)) := by
  have he1 : 1 ≤ m.factorization 179 := ((by norm_num : Nat.Prime 179).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 179 := by
    by_contra hlt
    have heqk : m.factorization 179 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (179 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 179), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) (by have : NeZero 7 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 179) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_181_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 181 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    37948255718327680635911 * 181 ^ (2 * m.factorization 181) ≤ 37738596846955704499801 * sigma 1 (181 ^ (2 * m.factorization 181)) := by
  have he1 : 1 ≤ m.factorization 181 := ((by norm_num : Nat.Prime 181).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 181 := by
    by_contra hlt
    have heqk : m.factorization 181 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (181 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 181 := by
    by_contra hlt
    have heqk : m.factorization 181 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (181 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5 (by norm_num) (by norm_num) (by have : NeZero 5 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 181 := by
    by_contra hlt
    have heqk : m.factorization 181 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (181 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) (by have : NeZero 29 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 181 := by
    by_contra hlt
    have heqk : m.factorization 181 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (181 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 181) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_191_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 191 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    48806759042497 * 191 ^ (2 * m.factorization 191) ≤ 48551226272641 * sigma 1 (191 ^ (2 * m.factorization 191)) := by
  have he1 : 1 ≤ m.factorization 191 := ((by norm_num : Nat.Prime 191).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 191 := by
    by_contra hlt
    have heqk : m.factorization 191 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (191 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) (by have : NeZero 7 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 191 := by
    by_contra hlt
    have heqk : m.factorization 191 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (191 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5 (by norm_num) (by norm_num) (by have : NeZero 5 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 191) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_193_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 193 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1394714501 * 193 ^ (2 * m.factorization 193) ≤ 1387488001 * sigma 1 (193 ^ (2 * m.factorization 193)) := by
  have he1 : 1 ≤ m.factorization 193 := ((by norm_num : Nat.Prime 193).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 193 := by
    by_contra hlt
    have heqk : m.factorization 193 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (193 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 193), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 193) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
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

private lemma lo_197_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 197 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    88485562579618578301687 * 197 ^ (2 * m.factorization 197) ≤ 88036397287336250493049 * sigma 1 (197 ^ (2 * m.factorization 197)) := by
  have he1 : 1 ≤ m.factorization 197 := ((by norm_num : Nat.Prime 197).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 197 := by
    by_contra hlt
    have heqk : m.factorization 197 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (197 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 19 (by norm_num) (by norm_num) (by have : NeZero 19 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 197 := by
    by_contra hlt
    have heqk : m.factorization 197 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 991 ∣ sigma 1 (197 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 991 (by norm_num) (by norm_num) euler_bad_991 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 197 := by
    by_contra hlt
    have heqk : m.factorization 197 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (197 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) (by have : NeZero 7 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 197 := by
    by_contra hlt
    have heqk : m.factorization 197 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (197 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 19 (by norm_num) (by norm_num) (by have : NeZero 19 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 197) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_199_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 199 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1576159601 * 199 ^ (2 * m.factorization 199) ≤ 1568239201 * sigma 1 (199 ^ (2 * m.factorization 199)) := by
  have he1 : 1 ≤ m.factorization 199 := ((by norm_num : Nat.Prime 199).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 199 := by
    by_contra hlt
    have heqk : m.factorization 199 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (199 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 199), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 199) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_211_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 211 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    175746916309386111838061 * 211 ^ (2 * m.factorization 211) ≤ 174913992535407978606601 * sigma 1 (211 ^ (2 * m.factorization 211)) := by
  have he1 : 1 ≤ m.factorization 211 := ((by norm_num : Nat.Prime 211).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 211 := by
    by_contra hlt
    have heqk : m.factorization 211 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (211 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 211 := by
    by_contra hlt
    have heqk : m.factorization 211 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (211 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5 (by norm_num) (by norm_num) (by have : NeZero 5 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 211 := by
    by_contra hlt
    have heqk : m.factorization 211 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (211 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) (by have : NeZero 7 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 211 := by
    by_contra hlt
    have heqk : m.factorization 211 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (211 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 211) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma elim_113_127_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 113 ∣ m) (h2d : 127 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {113, 127, 131, p4, p5}) : False := by
  have hl1 := lo_113_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 151 ≤ p4
  · have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 149 := by
      omega
    have hp4_list := primes_133_149 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_151_157 hp5) (by norm_num) (by norm_num)

private lemma elim_113_127_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 113 ∣ m) (h2d : 127 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {113, 127, 137, p4, p5}) : False := by
  have hl1 := lo_113_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 149 ≤ p4
  · have h5_cut : 151 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 149 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_139_139 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
    exact close_mono5 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 (gap_151_157 hp5) (by norm_num) (by norm_num)

private lemma elim_113_127_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 113 ∣ m) (_h2d : 127 ∣ m) (_h3d : 139 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {113, 127, 139, p4, p5}) : False := by
  have h4_cut : 149 ≤ p4 := (gap_139_149 hp4).resolve_left (not_le_of_gt h34)
  have h5_cut : 151 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)

private lemma elim_113_131_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 113 ∣ m) (h2d : 131 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {113, 131, 137, p4, p5}) : False := by
  have hl1 := lo_113_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_131_1 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 149 ≤ p4
  · have h5_cut : 151 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 149 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_139_139 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
    exact close_mono5 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 (gap_151_157 hp5) (by norm_num) (by norm_num)

private lemma elim_113_131_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 113 ∣ m) (_h2d : 131 ∣ m) (_h3d : 139 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {113, 131, 139, p4, p5}) : False := by
  have h4_cut : 149 ≤ p4 := (gap_139_149 hp4).resolve_left (not_le_of_gt h34)
  have h5_cut : 151 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)

private lemma elim_109_113_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 109 ∣ m) (h2d : 113 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 113, 127, p4, p5}) : False := by
  have hl1 := lo_109_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 129 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 167 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 173 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_129_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_131_1 hm0 h4d heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 227 229 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_227_229 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)

private lemma elim_109_113_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 109 ∣ m) (h2d : 113 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 113, 131, p4, p5}) : False := by
  have hl1 := lo_109_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 169 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 163 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 167 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_133_163 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_191_193 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)

private lemma elim_109_113_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 109 ∣ m) (h2d : 113 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 113, 137, p4, p5}) : False := by
  have hl1 := lo_109_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 165 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 157 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 163 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_139_157 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)

private lemma elim_109_113_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 109 ∣ m) (h2d : 113 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 113, 139, p4, p5}) : False := by
  have hl1 := lo_109_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 165 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 157 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 163 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_141_157 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)

private lemma elim_109_113_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 109 ∣ m) (h2d : 113 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 113, 149, p4, p5}) : False := by
  have hl1 := lo_109_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_149_3 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 151 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 157 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_151_151 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
    exact close_mono5 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 (gap_157_163 hp5) (by norm_num) (by norm_num)

private lemma elim_109_113_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 109 ∣ m) (_h2d : 113 ∣ m) (_h3d : 151 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 113, 151, p4, p5}) : False := by
  have h4_cut : 157 ≤ p4 := (gap_151_157 hp4).resolve_left (not_le_of_gt h34)
  have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)

private lemma elim_109_127_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 109 ∣ m) (h2d : 127 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 127, 131, p4, p5}) : False := by
  have hl1 := lo_109_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 157 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_133_151 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_157_163 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_157_163 hp5) (by norm_num) (by norm_num)

private lemma elim_109_127_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 109 ∣ m) (h2d : 127 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 127, 137, p4, p5}) : False := by
  have hl1 := lo_109_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 151 ≤ p4
  · have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 149 := by
      omega
    have hp4_list := primes_139_149 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_151_157 hp5) (by norm_num) (by norm_num)

private lemma elim_109_127_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 109 ∣ m) (_h2d : 127 ∣ m) (_h3d : 139 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 127, 139, p4, p5}) : False := by
  have h4_cut : 149 ≤ p4 := (gap_139_149 hp4).resolve_left (not_le_of_gt h34)
  have h5_cut : 151 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)

private lemma elim_109_131_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 109 ∣ m) (h2d : 131 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 131, 137, p4, p5}) : False := by
  have hl1 := lo_109_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_131_1 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 149 ≤ p4
  · have h5_cut : 151 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 149 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_139_139 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
    exact close_mono5 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 (gap_157_163 hp5) (by norm_num) (by norm_num)

private lemma elim_109_131_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 109 ∣ m) (_h2d : 131 ∣ m) (_h3d : 139 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 131, 139, p4, p5}) : False := by
  have h4_cut : 149 ≤ p4 := (gap_139_149 hp4).resolve_left (not_le_of_gt h34)
  have h5_cut : 151 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)

private lemma elim_109_137_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 109 ∣ m) (_h2d : 137 ∣ m) (_h3d : 139 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 137, 139, p4, p5}) : False := by
  have h4_cut : 149 ≤ p4 := (gap_139_149 hp4).resolve_left (not_le_of_gt h34)
  have h5_cut : 151 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)

private lemma elim_107_109_113 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 113 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 109 ∣ m) (h3d : 113 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 109, 113, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 197 ≤ p4
  · have h5_cut : 199 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 115 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 193 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 197 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_115_193 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_127_2 hm0 h4d heq hs_e hs3
      exact close_mono5 421 431 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_421_431 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_131_1 hm0 h4d heq hs_e hs3
      exact close_mono5 383 389 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_383_389 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 337 347 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_337_347 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 331 337 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_331_337 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_283_293 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 277 281 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_277_281 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_257_263 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_173_2 hm0 h4d heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_179_2 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_181_5 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_191_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_193_2 hm0 h4d heq hs_e hs3
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)

private lemma elim_107_109_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 109 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 109, 127, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 129 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 173 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 179 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_129_173 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_131_1 hm0 h4d heq hs_e hs3
      exact close_mono5 277 281 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_277_281 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_191_193 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_173_2 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)

private lemma elim_107_109_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 109 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 109, 131, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 173 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 179 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_133_173 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_173_179 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_107_109_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 109 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 109, 137, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 167 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 173 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_139_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_167_173 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_107_109_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 109 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 109, 139, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 167 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 173 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_141_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_167_173 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_107_109_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 109 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 109, 149, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_149_3 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 165 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 151 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 157 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 163 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_151_157 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)

private lemma elim_107_109_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 109 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 109, 151, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_151_3 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 165 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 153 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 157 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 163 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_153_157 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
    exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)

private lemma elim_107_113_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 113 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 113, 127, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 129 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 167 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 173 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_129_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_131_1 hm0 h4d heq hs_e hs3
      exact close_mono5 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_257_263 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)

private lemma elim_107_113_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 113 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 113, 131, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 167 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 173 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_133_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)

private lemma elim_107_113_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 113 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 113, 137, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 169 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 163 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 167 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_139_163 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)

private lemma elim_107_113_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 113 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 113, 139, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 165 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 157 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 163 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_141_157 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)

private lemma elim_107_113_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 113 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 113, 149, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_149_3 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 151 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 157 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_151_151 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
    exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)

private lemma elim_107_113_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 107 ∣ m) (_h2d : 113 ∣ m) (_h3d : 151 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 113, 151, p4, p5}) : False := by
  have h4_cut : 157 ≤ p4 := (gap_151_157 hp4).resolve_left (not_le_of_gt h34)
  have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)

private lemma elim_107_127_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 127 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 127, 131, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 157 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_133_151 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)

private lemma elim_107_127_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 127 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 127, 137, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 157 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_139_151 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_157_163 hp5) (by norm_num) (by norm_num)
    · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_151_157 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_107_127_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 127 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 127, 139, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 151 ≤ p4
  · have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 149 := by
      omega
    have hp4_list := primes_141_149 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
    exact close_mono5 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 (gap_151_157 hp5) (by norm_num) (by norm_num)

private lemma elim_107_131_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 131 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 131, 137, p4, p5}) : False := by
  have hl1 := lo_107_5 hm0 h1d heq hs_e hs3
  have hl2 := lo_131_1 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 151 ≤ p4
  · have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 149 := by
      omega
    have hp4_list := primes_139_149 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_151_157 hp5) (by norm_num) (by norm_num)

private lemma elim_107_131_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 107 ∣ m) (_h2d : 131 ∣ m) (_h3d : 139 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 131, 139, p4, p5}) : False := by
  have h4_cut : 149 ≤ p4 := (gap_139_149 hp4).resolve_left (not_le_of_gt h34)
  have h5_cut : 151 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)

private lemma elim_107_137_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 107 ∣ m) (_h2d : 137 ∣ m) (_h3d : 139 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 137, 139, p4, p5}) : False := by
  have h4_cut : 149 ≤ p4 := (gap_139_149 hp4).resolve_left (not_le_of_gt h34)
  have h5_cut : 151 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)

private lemma elim_103_107_109 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 109 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 107 ∣ m) (h3d : 109 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 107, 109, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_109_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 223 ≤ p4
  · have h5_cut : 225 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 111 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 211 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 223 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_111_211 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_113_2 hm0 h4d heq hs_e hs3
      exact close_mono5 2039 2053 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_2039_2053 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_127_2 hm0 h4d heq hs_e hs3
      exact close_mono5 677 683 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_677_683 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_131_1 hm0 h4d heq hs_e hs3
      exact close_mono5 577 587 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_577_587 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 487 491 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_487_491 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 463 467 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_463_467 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 373 379 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_373_379 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 359 367 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_359_367 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 331 337 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_331_337 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 307 311 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_307_311 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_173_2 hm0 h4d heq hs_e hs3
      exact close_mono5 277 281 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_277_281 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_179_2 hm0 h4d heq hs_e hs3
      exact close_mono5 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_263_269 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_181_5 hm0 h4d heq hs_e hs3
      exact close_mono5 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_257_263 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_191_3 hm0 h4d heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_193_2 hm0 h4d heq hs_e hs3
      exact close_mono5 239 241 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_239_241 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_197_5 hm0 h4d heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_199_2 hm0 h4d heq hs_e hs3
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)
    · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_211_223 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_103_107_113 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 113 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 107 ∣ m) (h3d : 113 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 107, 113, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 211 ≤ p4
  · have h5_cut : 213 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 115 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 199 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 211 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_115_199 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_127_2 hm0 h4d heq hs_e hs3
      exact close_mono5 547 557 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_547_557 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_131_1 hm0 h4d heq hs_e hs3
      exact close_mono5 487 491 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_487_491 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 419 421 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_419_421 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 401 409 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_401_409 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 337 347 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_337_347 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_317_331 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 281 283 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_281_283 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 269 271 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_269_271 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_173_2 hm0 h4d heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_179_2 hm0 h4d heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_181_5 hm0 h4d heq hs_e hs3
      exact close_mono5 239 241 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_239_241 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_191_3 hm0 h4d heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_193_2 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_197_5 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_199_2 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)

private lemma elim_103_107_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 107 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 107, 127, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 129 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 181 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 191 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_129_181 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_131_1 hm0 h4d heq hs_e hs3
      exact close_mono5 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_317_331 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_283_293 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_173_2 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_179_2 hm0 h4d heq hs_e hs3
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_181_5 hm0 h4d heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)

private lemma elim_103_107_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 107 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 107, 131, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 181 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 191 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_133_181 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 277 281 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_277_281 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 269 271 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_269_271 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_173_2 hm0 h4d heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_179_2 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_181_191 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_103_107_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 107 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 107, 137, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 173 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 179 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_139_173 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_173_2 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)

private lemma elim_103_107_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 107 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 107, 139, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 173 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 179 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_141_173 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_191_193 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_173_2 hm0 h4d heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)

private lemma elim_103_107_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 107 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 107, 149, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_149_3 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 151 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 167 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 173 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_151_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_191_193 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_167_173 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_103_107_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 107 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 107, 151, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_151_3 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 169 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 153 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 163 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 167 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_153_163 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)

private lemma elim_103_107_157 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 157 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 107 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 107, 157, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_107_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_157_3 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 169 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 159 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 163 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 167 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_159_163 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_163_167 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_103_109_113 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 113 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 113 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 109, 113, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_113_2 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 211 ≤ p4
  · have h5_cut : 213 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 115 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 199 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 211 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_115_199 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_127_2 hm0 h4d heq hs_e hs3
      exact close_mono5 503 509 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_503_509 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_131_1 hm0 h4d heq hs_e hs3
      exact close_mono5 449 457 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_449_457 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 389 397 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_389_397 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 373 379 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_373_379 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_317_331 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 307 311 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_307_311 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_283_293 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_263_269 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_257_263 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_173_2 hm0 h4d heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_179_2 hm0 h4d heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_181_5 hm0 h4d heq hs_e hs3
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_191_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_193_2 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_197_5 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_199_211 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_103_109_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 109, 127, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 129 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 181 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 191 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_129_181 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_131_1 hm0 h4d heq hs_e hs3
      exact close_mono5 313 317 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_313_317 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_283_293 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 271 277 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_271_277 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_173_2 hm0 h4d heq hs_e hs3
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_179_2 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_181_191 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_103_109_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 109, 131, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 181 ≤ p4
  · have h5_cut : 183 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 179 := by
      omega
    have hp4_list := primes_133_179 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_263_269 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_257_263 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_173_2 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_179_2 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)

private lemma elim_103_109_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 109, 137, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 173 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 179 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_139_173 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_173_179 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_103_109_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 109, 139, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 167 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 173 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_141_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)

private lemma elim_103_109_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 109, 149, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_149_3 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 169 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 151 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 163 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 167 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_151_163 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)

private lemma elim_103_109_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 109, 151, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_109_5 hm0 h2d heq hs_e hs3
  have hl3 := lo_151_3 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 169 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 153 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 163 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 167 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_153_163 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)

private lemma elim_103_109_157 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 157 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 103 ∣ m) (_h2d : 109 ∣ m) (_h3d : 157 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 109, 157, p4, p5}) : False := by
  have h4_cut : 163 ≤ p4 := (gap_157_163 hp4).resolve_left (not_le_of_gt h34)
  have h5_cut : 165 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)

private lemma elim_103_113_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 113 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 113, 127, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_127_2 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 129 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 173 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 179 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_129_173 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_131_1 hm0 h4d heq hs_e hs3
      exact close_mono5 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_283_293 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_257_263 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_173_2 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)

private lemma elim_103_113_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 113 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 113, 131, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 173 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 179 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_133_173 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_173_179 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_103_113_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 113 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 113, 137, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 167 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 173 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_139_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_167_1 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)

private lemma elim_103_113_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 113 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 113, 139, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 167 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 173 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_141_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_191_193 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_163_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_167_173 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_103_113_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 113 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 113, 149, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_149_3 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 165 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 151 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 157 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 163 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_151_157 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)

private lemma elim_103_113_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 113 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 113, 151, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_151_3 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 165 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 153 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 157 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 163 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_153_157 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
    exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)

private lemma elim_103_127_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 127 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 127, 131, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_131_1 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 165 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 157 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 163 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_133_157 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl
    · have hl4 := lo_137_5 hm0 h4d heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_191_193 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_157_3 hm0 h4d heq hs_e hs3
      exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)

private lemma elim_103_127_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 127 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 127, 137, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 157 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_139_151 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)

private lemma elim_103_127_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 127 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 127, 139, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d heq hs_e hs3
  have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 157 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_141_151 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_157_163 hp5) (by norm_num) (by norm_num)

private lemma elim_103_131_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 131 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 131, 137, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_131_1 hm0 h2d heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 157 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_139_151 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl
    · have hl4 := lo_139_5 hm0 h4d heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_157_163 hp5) (by norm_num) (by norm_num)
    · have hl4 := lo_151_3 hm0 h4d heq hs_e hs3
      exact close_mono5 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_157_163 hp5) (by norm_num) (by norm_num)

private lemma elim_103_131_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 131 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 131, 139, p4, p5}) : False := by
  have hl1 := lo_103_2 hm0 h1d heq hs_e hs3
  have hl2 := lo_131_1 hm0 h2d heq hs_e hs3
  have hl3 := lo_139_5 hm0 h3d heq hs_e hs3
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by norm_num) hp4_o
    have hp4_hi : p4 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h4e : p4 % 2 = 1 := hp4_o
      have h_le : p4 < 157 := Nat.lt_of_not_ge h4_cut
      interval_cases p4 <;> first | exact absurd h4e (by decide) | exact absurd hp4 (by norm_num)
    have hp4_list := primes_141_151 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl
    · have hl4 := lo_149_3 hm0 h4d heq hs_e hs3
      exact close_mono5 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_157_163 hp5) (by norm_num) (by norm_num)
    · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_151_157 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_103_137_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 103 ∣ m) (_h2d : 137 ∣ m) (_h3d : 139 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 137, 139, p4, p5}) : False := by
  have h4_cut : 149 ≤ p4 := (gap_139_149 hp4).resolve_left (not_le_of_gt h34)
  have h5_cut : 151 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)

private lemma elim_113_127 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 127 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 113 ∣ m) (h2d : 127 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {113, 127, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 129 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_129_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl
    · exact elim_113_127_131 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_113_127_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_113_127_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_113_131 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 131 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 113 ∣ m) (h2d : 131 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {113, 131, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 133 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_133_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl
    · exact elim_113_131_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_113_131_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_109_113 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 113 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 109 ∣ m) (h2d : 113 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 113, p3, p4, p5}) : False := by
  by_cases h3_cut : 157 ≤ p3
  · have h4_cut : 159 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 161 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 115 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 157 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_115_151 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_109_113_127 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_109_113_131 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_109_113_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_109_113_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_109_113_149 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_109_113_151 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_109_127 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 127 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 109 ∣ m) (h2d : 127 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 127, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 129 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_129_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl
    · exact elim_109_127_131 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_109_127_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_109_127_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_109_131 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 131 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 109 ∣ m) (h2d : 131 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 131, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 133 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_133_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl
    · exact elim_109_131_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_109_131_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_109_137 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 137 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 109 ∣ m) (h2d : 137 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, 137, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 139 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_139_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_singleton] at hp3_list
    subst hp3_list
    exact elim_109_137_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_107_109 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 109 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 109 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 109, p3, p4, p5}) : False := by
  by_cases h3_cut : 157 ≤ p3
  · have h4_cut : 159 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 161 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 111 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 157 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_111_151 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_107_109_113 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_109_127 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_109_131 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_109_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_109_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_109_149 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_109_151 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_107_113 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 113 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 113 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 113, p3, p4, p5}) : False := by
  by_cases h3_cut : 157 ≤ p3
  · have h4_cut : 159 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 161 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 115 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 157 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_115_151 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_107_113_127 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_113_131 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_113_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_113_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_113_149 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_113_151 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_107_127 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 127 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 127 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 127, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 129 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_129_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl
    · exact elim_107_127_131 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_127_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_127_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_107_131 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 131 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 131 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 131, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 133 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_133_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl
    · exact elim_107_131_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_131_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_107_137 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 137 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : 137 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, 137, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 139 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_139_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_singleton] at hp3_list
    subst hp3_list
    exact elim_107_137_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_103_107 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 107 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 107 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 107, p3, p4, p5}) : False := by
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 165 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 167 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 109 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 157 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 163 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_109_157 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_103_107_109 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_107_113 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_107_127 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_107_131 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_107_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_107_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_107_149 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_107_151 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_107_157 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_103_109 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 109 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 109, p3, p4, p5}) : False := by
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 165 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 167 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 111 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 157 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 163 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_111_157 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_103_109_113 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_109_127 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_109_131 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_109_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_109_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_109_149 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_109_151 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_109_157 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_103_113 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 113 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 113 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 113, p3, p4, p5}) : False := by
  by_cases h3_cut : 157 ≤ p3
  · have h4_cut : 159 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 161 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 115 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 157 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_115_151 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_103_113_127 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_113_131 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_113_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_113_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_113_149 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_113_151 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_103_127 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 127 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 127 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 127, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 129 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_129_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl
    · exact elim_103_127_131 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_127_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_127_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_103_131 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 131 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 131 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 131, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 133 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_133_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl
    · exact elim_103_131_137 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_131_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_103_137 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 137 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : 137 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 137, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 139 ≤ p3 := odd_ge_of_gt h23 (by norm_num) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_139_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_singleton] at hp3_list
    subst hp3_list
    exact elim_103_137_139 hm0 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_103_139 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 139 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 103 ∣ m) (_h2d : 139 ∣ m) (_h3d : p3 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, 139, p3, p4, p5}) : False := by
  have h3_cut : 149 ≤ p3 := (gap_139_149 hp3).resolve_left (not_le_of_gt h23)
  have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
  have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)

private lemma elim_p1_113 {m p2 p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 113 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 113 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {113, p2, p3, p4, p5}) : False := by
  by_cases h2_cut : 137 ≤ p2
  · have h3_cut : 139 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_cut h23) (by norm_num) hp3_o
    have h4_cut : 141 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 143 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h2_cut h3_cut h4_cut h5_cut (by norm_num)
  · have hp2_lo : 115 ≤ p2 := odd_ge_of_gt h12 (by norm_num) hp2_o
    have hp2_hi : p2 ≤ 131 := by
      by_contra hlt; push Not at hlt
      have h2e : p2 % 2 = 1 := hp2_o
      have h_le : p2 < 137 := Nat.lt_of_not_ge h2_cut
      interval_cases p2 <;> first | exact absurd h2e (by decide) | exact absurd hp2 (by norm_num)
    have hp2_list := primes_115_131 hp2_lo hp2_hi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
    rcases hp2_list with rfl | rfl
    · exact elim_113_127 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_113_131 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_p1_109 {m p2 p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 109 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 109 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {109, p2, p3, p4, p5}) : False := by
  by_cases h2_cut : 139 ≤ p2
  · have h3_cut : 141 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_cut h23) (by norm_num) hp3_o
    have h4_cut : 143 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 145 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h2_cut h3_cut h4_cut h5_cut (by norm_num)
  · have hp2_lo : 111 ≤ p2 := odd_ge_of_gt h12 (by norm_num) hp2_o
    have hp2_hi : p2 ≤ 137 := by
      omega
    have hp2_list := primes_111_137 hp2_lo hp2_hi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
    rcases hp2_list with rfl | rfl | rfl | rfl
    · exact elim_109_113 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_109_127 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_109_131 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_109_137 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_p1_107 {m p2 p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 107 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 107 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {107, p2, p3, p4, p5}) : False := by
  by_cases h2_cut : 139 ≤ p2
  · have h3_cut : 141 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_cut h23) (by norm_num) hp3_o
    have h4_cut : 143 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 145 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h2_cut h3_cut h4_cut h5_cut (by norm_num)
  · have hp2_lo : 109 ≤ p2 := odd_ge_of_gt h12 (by norm_num) hp2_o
    have hp2_hi : p2 ≤ 137 := by
      omega
    have hp2_list := primes_109_137 hp2_lo hp2_hi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
    rcases hp2_list with rfl | rfl | rfl | rfl | rfl
    · exact elim_107_109 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_113 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_127 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_131 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_107_137 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_p1_103 {m p2 p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 103 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 103 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {103, p2, p3, p4, p5}) : False := by
  by_cases h2_cut : 149 ≤ p2
  · have h3_cut : 151 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_cut h23) (by norm_num) hp3_o
    have h4_cut : 153 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by norm_num) hp4_o
    have h5_cut : 155 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by norm_num) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h2_cut h3_cut h4_cut h5_cut (by norm_num)
  · have hp2_lo : 105 ≤ p2 := odd_ge_of_gt h12 (by norm_num) hp2_o
    have hp2_hi : p2 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h2e : p2 % 2 = 1 := hp2_o
      have h_le : p2 < 149 := Nat.lt_of_not_ge h2_cut
      interval_cases p2 <;> first | exact absurd h2e (by decide) | exact absurd hp2 (by norm_num)
    have hp2_list := primes_105_139 hp2_lo hp2_hi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
    rcases hp2_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_103_107 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_109 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_113 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_127 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_131 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_137 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_103_139 hm0 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma primes_103_113 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma ge_1511_of_gt_1499 {q : ℕ} (hq : q.Prime) (h : 1499 < q) : 1511 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma ge_1523_of_gt_1511 {q : ℕ} (hq : q.Prime) (h : 1511 < q) : 1523 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma ge_1531_of_gt_1523 {q : ℕ} (hq : q.Prime) (h : 1523 < q) : 1531 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

/-- Subcase `p1 = 29` (`ω(m) = 5`): every other prime factor satisfies `379 ≤ q`, and some prime `q ≠ 29` satisfies `q ≤ 1493`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1493) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `31 ≤ p1 ≤ 47` (`ω(m) = 5`): smallest prime factor in `{31, 37, 41, 43, 47}`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    (∀ p : ℕ, p.Prime → p ∣ m → 31 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 47) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `53 ≤ p1 ≤ 101` (`ω(m) = 5`): smallest prime factor in `{53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101}`. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    (∀ p : ℕ, p.Prime → p ∣ m → 53 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 101) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 m hodd hc5 hge29 hle113 hm3 hm7 h841 _h6889
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2) :=
    fun q hq hq3 hbad => not_dvd_sigma_euler27 q hq hq3 hm0 heq hbad
  obtain ⟨p1, p2, p3, p4, p5, h12, h23, h34, h45, hp1, hp2, hp3, hp4, hp5, h1d, h2d, h3d, h4d, h5d, hpf⟩ :=
    omega5_decompose hm0 hc5
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp1_o := hodd_p hp1 h1d
  have hp2_o := hodd_p hp2 h2d
  have hp3_o := hodd_p hp3 h3d
  have hp4_o := hodd_p hp4 h4d
  have hp5_o := hodd_p hp5 h5d
  have hp1_ge : 29 ≤ p1 := hge29 p1 hp1 h1d
  have hp1_le : p1 ≤ 113 := by
    obtain ⟨q, hqp, hqd, hq113⟩ := hle113
    have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl <;> linarith only [h12, h23, h34, h45, hq113]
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
          exact ((by norm_num : Nat.Prime 29).pow_dvd_iff_le_factorization hm0).mp h841d
        have hl29 : 732541 * 29 ^ (2 * m.factorization 29) ≤ 707281 * sigma 1 (29 ^ (2 * m.factorization 29)) := by
          have h := sigma_p2e_lower (by norm_num : Nat.Prime 29) he29
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
          norm_num at h ⊢; exact h
        have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
        rw [hpf] at hqm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
        have heq_f : ∀ r, r.Prime → r ∣ m → 1 ≤ m.factorization r := fun r hr hrd =>
          (hr.dvd_iff_one_le_factorization hm0).mp hrd
        obtain ⟨hmsq, hs0⟩ := factor_m5 hm0 hp1 hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
        have h_triv : ∀ r : ℕ, r ≠ 0 → 1 * r ^ (2 * m.factorization r) ≤ 1 * sigma 1 (r ^ (2 * m.factorization r)) := by
          intro r hr; simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hr)
        have hlq := lo_mono hqp (heq_f q hqp hqd) hq373
        rcases hqm with rfl | rfl | rfl | rfl | rfl
        · exact hq29 rfl
        · have hL := lo_step (lo_step (lo_step (lo_step hl29 hlq) (h_triv p3 hp3.ne_zero)) (h_triv p4 hp4.ne_zero)) (h_triv p5 hp5.ne_zero)
          rw [← hmsq, ← hs0] at hL
          exact elim_lower27 (by positivity) heq hm0 hL (by norm_num)
        · have hL := lo_step (lo_step (lo_step (lo_step hl29 (h_triv p2 hp2.ne_zero)) hlq) (h_triv p4 hp4.ne_zero)) (h_triv p5 hp5.ne_zero)
          rw [← hmsq, ← hs0] at hL
          exact elim_lower27 (by positivity) heq hm0 hL (by norm_num)
        · have hL := lo_step (lo_step (lo_step (lo_step hl29 (h_triv p2 hp2.ne_zero)) (h_triv p3 hp3.ne_zero)) hlq) (h_triv p5 hp5.ne_zero)
          rw [← hmsq, ← hs0] at hL
          exact elim_lower27 (by positivity) heq hm0 hL (by norm_num)
        · have hL := lo_step (lo_step (lo_step (lo_step hl29 (h_triv p2 hp2.ne_zero)) (h_triv p3 hp3.ne_zero)) (h_triv p4 hp4.ne_zero)) hlq
          rw [← hmsq, ← hs0] at hL
          exact elim_lower27 (by positivity) heq hm0 hL (by norm_num)
    have hq_1493 : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1493 := by
      by_contra hnone; push Not at hnone
      have hp2_gt : 1499 ≤ p2 := by
        have h1494 : 1494 ≤ p2 := hnone p2 hp2 h2d h12.ne'
        have h1495 : 1495 ≤ p2 := by omega
        by_contra hlt; push Not at hlt
        interval_cases p2 <;> first | exact absurd hp2_o (by decide) | exact absurd hp2 (by norm_num)
      have hp3_gt : 1511 ≤ p3 := ge_1511_of_gt_1499 hp3 (lt_of_le_of_lt hp2_gt h23)
      have hp4_gt : 1523 ≤ p4 := ge_1523_of_gt_1511 hp4 (lt_of_le_of_lt hp3_gt h34)
      have hp5_gt : 1531 ≤ p5 := ge_1531_of_gt_1523 hp5 (lt_of_le_of_lt hp4_gt h45)
      exact elim_upper_m5 hm0 heq (by norm_num) hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl hp2_gt hp3_gt hp4_gt hp5_gt (by norm_num)
    exact h1 m hodd hc5 h29d h841d hge379 hq_1493 hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · have hp1_31 : 31 ≤ p1 := by omega
    by_cases h47 : p1 ≤ 47
    · have hge31 : ∀ p : ℕ, p.Prime → p ∣ m → 31 ≤ p := by
        intro p hpp hpd
        have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpd, hm0⟩
        rw [hpf] at hpm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
        rcases hpm with rfl | rfl | rfl | rfl | rfl <;> omega
      exact h2 m hodd hc5 hge31 ⟨p1, hp1, h1d, h47⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
    · have hp1_53 : 53 ≤ p1 := by
        have h49 : 49 ≤ p1 := by omega
        by_contra hlt; push Not at hlt
        interval_cases p1 <;> first | exact absurd hp1_o (by decide) | exact absurd hp1 (by norm_num)
      by_cases h101 : p1 ≤ 101
      · have hge53 : ∀ p : ℕ, p.Prime → p ∣ m → 53 ≤ p := by
          intro p hpp hpd
          have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpd, hm0⟩
          rw [hpf] at hpm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
          rcases hpm with rfl | rfl | rfl | rfl | rfl <;> omega
        exact h3 m hodd hc5 hge53 ⟨p1, hp1, h1d, h101⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · have hp1_103 : 103 ≤ p1 := by omega
        have hp1_list := primes_103_113 hp1_103 hp1_le hp1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_list
        rcases hp1_list with rfl | rfl | rfl | rfl
        · exact elim_p1_103 hm0 heq hs_e hs3 h12 h23 h34 h45 hp2 hp3 hp4 hp5 hp2_o hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
        · exact elim_p1_107 hm0 heq hs_e hs3 h12 h23 h34 h45 hp2 hp3 hp4 hp5 hp2_o hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
        · exact elim_p1_109 hm0 heq hs_e hs3 h12 h23 h34 h45 hp2 hp3 hp4 hp5 hp2_o hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
        · exact elim_p1_113 hm0 heq hs_e hs3 h12 h23 h34 h45 hp2 hp3 hp4 hp5 hp2_o hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
