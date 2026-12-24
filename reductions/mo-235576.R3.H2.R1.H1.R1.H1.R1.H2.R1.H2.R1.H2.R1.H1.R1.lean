import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Eliminating 7-prime cofactors in `7^2 | b, ~11 | b, 13^2 | b` except two tight `[7, 13, 17, 19, ...]` families

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1`:
1. Proves the universal Euler obstruction `¬ q ∣ σ(b^2)` for any prime `q ≠ 2` with
   `(3 : ZMod q) ^ ((q - 1) / 2) ≠ 1`.
2. Eliminates `¬ 17 ∣ b ∧ 19 ∣ b ∧ 23 ∣ b` completely.
3. Eliminates all `17 ∣ b` subcases except:
   - `H1`: `b.primeFactors = {7, 13, 17, 19, 23, 83, q}` with `131357 ≤ q ≤ 148060`;
   - `H2`: `b.primeFactors = {7, 13, 17, 19, 31, 43, q}` with `3847 ≤ q ≤ 3853`.
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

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

private lemma not_dvd_sigma_euler3 {b : ℕ} (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hbad : (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1) : ¬ q ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have : Fact q.Prime := ⟨hq⟩
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  have hnat : 3 * b ^ 2 = 1 + q * (2 * k) := by
    rw [hk] at heq; zify [h3b1] at heq ⊢; linarith only [heq]
  have h3b : (3 : ZMod q) * (b : ZMod q) ^ 2 = 1 := by
    have hz := congrArg (Nat.cast : ℕ → ZMod q) hnat
    push_cast at hz
    simpa using hz
  have hbz : (b : ZMod q) ≠ 0 := fun hb => by rw [hb] at h3b; simp at h3b
  have hflt : (b : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hbz
  have hodd_q : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  have h2k : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hpow := congrArg (fun x : ZMod q => x ^ ((q - 1) / 2)) h3b
  rw [mul_pow, ← pow_mul, h2k, hflt, mul_one, one_pow] at hpow
  exact hbad hpow

private lemma euler_bad_29 : (3 : ZMod 29) ^ ((29 - 1) / 2) ≠ 1 := by
  have : NeZero 29 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 29) ^ 2 = (9 : ZMod 29) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 29 = 9)
  have p_4 : (3 : ZMod 29) ^ 4 = (23 : ZMod 29) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 29 = 23)
  have p_8 : (3 : ZMod 29) ^ 8 = (7 : ZMod 29) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (23 * 23) % 29 = 7)
  have hval : (3 : ZMod 29) ^ ((29 - 1) / 2) = (28 : ZMod 29) := by
    rw [show (29 - 1) / 2 = 2 + 4 + 8 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_4]
    rw [p_8]
    rw [show (9 : ZMod 29) * (23 : ZMod 29) = (4 : ZMod 29) from zmul_step (by norm_num : (9 * 23) % 29 = 4)]
    rw [show (4 : ZMod 29) * (7 : ZMod 29) = (28 : ZMod 29) from zmul_step (by norm_num : (4 * 7) % 29 = 28)]
  intro h; rw [hval] at h
  change ((28 : ℕ) : ZMod 29) = ((1 : ℕ) : ZMod 29) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_151 : (3 : ZMod 151) ^ ((151 - 1) / 2) ≠ 1 := by
  have : NeZero 151 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 151) ^ 2 = (9 : ZMod 151) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 151 = 9)
  have p_4 : (3 : ZMod 151) ^ 4 = (81 : ZMod 151) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 151 = 81)
  have p_8 : (3 : ZMod 151) ^ 8 = (68 : ZMod 151) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 151 = 68)
  have p_16 : (3 : ZMod 151) ^ 16 = (94 : ZMod 151) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (68 * 68) % 151 = 94)
  have p_32 : (3 : ZMod 151) ^ 32 = (78 : ZMod 151) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (94 * 94) % 151 = 78)
  have p_64 : (3 : ZMod 151) ^ 64 = (44 : ZMod 151) := by
    rw [show 64 = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by norm_num : (78 * 78) % 151 = 44)
  have hval : (3 : ZMod 151) ^ ((151 - 1) / 2) = (150 : ZMod 151) := by
    rw [show (151 - 1) / 2 = 1 + 2 + 8 + 64 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_8]
    rw [p_64]
    rw [show (3 : ZMod 151) * (9 : ZMod 151) = (27 : ZMod 151) from zmul_step (by norm_num : (3 * 9) % 151 = 27)]
    rw [show (27 : ZMod 151) * (68 : ZMod 151) = (24 : ZMod 151) from zmul_step (by norm_num : (27 * 68) % 151 = 24)]
    rw [show (24 : ZMod 151) * (44 : ZMod 151) = (150 : ZMod 151) from zmul_step (by norm_num : (24 * 44) % 151 = 150)]
  intro h; rw [hval] at h
  change ((150 : ℕ) : ZMod 151) = ((1 : ℕ) : ZMod 151) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_701 : (3 : ZMod 701) ^ ((701 - 1) / 2) ≠ 1 := by
  have : NeZero 701 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 701) ^ 2 = (9 : ZMod 701) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 701 = 9)
  have p_4 : (3 : ZMod 701) ^ 4 = (81 : ZMod 701) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 701 = 81)
  have p_8 : (3 : ZMod 701) ^ 8 = (252 : ZMod 701) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 701 = 252)
  have p_16 : (3 : ZMod 701) ^ 16 = (414 : ZMod 701) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (252 * 252) % 701 = 414)
  have p_32 : (3 : ZMod 701) ^ 32 = (352 : ZMod 701) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (414 * 414) % 701 = 352)
  have p_64 : (3 : ZMod 701) ^ 64 = (528 : ZMod 701) := by
    rw [show 64 = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by norm_num : (352 * 352) % 701 = 528)
  have p_128 : (3 : ZMod 701) ^ 128 = (487 : ZMod 701) := by
    rw [show 128 = 64 + 64 by rfl, pow_add, p_64]
    exact zmul_step (by norm_num : (528 * 528) % 701 = 487)
  have p_256 : (3 : ZMod 701) ^ 256 = (231 : ZMod 701) := by
    rw [show 256 = 128 + 128 by rfl, pow_add, p_128]
    exact zmul_step (by norm_num : (487 * 487) % 701 = 231)
  have hval : (3 : ZMod 701) ^ ((701 - 1) / 2) = (700 : ZMod 701) := by
    rw [show (701 - 1) / 2 = 2 + 4 + 8 + 16 + 64 + 256 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_4]
    rw [p_8]
    rw [p_16]
    rw [p_64]
    rw [p_256]
    rw [show (9 : ZMod 701) * (81 : ZMod 701) = (28 : ZMod 701) from zmul_step (by norm_num : (9 * 81) % 701 = 28)]
    rw [show (28 : ZMod 701) * (252 : ZMod 701) = (46 : ZMod 701) from zmul_step (by norm_num : (28 * 252) % 701 = 46)]
    rw [show (46 : ZMod 701) * (414 : ZMod 701) = (117 : ZMod 701) from zmul_step (by norm_num : (46 * 414) % 701 = 117)]
    rw [show (117 : ZMod 701) * (528 : ZMod 701) = (88 : ZMod 701) from zmul_step (by norm_num : (117 * 528) % 701 = 88)]
    rw [show (88 : ZMod 701) * (231 : ZMod 701) = (700 : ZMod 701) from zmul_step (by norm_num : (88 * 231) % 701 = 700)]
  intro h; rw [hval] at h
  change ((700 : ℕ) : ZMod 701) = ((1 : ℕ) : ZMod 701) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_2801 : (3 : ZMod 2801) ^ ((2801 - 1) / 2) ≠ 1 := by
  have : NeZero 2801 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 2801) ^ 2 = (9 : ZMod 2801) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 2801 = 9)
  have p_4 : (3 : ZMod 2801) ^ 4 = (81 : ZMod 2801) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 2801 = 81)
  have p_8 : (3 : ZMod 2801) ^ 8 = (959 : ZMod 2801) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 2801 = 959)
  have p_16 : (3 : ZMod 2801) ^ 16 = (953 : ZMod 2801) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (959 * 959) % 2801 = 953)
  have p_32 : (3 : ZMod 2801) ^ 32 = (685 : ZMod 2801) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (953 * 953) % 2801 = 685)
  have p_64 : (3 : ZMod 2801) ^ 64 = (1458 : ZMod 2801) := by
    rw [show 64 = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by norm_num : (685 * 685) % 2801 = 1458)
  have p_128 : (3 : ZMod 2801) ^ 128 = (2606 : ZMod 2801) := by
    rw [show 128 = 64 + 64 by rfl, pow_add, p_64]
    exact zmul_step (by norm_num : (1458 * 1458) % 2801 = 2606)
  have p_256 : (3 : ZMod 2801) ^ 256 = (1612 : ZMod 2801) := by
    rw [show 256 = 128 + 128 by rfl, pow_add, p_128]
    exact zmul_step (by norm_num : (2606 * 2606) % 2801 = 1612)
  have p_512 : (3 : ZMod 2801) ^ 512 = (2017 : ZMod 2801) := by
    rw [show 512 = 256 + 256 by rfl, pow_add, p_256]
    exact zmul_step (by norm_num : (1612 * 1612) % 2801 = 2017)
  have p_1024 : (3 : ZMod 2801) ^ 1024 = (1237 : ZMod 2801) := by
    rw [show 1024 = 512 + 512 by rfl, pow_add, p_512]
    exact zmul_step (by norm_num : (2017 * 2017) % 2801 = 1237)
  have hval : (3 : ZMod 2801) ^ ((2801 - 1) / 2) = (2800 : ZMod 2801) := by
    rw [show (2801 - 1) / 2 = 8 + 16 + 32 + 64 + 256 + 1024 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [p_64]
    rw [p_256]
    rw [p_1024]
    rw [show (959 : ZMod 2801) * (953 : ZMod 2801) = (801 : ZMod 2801) from zmul_step (by norm_num : (959 * 953) % 2801 = 801)]
    rw [show (801 : ZMod 2801) * (685 : ZMod 2801) = (2490 : ZMod 2801) from zmul_step (by norm_num : (801 * 685) % 2801 = 2490)]
    rw [show (2490 : ZMod 2801) * (1458 : ZMod 2801) = (324 : ZMod 2801) from zmul_step (by norm_num : (2490 * 1458) % 2801 = 324)]
    rw [show (324 : ZMod 2801) * (1612 : ZMod 2801) = (1302 : ZMod 2801) from zmul_step (by norm_num : (324 * 1612) % 2801 = 1302)]
    rw [show (1302 : ZMod 2801) * (1237 : ZMod 2801) = (2800 : ZMod 2801) from zmul_step (by norm_num : (1302 * 1237) % 2801 = 2800)]
  intro h; rw [hval] at h
  change ((2800 : ℕ) : ZMod 2801) = ((1 : ℕ) : ZMod 2801) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_30941 : (3 : ZMod 30941) ^ ((30941 - 1) / 2) ≠ 1 := by
  have : NeZero 30941 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 30941) ^ 2 = (9 : ZMod 30941) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 30941 = 9)
  have p_4 : (3 : ZMod 30941) ^ 4 = (81 : ZMod 30941) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 30941 = 81)
  have p_8 : (3 : ZMod 30941) ^ 8 = (6561 : ZMod 30941) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 30941 = 6561)
  have p_16 : (3 : ZMod 30941) ^ 16 = (7790 : ZMod 30941) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (6561 * 6561) % 30941 = 7790)
  have p_32 : (3 : ZMod 30941) ^ 32 = (8799 : ZMod 30941) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (7790 * 7790) % 30941 = 8799)
  have p_64 : (3 : ZMod 30941) ^ 64 = (8019 : ZMod 30941) := by
    rw [show 64 = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by norm_num : (8799 * 8799) % 30941 = 8019)
  have p_128 : (3 : ZMod 30941) ^ 128 = (8963 : ZMod 30941) := by
    rw [show 128 = 64 + 64 by rfl, pow_add, p_64]
    exact zmul_step (by norm_num : (8019 * 8019) % 30941 = 8963)
  have p_256 : (3 : ZMod 30941) ^ 256 = (12533 : ZMod 30941) := by
    rw [show 256 = 128 + 128 by rfl, pow_add, p_128]
    exact zmul_step (by norm_num : (8963 * 8963) % 30941 = 12533)
  have p_512 : (3 : ZMod 30941) ^ 512 = (19573 : ZMod 30941) := by
    rw [show 512 = 256 + 256 by rfl, pow_add, p_256]
    exact zmul_step (by norm_num : (12533 * 12533) % 30941 = 19573)
  have p_1024 : (3 : ZMod 30941) ^ 1024 = (21808 : ZMod 30941) := by
    rw [show 1024 = 512 + 512 by rfl, pow_add, p_512]
    exact zmul_step (by norm_num : (19573 * 19573) % 30941 = 21808)
  have p_2048 : (3 : ZMod 30941) ^ 2048 = (25694 : ZMod 30941) := by
    rw [show 2048 = 1024 + 1024 by rfl, pow_add, p_1024]
    exact zmul_step (by norm_num : (21808 * 21808) % 30941 = 25694)
  have p_4096 : (3 : ZMod 30941) ^ 4096 = (24460 : ZMod 30941) := by
    rw [show 4096 = 2048 + 2048 by rfl, pow_add, p_2048]
    exact zmul_step (by norm_num : (25694 * 25694) % 30941 = 24460)
  have p_8192 : (3 : ZMod 30941) ^ 8192 = (16424 : ZMod 30941) := by
    rw [show 8192 = 4096 + 4096 by rfl, pow_add, p_4096]
    exact zmul_step (by norm_num : (24460 * 24460) % 30941 = 16424)
  have hval : (3 : ZMod 30941) ^ ((30941 - 1) / 2) = (30940 : ZMod 30941) := by
    rw [show (30941 - 1) / 2 = 2 + 4 + 8 + 32 + 64 + 1024 + 2048 + 4096 + 8192 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_4]
    rw [p_8]
    rw [p_32]
    rw [p_64]
    rw [p_1024]
    rw [p_2048]
    rw [p_4096]
    rw [p_8192]
    rw [show (9 : ZMod 30941) * (81 : ZMod 30941) = (729 : ZMod 30941) from zmul_step (by norm_num : (9 * 81) % 30941 = 729)]
    rw [show (729 : ZMod 30941) * (6561 : ZMod 30941) = (18055 : ZMod 30941) from zmul_step (by norm_num : (729 * 6561) % 30941 = 18055)]
    rw [show (18055 : ZMod 30941) * (8799 : ZMod 30941) = (14851 : ZMod 30941) from zmul_step (by norm_num : (18055 * 8799) % 30941 = 14851)]
    rw [show (14851 : ZMod 30941) * (8019 : ZMod 30941) = (29201 : ZMod 30941) from zmul_step (by norm_num : (14851 * 8019) % 30941 = 29201)]
    rw [show (29201 : ZMod 30941) * (21808 : ZMod 30941) = (18687 : ZMod 30941) from zmul_step (by norm_num : (29201 * 21808) % 30941 = 18687)]
    rw [show (18687 : ZMod 30941) * (25694 : ZMod 30941) = (1340 : ZMod 30941) from zmul_step (by norm_num : (18687 * 25694) % 30941 = 1340)]
    rw [show (1340 : ZMod 30941) * (24460 : ZMod 30941) = (9881 : ZMod 30941) from zmul_step (by norm_num : (1340 * 24460) % 30941 = 9881)]
    rw [show (9881 : ZMod 30941) * (16424 : ZMod 30941) = (30940 : ZMod 30941) from zmul_step (by norm_num : (9881 * 16424) % 30941 = 30940)]
  intro h; rw [hval] at h
  change ((30940 : ℕ) : ZMod 30941) = ((1 : ℕ) : ZMod 30941) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_3500201 : (3 : ZMod 3500201) ^ ((3500201 - 1) / 2) ≠ 1 := by
  have : NeZero 3500201 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 3500201) ^ 2 = (9 : ZMod 3500201) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 3500201 = 9)
  have p_4 : (3 : ZMod 3500201) ^ 4 = (81 : ZMod 3500201) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 3500201 = 81)
  have p_8 : (3 : ZMod 3500201) ^ 8 = (6561 : ZMod 3500201) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 3500201 = 6561)
  have p_16 : (3 : ZMod 3500201) ^ 16 = (1044309 : ZMod 3500201) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (6561 * 6561) % 3500201 = 1044309)
  have p_32 : (3 : ZMod 3500201) ^ 32 = (2660705 : ZMod 3500201) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (1044309 * 1044309) % 3500201 = 2660705)
  have p_64 : (3 : ZMod 3500201) ^ 64 = (2063470 : ZMod 3500201) := by
    rw [show 64 = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by norm_num : (2660705 * 2660705) % 3500201 = 2063470)
  have p_128 : (3 : ZMod 3500201) ^ 128 = (1429425 : ZMod 3500201) := by
    rw [show 128 = 64 + 64 by rfl, pow_add, p_64]
    exact zmul_step (by norm_num : (2063470 * 2063470) % 3500201 = 1429425)
  have p_256 : (3 : ZMod 3500201) ^ 256 = (2996272 : ZMod 3500201) := by
    rw [show 256 = 128 + 128 by rfl, pow_add, p_128]
    exact zmul_step (by norm_num : (1429425 * 1429425) % 3500201 = 2996272)
  have p_512 : (3 : ZMod 3500201) ^ 512 = (1354290 : ZMod 3500201) := by
    rw [show 512 = 256 + 256 by rfl, pow_add, p_256]
    exact zmul_step (by norm_num : (2996272 * 2996272) % 3500201 = 1354290)
  have p_1024 : (3 : ZMod 3500201) ^ 1024 = (3080502 : ZMod 3500201) := by
    rw [show 1024 = 512 + 512 by rfl, pow_add, p_512]
    exact zmul_step (by norm_num : (1354290 * 1354290) % 3500201 = 3080502)
  have p_2048 : (3 : ZMod 3500201) ^ 2048 = (3135477 : ZMod 3500201) := by
    rw [show 2048 = 1024 + 1024 by rfl, pow_add, p_1024]
    exact zmul_step (by norm_num : (3080502 * 3080502) % 3500201 = 3135477)
  have p_4096 : (3 : ZMod 3500201) ^ 4096 = (1957372 : ZMod 3500201) := by
    rw [show 4096 = 2048 + 2048 by rfl, pow_add, p_2048]
    exact zmul_step (by norm_num : (3135477 * 3135477) % 3500201 = 1957372)
  have p_8192 : (3 : ZMod 3500201) ^ 8192 = (2632789 : ZMod 3500201) := by
    rw [show 8192 = 4096 + 4096 by rfl, pow_add, p_4096]
    exact zmul_step (by norm_num : (1957372 * 1957372) % 3500201 = 2632789)
  have p_16384 : (3 : ZMod 3500201) ^ 16384 = (370784 : ZMod 3500201) := by
    rw [show 16384 = 8192 + 8192 by rfl, pow_add, p_8192]
    exact zmul_step (by norm_num : (2632789 * 2632789) % 3500201 = 370784)
  have p_32768 : (3 : ZMod 3500201) ^ 32768 = (3379979 : ZMod 3500201) := by
    rw [show 32768 = 16384 + 16384 by rfl, pow_add, p_16384]
    exact zmul_step (by norm_num : (370784 * 370784) % 3500201 = 3379979)
  have p_65536 : (3 : ZMod 3500201) ^ 65536 = (999355 : ZMod 3500201) := by
    rw [show 65536 = 32768 + 32768 by rfl, pow_add, p_32768]
    exact zmul_step (by norm_num : (3379979 * 3379979) % 3500201 = 999355)
  have p_131072 : (3 : ZMod 3500201) ^ 131072 = (1564896 : ZMod 3500201) := by
    rw [show 131072 = 65536 + 65536 by rfl, pow_add, p_65536]
    exact zmul_step (by norm_num : (999355 * 999355) % 3500201 = 1564896)
  have p_262144 : (3 : ZMod 3500201) ^ 262144 = (1362171 : ZMod 3500201) := by
    rw [show 262144 = 131072 + 131072 by rfl, pow_add, p_131072]
    exact zmul_step (by norm_num : (1564896 * 1564896) % 3500201 = 1362171)
  have p_524288 : (3 : ZMod 3500201) ^ 524288 = (780126 : ZMod 3500201) := by
    rw [show 524288 = 262144 + 262144 by rfl, pow_add, p_262144]
    exact zmul_step (by norm_num : (1362171 * 1362171) % 3500201 = 780126)
  have p_1048576 : (3 : ZMod 3500201) ^ 1048576 = (2627202 : ZMod 3500201) := by
    rw [show 1048576 = 524288 + 524288 by rfl, pow_add, p_524288]
    exact zmul_step (by norm_num : (780126 * 780126) % 3500201 = 2627202)
  have hval : (3 : ZMod 3500201) ^ ((3500201 - 1) / 2) = (3500200 : ZMod 3500201) := by
    rw [show (3500201 - 1) / 2 = 4 + 16 + 64 + 1024 + 4096 + 8192 + 32768 + 131072 + 524288 + 1048576 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_4]
    rw [p_16]
    rw [p_64]
    rw [p_1024]
    rw [p_4096]
    rw [p_8192]
    rw [p_32768]
    rw [p_131072]
    rw [p_524288]
    rw [p_1048576]
    rw [show (81 : ZMod 3500201) * (1044309 : ZMod 3500201) = (584205 : ZMod 3500201) from zmul_step (by norm_num : (81 * 1044309) % 3500201 = 584205)]
    rw [show (584205 : ZMod 3500201) * (2063470 : ZMod 3500201) = (2765945 : ZMod 3500201) from zmul_step (by norm_num : (584205 * 2063470) % 3500201 = 2765945)]
    rw [show (2765945 : ZMod 3500201) * (3080502 : ZMod 3500201) = (1812502 : ZMod 3500201) from zmul_step (by norm_num : (2765945 * 3080502) % 3500201 = 1812502)]
    rw [show (1812502 : ZMod 3500201) * (1957372 : ZMod 3500201) = (3434963 : ZMod 3500201) from zmul_step (by norm_num : (1812502 * 1957372) % 3500201 = 3434963)]
    rw [show (3434963 : ZMod 3500201) * (2632789 : ZMod 3500201) = (474489 : ZMod 3500201) from zmul_step (by norm_num : (3434963 * 2632789) % 3500201 = 474489)]
    rw [show (474489 : ZMod 3500201) * (3379979 : ZMod 3500201) = (2259340 : ZMod 3500201) from zmul_step (by norm_num : (474489 * 3379979) % 3500201 = 2259340)]
    rw [show (2259340 : ZMod 3500201) * (1564896 : ZMod 3500201) = (2094118 : ZMod 3500201) from zmul_step (by norm_num : (2259340 * 1564896) % 3500201 = 2094118)]
    rw [show (2094118 : ZMod 3500201) * (780126 : ZMod 3500201) = (2584731 : ZMod 3500201) from zmul_step (by norm_num : (2094118 * 780126) % 3500201 = 2584731)]
    rw [show (2584731 : ZMod 3500201) * (2627202 : ZMod 3500201) = (3500200 : ZMod 3500201) from zmul_step (by norm_num : (2584731 * 2627202) % 3500201 = 3500200)]
  intro h; rw [hval] at h
  change ((3500200 : ℕ) : ZMod 3500201) = ((1 : ℕ) : ZMod 3500201) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_5229043 : (3 : ZMod 5229043) ^ ((5229043 - 1) / 2) ≠ 1 := by
  have : NeZero 5229043 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 5229043) ^ 2 = (9 : ZMod 5229043) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 5229043 = 9)
  have p_4 : (3 : ZMod 5229043) ^ 4 = (81 : ZMod 5229043) := by
    rw [show 4 = 2 + 2 by rfl, pow_add, p_2]
    exact zmul_step (by norm_num : (9 * 9) % 5229043 = 81)
  have p_8 : (3 : ZMod 5229043) ^ 8 = (6561 : ZMod 5229043) := by
    rw [show 8 = 4 + 4 by rfl, pow_add, p_4]
    exact zmul_step (by norm_num : (81 * 81) % 5229043 = 6561)
  have p_16 : (3 : ZMod 5229043) ^ 16 = (1214377 : ZMod 5229043) := by
    rw [show 16 = 8 + 8 by rfl, pow_add, p_8]
    exact zmul_step (by norm_num : (6561 * 6561) % 5229043 = 1214377)
  have p_32 : (3 : ZMod 5229043) ^ 32 = (1104140 : ZMod 5229043) := by
    rw [show 32 = 16 + 16 by rfl, pow_add, p_16]
    exact zmul_step (by norm_num : (1214377 * 1214377) % 5229043 = 1104140)
  have p_64 : (3 : ZMod 5229043) ^ 64 = (5138408 : ZMod 5229043) := by
    rw [show 64 = 32 + 32 by rfl, pow_add, p_32]
    exact zmul_step (by norm_num : (1104140 * 1104140) % 5229043 = 5138408)
  have p_128 : (3 : ZMod 5229043) ^ 128 = (5105715 : ZMod 5229043) := by
    rw [show 128 = 64 + 64 by rfl, pow_add, p_64]
    exact zmul_step (by norm_num : (5138408 * 5138408) % 5229043 = 5105715)
  have p_256 : (3 : ZMod 5229043) ^ 256 = (3738540 : ZMod 5229043) := by
    rw [show 256 = 128 + 128 by rfl, pow_add, p_128]
    exact zmul_step (by norm_num : (5105715 * 5105715) % 5229043 = 3738540)
  have p_512 : (3 : ZMod 5229043) ^ 512 = (3671158 : ZMod 5229043) := by
    rw [show 512 = 256 + 256 by rfl, pow_add, p_256]
    exact zmul_step (by norm_num : (3738540 * 3738540) % 5229043 = 3671158)
  have p_1024 : (3 : ZMod 5229043) ^ 1024 = (2884248 : ZMod 5229043) := by
    rw [show 1024 = 512 + 512 by rfl, pow_add, p_512]
    exact zmul_step (by norm_num : (3671158 * 3671158) % 5229043 = 2884248)
  have p_2048 : (3 : ZMod 5229043) ^ 2048 = (2016804 : ZMod 5229043) := by
    rw [show 2048 = 1024 + 1024 by rfl, pow_add, p_1024]
    exact zmul_step (by norm_num : (2884248 * 2884248) % 5229043 = 2016804)
  have p_4096 : (3 : ZMod 5229043) ^ 4096 = (3612178 : ZMod 5229043) := by
    rw [show 4096 = 2048 + 2048 by rfl, pow_add, p_2048]
    exact zmul_step (by norm_num : (2016804 * 2016804) % 5229043 = 3612178)
  have p_8192 : (3 : ZMod 5229043) ^ 8192 = (2838461 : ZMod 5229043) := by
    rw [show 8192 = 4096 + 4096 by rfl, pow_add, p_4096]
    exact zmul_step (by norm_num : (3612178 * 3612178) % 5229043 = 2838461)
  have p_16384 : (3 : ZMod 5229043) ^ 16384 = (3684551 : ZMod 5229043) := by
    rw [show 16384 = 8192 + 8192 by rfl, pow_add, p_8192]
    exact zmul_step (by norm_num : (2838461 * 2838461) % 5229043 = 3684551)
  have p_32768 : (3 : ZMod 5229043) ^ 32768 = (2724765 : ZMod 5229043) := by
    rw [show 32768 = 16384 + 16384 by rfl, pow_add, p_16384]
    exact zmul_step (by norm_num : (3684551 * 3684551) % 5229043 = 2724765)
  have p_65536 : (3 : ZMod 5229043) ^ 65536 = (2640621 : ZMod 5229043) := by
    rw [show 65536 = 32768 + 32768 by rfl, pow_add, p_32768]
    exact zmul_step (by norm_num : (2724765 * 2724765) % 5229043 = 2640621)
  have p_131072 : (3 : ZMod 5229043) ^ 131072 = (2715571 : ZMod 5229043) := by
    rw [show 131072 = 65536 + 65536 by rfl, pow_add, p_65536]
    exact zmul_step (by norm_num : (2640621 * 2640621) % 5229043 = 2715571)
  have p_262144 : (3 : ZMod 5229043) ^ 262144 = (5216775 : ZMod 5229043) := by
    rw [show 262144 = 131072 + 131072 by rfl, pow_add, p_131072]
    exact zmul_step (by norm_num : (2715571 * 2715571) % 5229043 = 5216775)
  have p_524288 : (3 : ZMod 5229043) ^ 524288 = (4090620 : ZMod 5229043) := by
    rw [show 524288 = 262144 + 262144 by rfl, pow_add, p_262144]
    exact zmul_step (by norm_num : (5216775 * 5216775) % 5229043 = 4090620)
  have p_1048576 : (3 : ZMod 5229043) ^ 1048576 = (4306508 : ZMod 5229043) := by
    rw [show 1048576 = 524288 + 524288 by rfl, pow_add, p_524288]
    exact zmul_step (by norm_num : (4090620 * 4090620) % 5229043 = 4306508)
  have p_2097152 : (3 : ZMod 5229043) ^ 2097152 = (2245631 : ZMod 5229043) := by
    rw [show 2097152 = 1048576 + 1048576 by rfl, pow_add, p_1048576]
    exact zmul_step (by norm_num : (4306508 * 4306508) % 5229043 = 2245631)
  have hval : (3 : ZMod 5229043) ^ ((5229043 - 1) / 2) = (5229042 : ZMod 5229043) := by
    rw [show (5229043 - 1) / 2 = 1 + 8 + 16 + 32 + 64 + 128 + 1024 + 8192 + 16384 + 32768 + 65536 + 131072 + 262144 + 2097152 by rfl]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [p_64]
    rw [p_128]
    rw [p_1024]
    rw [p_8192]
    rw [p_16384]
    rw [p_32768]
    rw [p_65536]
    rw [p_131072]
    rw [p_262144]
    rw [p_2097152]
    rw [show (3 : ZMod 5229043) * (6561 : ZMod 5229043) = (19683 : ZMod 5229043) from zmul_step (by norm_num : (3 * 6561) % 5229043 = 19683)]
    rw [show (19683 : ZMod 5229043) * (1214377 : ZMod 5229043) = (626938 : ZMod 5229043) from zmul_step (by norm_num : (19683 * 1214377) % 5229043 = 626938)]
    rw [show (626938 : ZMod 5229043) * (1104140 : ZMod 5229043) = (1381937 : ZMod 5229043) from zmul_step (by norm_num : (626938 * 1104140) % 5229043 = 1381937)]
    rw [show (1381937 : ZMod 5229043) * (5138408 : ZMod 5229043) = (4636027 : ZMod 5229043) from zmul_step (by norm_num : (1381937 * 5138408) % 5229043 = 4636027)]
    rw [show (4636027 : ZMod 5229043) * (5105715 : ZMod 5229043) = (2081850 : ZMod 5229043) from zmul_step (by norm_num : (4636027 * 5105715) % 5229043 = 2081850)]
    rw [show (2081850 : ZMod 5229043) * (2884248 : ZMod 5229043) = (4102427 : ZMod 5229043) from zmul_step (by norm_num : (2081850 * 2884248) % 5229043 = 4102427)]
    rw [show (4102427 : ZMod 5229043) * (2838461 : ZMod 5229043) = (2271975 : ZMod 5229043) from zmul_step (by norm_num : (4102427 * 2838461) % 5229043 = 2271975)]
    rw [show (2271975 : ZMod 5229043) * (3684551 : ZMod 5229043) = (1445267 : ZMod 5229043) from zmul_step (by norm_num : (2271975 * 3684551) % 5229043 = 1445267)]
    rw [show (1445267 : ZMod 5229043) * (2724765 : ZMod 5229043) = (4966826 : ZMod 5229043) from zmul_step (by norm_num : (1445267 * 2724765) % 5229043 = 4966826)]
    rw [show (4966826 : ZMod 5229043) * (2640621 : ZMod 5229043) = (3699217 : ZMod 5229043) from zmul_step (by norm_num : (4966826 * 2640621) % 5229043 = 3699217)]
    rw [show (3699217 : ZMod 5229043) * (2715571 : ZMod 5229043) = (3274865 : ZMod 5229043) from zmul_step (by norm_num : (3699217 * 2715571) % 5229043 = 3274865)]
    rw [show (3274865 : ZMod 5229043) * (5216775 : ZMod 5229043) = (3922592 : ZMod 5229043) from zmul_step (by norm_num : (3274865 * 5216775) % 5229043 = 3922592)]
    rw [show (3922592 : ZMod 5229043) * (2245631 : ZMod 5229043) = (5229042 : ZMod 5229043) from zmul_step (by norm_num : (3922592 * 2245631) % 5229043 = 5229042)]
  intro h; rw [hval] at h
  change ((5229042 : ℕ) : ZMod 5229043) = ((1 : ℕ) : ZMod 5229043) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma dvd_sigma_of_factorization_eq {b p q k : ℕ} (hb0 : b ≠ 0) (hp : p.Prime)
    (hfa : b.factorization p = k) (hq : q ∣ sigma 1 (p ^ (2 * k))) : q ∣ sigma 1 (b ^ 2) := by
  let r := b / p ^ k
  have hbr : b = p ^ k * r := by
    dsimp [r]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd b p)).symm
  have hpnd : ¬ p ∣ r := by simpa [r, hfa] using Nat.not_dvd_ordCompl hp hb0
  have hcop2 : Nat.Coprime (p ^ (2 * k)) (r ^ 2) := by
    convert (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hbsq : b ^ 2 = p ^ (2 * k) * r ^ 2 := by rw [hbr]; ring
  rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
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

private lemma factor_b7 {b p0 p1 p2 p3 p4 p5 p6 : ℕ} (hb0 : b ≠ 0)
    (hpf : b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ))
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) :
    b ^ 2 = p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
      p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) *
      p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) *
      p6 ^ (2 * b.factorization p6) ∧
    sigma 1 (b ^ 2) = sigma 1 (p0 ^ (2 * b.factorization p0)) *
      sigma 1 (p1 ^ (2 * b.factorization p1)) * sigma 1 (p2 ^ (2 * b.factorization p2)) *
      sigma 1 (p3 ^ (2 * b.factorization p3)) * sigma 1 (p4 ^ (2 * b.factorization p4)) *
      sigma 1 (p5 ^ (2 * b.factorization p5)) * sigma 1 (p6 ^ (2 * b.factorization p6)) := by
  have hb_prod : b = ∏ p ∈ b.primeFactors, p ^ (b.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hb0).symm
  have h10 : p0 ∉ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
  have h11 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
  have h12' : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
  have h13 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
  have h14 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
  have h15 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
  rw [hpf, Finset.prod_insert h10, Finset.prod_insert h11, Finset.prod_insert h12',
    Finset.prod_insert h13, Finset.prod_insert h14, Finset.prod_insert h15,
    Finset.prod_singleton] at hb_prod
  have hbsq : b ^ 2 = p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
      p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) *
      p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) *
      p6 ^ (2 * b.factorization p6) := by
    conv_lhs => rw [hb_prod]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2, ← mul_assoc]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have hsig : sigma 1 (b ^ 2) = sigma 1 (p0 ^ (2 * b.factorization p0)) *
      sigma 1 (p1 ^ (2 * b.factorization p1)) * sigma 1 (p2 ^ (2 * b.factorization p2)) *
      sigma 1 (p3 ^ (2 * b.factorization p3)) * sigma 1 (p4 ^ (2 * b.factorization p4)) *
      sigma 1 (p5 ^ (2 * b.factorization p5)) * sigma 1 (p6 ^ (2 * b.factorization p6)) := by
    rw [hbsq]
    have hc0 : Nat.Coprime (p0 ^ (2 * b.factorization p0))
        (p1 ^ (2 * b.factorization p1) * p2 ^ (2 * b.factorization p2) *
         p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4) *
         p5 ^ (2 * b.factorization p5) * p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (Nat.Coprime.mul_right
          (hcop hp0 hp1 h01 _ _) (hcop hp0 hp2 (by omega) _ _))
          (hcop hp0 hp3 (by omega) _ _)) (hcop hp0 hp4 (by omega) _ _))
          (hcop hp0 hp5 (by omega) _ _)) (hcop hp0 hp6 (by omega) _ _)
    have hc1 : Nat.Coprime (p1 ^ (2 * b.factorization p1))
        (p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) *
         p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) *
         p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 (by omega) _ _))
          (hcop hp1 hp4 (by omega) _ _)) (hcop hp1 hp5 (by omega) _ _))
          (hcop hp1 hp6 (by omega) _ _)
    have hc2 : Nat.Coprime (p2 ^ (2 * b.factorization p2))
        (p3 ^ (2 * b.factorization p3) * p4 ^ (2 * b.factorization p4) *
         p5 ^ (2 * b.factorization p5) * p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 (by omega) _ _))
        (hcop hp2 hp5 (by omega) _ _)) (hcop hp2 hp6 (by omega) _ _)
    have hc3 : Nat.Coprime (p3 ^ (2 * b.factorization p3))
        (p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) *
         p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 (by omega) _ _)) (hcop hp3 hp6 (by omega) _ _)
    have hc4 : Nat.Coprime (p4 ^ (2 * b.factorization p4))
        (p5 ^ (2 * b.factorization p5) * p6 ^ (2 * b.factorization p6)) :=
      Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 (by omega) _ _)
    have hc5 : Nat.Coprime (p5 ^ (2 * b.factorization p5)) (p6 ^ (2 * b.factorization p6)) :=
      hcop hp5 hp6 h56 _ _
    simp only [mul_assoc]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc0),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc1),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc2),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc3),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using hc4),
      isMultiplicative_sigma.map_mul_of_coprime hc5]
  exact ⟨hbsq, hsig⟩

private lemma omega7_decompose {b : ℕ} (hcard : b.primeFactors.card = 7) :
    ∃ p0 p1 p2 p3 p4 p5 p6 : ℕ,
      p0 < p1 ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p0.Prime ∧ p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p0 ∣ b ∧ p1 ∣ b ∧ p2 ∣ b ∧ p3 ∣ b ∧ p4 ∣ b ∧ p5 ∣ b ∧ p6 ∣ b ∧
      b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := b.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 7 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := b.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := b.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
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
    have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
      (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
    have h12 : p1 < p2 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
    have h23 : p2 < p3 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
    have h34 : p3 < p4 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
    have h45 : p4 < p5 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p5 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
    have h56 : p5 < p6 := lt_of_le_of_ne
      ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).2).1 p6 (by simp))
      (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).2).1 (by simp [h]))
    have hmem : ∀ q, q ∈ ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ b.primeFactors := by
      intro q
      have hs : q ∈ b.primeFactors ↔ q ∈ [p0, p1, p2, p3, p4, p5, p6] := by
        rw [← hL, Finset.mem_sort (r := (· ≤ ·))]
      rw [hs]; simp [Finset.mem_insert, eq_comm]
    have hpf_eq : b.primeFactors = ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
      Finset.ext fun q => (hmem q).symm
    have hpr : ∀ q ∈ ({p0, p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ b := fun q hq =>
      ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq),
       Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
    have h0 := hpr p0 (by simp); have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp)
    have h3 := hpr p3 (by simp); have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp)
    have h6 := hpr p6 (by simp)
    exact ⟨p0, p1, p2, p3, p4, p5, p6, h01, h12, h23, h34, h45, h56,
      h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

private lemma elim_lower3 {b N D : ℕ} (hD : 0 < D) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb0 : b ≠ 0) (hL : N * b ^ 2 ≤ D * sigma 1 (b ^ 2)) (hND : 3 * D ≤ 2 * N) : False := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
  have h3b : 1 ≤ 3 * b ^ 2 := Nat.mul_pos (by norm_num) hb1
  have hlt : 2 * sigma 1 (b ^ 2) < 3 * b ^ 2 := by zify [h3b] at heq ⊢; linarith only [heq]
  have h1 : 2 * N * b ^ 2 ≤ D * (2 * sigma 1 (b ^ 2)) := by linarith only [hL]
  have h2 : D * (2 * sigma 1 (b ^ 2)) < D * (3 * b ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 3 * D * b ^ 2 ≤ 2 * N * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_upper3 {b N D : ℕ} (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hb0 : b ≠ 0) (hDb : D < b ^ 2) (hU : D * sigma 1 (b ^ 2) ≤ N * b ^ 2)
    (hND : 2 * N < 3 * D) : False := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
  have hb1 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb_pos
  have h3b : 1 ≤ 3 * b ^ 2 := Nat.mul_pos (by norm_num) hb1
  have h1 : D * (2 * sigma 1 (b ^ 2)) ≤ 2 * N * b ^ 2 := by linarith only [hU]
  have h2 : 2 * N * b ^ 2 + b ^ 2 ≤ 3 * D * b ^ 2 := by
    calc 2 * N * b ^ 2 + b ^ 2 = (2 * N + 1) * b ^ 2 := by ring
      _ ≤ 3 * D * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hND
  have h3 : D * (2 * sigma 1 (b ^ 2)) + D = 3 * D * b ^ 2 := by
    rw [heq]; zify [h3b]; ring
  linarith only [h1, h2, h3, hDb]

private lemma elim_upper_b7 {b p0 p1 p2 p3 p4 p5 p6 q0 q1 q2 q3 q4 q5 q6 : ℕ} (hb0 : b ≠ 0)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : b.primeFactors = {p0, p1, p2, p3, p4, p5, p6})
    (hq0 : 1 < q0) (hq1 : 1 < q1) (hq2 : 1 < q2) (hq3 : 1 < q3)
    (hq4 : 1 < q4) (hq5 : 1 < q5) (hq6 : 1 < q6)
    (hle0 : q0 ≤ p0) (hle1 : q1 ≤ p1) (hle2 : q2 ≤ p2) (hle3 : q3 ≤ p3)
    (hle4 : q4 ≤ p4) (hle5 : q5 ≤ p5) (hle6 : q6 ≤ p6)
    (hrat : 2 * (q0 * q1 * q2 * q3 * q4 * q5 * q6) <
      3 * ((q0 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1))) :
    False := by
  obtain ⟨hbsq, hs0⟩ := factor_b7 hb0 hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
  have hb_ge : ∀ {p : ℕ}, p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he0 := hb_ge hp0 (by rw [hpf]; simp)
  have he1 := hb_ge hp1 (by rw [hpf]; simp)
  have he2 := hb_ge hp2 (by rw [hpf]; simp)
  have he3 := hb_ge hp3 (by rw [hpf]; simp)
  have he4 := hb_ge hp4 (by rw [hpf]; simp)
  have he5 := hb_ge hp5 (by rw [hpf]; simp)
  have he6 := hb_ge hp6 (by rw [hpf]; simp)
  have hu0 := up_mono (e := b.factorization p0) hp0 hq0 hle0
  have hu1 := up_mono (e := b.factorization p1) hp1 hq1 hle1
  have hu2 := up_mono (e := b.factorization p2) hp2 hq2 hle2
  have hu3 := up_mono (e := b.factorization p3) hp3 hq3 hle3
  have hu4 := up_mono (e := b.factorization p4) hp4 hq4 hle4
  have hu5 := up_mono (e := b.factorization p5) hp5 hq5 hle5
  have hu6 := up_mono (e := b.factorization p6) hp6 hq6 hle6
  have hU := up_step (up_step (up_step (up_step (up_step (up_step hu0 hu1) hu2) hu3) hu4) hu5) hu6
  rw [← hbsq, ← hs0] at hU
  have h0p : q0 - 1 < p0 ^ (2 * b.factorization p0) :=
    lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
      (le_trans hle0 (Nat.le_self_pow (by linarith only [he0]) p0))
  have h1p : q1 - 1 ≤ p1 ^ (2 * b.factorization p1) :=
    le_trans (Nat.sub_le q1 1) (le_trans hle1 (Nat.le_self_pow (by linarith only [he1]) p1))
  have h2p : q2 - 1 ≤ p2 ^ (2 * b.factorization p2) :=
    le_trans (Nat.sub_le q2 1) (le_trans hle2 (Nat.le_self_pow (by linarith only [he2]) p2))
  have h3p : q3 - 1 ≤ p3 ^ (2 * b.factorization p3) :=
    le_trans (Nat.sub_le q3 1) (le_trans hle3 (Nat.le_self_pow (by linarith only [he3]) p3))
  have h4p : q4 - 1 ≤ p4 ^ (2 * b.factorization p4) :=
    le_trans (Nat.sub_le q4 1) (le_trans hle4 (Nat.le_self_pow (by linarith only [he4]) p4))
  have h5p : q5 - 1 ≤ p5 ^ (2 * b.factorization p5) :=
    le_trans (Nat.sub_le q5 1) (le_trans hle5 (Nat.le_self_pow (by linarith only [he5]) p5))
  have h6p : q6 - 1 ≤ p6 ^ (2 * b.factorization p6) :=
    le_trans (Nat.sub_le q6 1) (le_trans hle6 (Nat.le_self_pow (by linarith only [he6]) p6))
  have hDb : (q0 - 1) * (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) < b ^ 2 := by
    rw [hbsq]
    exact Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le
            (Nat.mul_lt_mul_of_lt_of_le
              (Nat.mul_lt_mul_of_lt_of_le h0p h1p (pow_pos hp1.pos _))
              h2p (pow_pos hp2.pos _))
            h3p (pow_pos hp3.pos _))
          h4p (pow_pos hp4.pos _))
        h5p (pow_pos hp5.pos _))
      h6p (pow_pos hp6.pos _)
  exact elim_upper3 heq hb0 hDb hU hrat

private lemma odd_ge_of_gt {a b : ℕ} (h : a < b) (ha : a % 2 = 1) (hb : b % 2 = 1) : a + 2 ≤ b := by
  omega

private lemma odd_le_of_not_le {a b : ℕ} (h : ¬ b ≤ a) (hb : b % 2 = 1) (ha : a % 2 = 1) : a ≤ b - 2 := by
  omega

private lemma close_lo5 {b p0 p1 p2 p3 p4 p5 p6 n0 d0 n1 d1 n2 d2 n3 d3 n4 d4 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : b.primeFactors = {p0, p1, p2, p3, p4, p5, p6})
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4)
    (hl0 : n0 * p0 ^ (2 * b.factorization p0) ≤ d0 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : n1 * p1 ^ (2 * b.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * b.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * b.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * b.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * b.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * b.factorization p4)))
    (hr_lo : 3 * (d0 * d1 * d2 * d3 * d4 * 1 * 1) ≤ 2 * (n0 * n1 * n2 * n3 * n4 * 1 * 1)) :
    False := by
  obtain ⟨hbsq, hs0⟩ := factor_b7 hb0 hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
  have hl5 : 1 * p5 ^ (2 * b.factorization p5) ≤ 1 * sigma 1 (p5 ^ (2 * b.factorization p5)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp5.ne_zero)
  have hl6 : 1 * p6 ^ (2 * b.factorization p6) ≤ 1 * sigma 1 (p6 ^ (2 * b.factorization p6)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp6.ne_zero)
  have hL := lo_step (lo_step (lo_step (lo_step (lo_step (lo_step hl0 hl1) hl2) hl3) hl4) hl5) hl6
  rw [← hbsq, ← hs0] at hL
  exact elim_lower3 (by positivity) heq hb0 hL hr_lo

private lemma close_lo6 {b p0 p1 p2 p3 p4 p5 p6 n0 d0 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 : ℕ}
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : b.primeFactors = {p0, p1, p2, p3, p4, p5, p6})
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5)
    (hl0 : n0 * p0 ^ (2 * b.factorization p0) ≤ d0 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : n1 * p1 ^ (2 * b.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * b.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * b.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * b.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * b.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * b.factorization p4)))
    (hl5 : n5 * p5 ^ (2 * b.factorization p5) ≤ d5 * sigma 1 (p5 ^ (2 * b.factorization p5)))
    (hr_lo : 3 * (d0 * d1 * d2 * d3 * d4 * d5 * 1) ≤ 2 * (n0 * n1 * n2 * n3 * n4 * n5 * 1)) :
    False := by
  obtain ⟨hbsq, hs0⟩ := factor_b7 hb0 hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
  have hl6 : 1 * p6 ^ (2 * b.factorization p6) ≤ 1 * sigma 1 (p6 ^ (2 * b.factorization p6)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp6.ne_zero)
  have hL := lo_step (lo_step (lo_step (lo_step (lo_step (lo_step hl0 hl1) hl2) hl3) hl4) hl5) hl6
  rw [← hbsq, ← hs0] at hL
  exact elim_lower3 (by positivity) heq hb0 hL hr_lo

private lemma close_mono_b7 {b p0 p1 p2 p3 p4 p5 p6 n0 d0 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 : ℕ}
    (Nlo Mup : ℕ)
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : b.primeFactors = {p0, p1, p2, p3, p4, p5, p6})
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5)
    (hq0 : 1 < p0) (hq1 : 1 < p1) (hq2 : 1 < p2) (hq3 : 1 < p3) (hq4 : 1 < p4) (hq5 : 1 < p5) (hM1 : 1 < Mup)
    (hl0 : n0 * p0 ^ (2 * b.factorization p0) ≤ d0 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : n1 * p1 ^ (2 * b.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * b.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * b.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * b.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * b.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * b.factorization p4)))
    (hl5 : n5 * p5 ^ (2 * b.factorization p5) ≤ d5 * sigma 1 (p5 ^ (2 * b.factorization p5)))
    (hsplit : p6 ≤ Nlo ∨ Mup ≤ p6)
    (hr_lo : 3 * (d0 * d1 * d2 * d3 * d4 * d5 * Nlo ^ 2) ≤
      2 * (n0 * n1 * n2 * n3 * n4 * n5 * (Nlo ^ 2 + Nlo + 1)))
    (hr_up : 2 * (p0 * p1 * p2 * p3 * p4 * p5 * Mup) <
      3 * ((p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (Mup - 1))) :
    False := by
  obtain ⟨hbsq, hs0⟩ := factor_b7 hb0 hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
  have hb_ge : ∀ {p : ℕ}, p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he6 : 1 ≤ b.factorization p6 := hb_ge hp6 (by rw [hpf]; simp)
  rcases hsplit with hlo | hup
  · have hl6 := lo_mono hp6 he6 hlo
    have hL := lo_step (lo_step (lo_step (lo_step (lo_step (lo_step hl0 hl1) hl2) hl3) hl4) hl5) hl6
    rw [← hbsq, ← hs0] at hL
    have hNlo : 0 < Nlo := lt_of_lt_of_le hp6.pos hlo
    exact elim_lower3 (by positivity) heq hb0 hL hr_lo
  · exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hq0 hq1 hq2 hq3 hq4 hq5 hM1 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hup hr_up

private lemma gap_31_37 {q : ℕ} (hq : q.Prime) : q ≤ 31 ∨ 37 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_37_41 {q : ℕ} (hq : q.Prime) : q ≤ 37 ∨ 41 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_43_47 {q : ℕ} (hq : q.Prime) : q ≤ 43 ∨ 47 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_47_53 {q : ℕ} (hq : q.Prime) : q ≤ 47 ∨ 53 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_53_59 {q : ℕ} (hq : q.Prime) : q ≤ 53 ∨ 59 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_61_67 {q : ℕ} (hq : q.Prime) : q ≤ 61 ∨ 67 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_67_71 {q : ℕ} (hq : q.Prime) : q ≤ 67 ∨ 71 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_71_73 {q : ℕ} (hq : q.Prime) : q ≤ 71 ∨ 73 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_73_79 {q : ℕ} (hq : q.Prime) : q ≤ 73 ∨ 79 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_79_83 {q : ℕ} (hq : q.Prime) : q ≤ 79 ∨ 83 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_83_89 {q : ℕ} (hq : q.Prime) : q ≤ 83 ∨ 89 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_89_97 {q : ℕ} (hq : q.Prime) : q ≤ 89 ∨ 97 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_97_101 {q : ℕ} (hq : q.Prime) : q ≤ 97 ∨ 101 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_101_103 {q : ℕ} (hq : q.Prime) : q ≤ 101 ∨ 103 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_103_107 {q : ℕ} (hq : q.Prime) : q ≤ 103 ∨ 107 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_107_109 {q : ℕ} (hq : q.Prime) : q ≤ 107 ∨ 109 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_113_127 {q : ℕ} (hq : q.Prime) : q ≤ 113 ∨ 127 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_127_131 {q : ℕ} (hq : q.Prime) : q ≤ 127 ∨ 131 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_131_137 {q : ℕ} (hq : q.Prime) : q ≤ 131 ∨ 137 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_137_139 {q : ℕ} (hq : q.Prime) : q ≤ 137 ∨ 139 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_149_151 {q : ℕ} (hq : q.Prime) : q ≤ 149 ∨ 151 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_151_157 {q : ℕ} (hq : q.Prime) : q ≤ 151 ∨ 157 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_163_167 {q : ℕ} (hq : q.Prime) : q ≤ 163 ∨ 167 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_167_173 {q : ℕ} (hq : q.Prime) : q ≤ 167 ∨ 173 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_173_179 {q : ℕ} (hq : q.Prime) : q ≤ 173 ∨ 179 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_181_191 {q : ℕ} (hq : q.Prime) : q ≤ 181 ∨ 191 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_199_211 {q : ℕ} (hq : q.Prime) : q ≤ 199 ∨ 211 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_211_223 {q : ℕ} (hq : q.Prime) : q ≤ 211 ∨ 223 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_223_227 {q : ℕ} (hq : q.Prime) : q ≤ 223 ∨ 227 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_227_229 {q : ℕ} (hq : q.Prime) : q ≤ 227 ∨ 229 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_233_239 {q : ℕ} (hq : q.Prime) : q ≤ 233 ∨ 239 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_269_271 {q : ℕ} (hq : q.Prime) : q ≤ 269 ∨ 271 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_307_311 {q : ℕ} (hq : q.Prime) : q ≤ 307 ∨ 311 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_337_347 {q : ℕ} (hq : q.Prime) : q ≤ 337 ∨ 347 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_359_367 {q : ℕ} (hq : q.Prime) : q ≤ 359 ∨ 367 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_409_419 {q : ℕ} (hq : q.Prime) : q ≤ 409 ∨ 419 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_421_431 {q : ℕ} (hq : q.Prime) : q ≤ 421 ∨ 431 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_433_439 {q : ℕ} (hq : q.Prime) : q ≤ 433 ∨ 439 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_457_461 {q : ℕ} (hq : q.Prime) : q ≤ 457 ∨ 461 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_563_569 {q : ℕ} (hq : q.Prime) : q ≤ 563 ∨ 569 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1201_1213 {q : ℕ} (hq : q.Prime) : q ≤ 1201 ∨ 1213 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3833_3847 {q : ℕ} (hq : q.Prime) : q ≤ 3833 ∨ 3847 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3853_3863 {q : ℕ} (hq : q.Prime) : q ≤ 3853 ∨ 3863 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_131321_131357 {q : ℕ} (hq : q.Prime) : q ≤ 131321 ∨ 131357 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma primes_19_31 {q : ℕ} (h1 : 19 ≤ q) (h2 : q ≤ 31) (hq : q.Prime) :
    q ∈ ({19, 23, 29, 31} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_21_47 {q : ℕ} (h1 : 21 ≤ q) (h2 : q ≤ 47) (hq : q.Prime) :
    q ∈ ({23, 29, 31, 37, 41, 43, 47} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_25_37 {q : ℕ} (h1 : 25 ≤ q) (h2 : q ≤ 37) (hq : q.Prime) :
    q ∈ ({29, 31, 37} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_25_43 {q : ℕ} (h1 : 25 ≤ q) (h2 : q ≤ 43) (hq : q.Prime) :
    q ∈ ({29, 31, 37, 41, 43} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_25_59 {q : ℕ} (h1 : 25 ≤ q) (h2 : q ≤ 59) (hq : q.Prime) :
    q ∈ ({29, 31, 37, 41, 43, 47, 53, 59} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_60_94 {q : ℕ} (h1 : 60 ≤ q) (h2 : q ≤ 94) (hq : q.Prime) :
    q ∈ ({61, 67, 71, 73, 79, 83, 89} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_25_94 {q : ℕ} (h1 : 25 ≤ q) (h2 : q ≤ 94) (hq : q.Prime) :
    q ∈ ({29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89} : Finset ℕ) := by
  by_cases hm : q ≤ 59
  · have h := primes_25_59 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_60_94 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_95_129 {q : ℕ} (h1 : 95 ≤ q) (h2 : q ≤ 129) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113, 127} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_130_163 {q : ℕ} (h1 : 130 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_95_163 {q : ℕ} (h1 : 95 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  by_cases hm : q ≤ 129
  · have h := primes_95_129 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_130_163 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_25_163 {q : ℕ} (h1 : 25 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  by_cases hm : q ≤ 94
  · have h := primes_25_94 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_95_163 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_29_37 {q : ℕ} (h1 : 29 ≤ q) (h2 : q ≤ 37) (hq : q.Prime) :
    q ∈ ({29, 31, 37} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_31_37 {q : ℕ} (h1 : 31 ≤ q) (h2 : q ≤ 37) (hq : q.Prime) :
    q ∈ ({31, 37} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_31_47 {q : ℕ} (h1 : 31 ≤ q) (h2 : q ≤ 47) (hq : q.Prime) :
    q ∈ ({31, 37, 41, 43, 47} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_31_61 {q : ℕ} (h1 : 31 ≤ q) (h2 : q ≤ 61) (hq : q.Prime) :
    q ∈ ({31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_31_60 {q : ℕ} (h1 : 31 ≤ q) (h2 : q ≤ 60) (hq : q.Prime) :
    q ∈ ({31, 37, 41, 43, 47, 53, 59} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_61_89 {q : ℕ} (h1 : 61 ≤ q) (h2 : q ≤ 89) (hq : q.Prime) :
    q ∈ ({61, 67, 71, 73, 79, 83, 89} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_31_89 {q : ℕ} (h1 : 31 ≤ q) (h2 : q ≤ 89) (hq : q.Prime) :
    q ∈ ({31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89} : Finset ℕ) := by
  by_cases hm : q ≤ 60
  · have h := primes_31_60 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_61_89 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_33_37 {q : ℕ} (h1 : 33 ≤ q) (h2 : q ≤ 37) (hq : q.Prime) :
    q ∈ ({37} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_33_43 {q : ℕ} (h1 : 33 ≤ q) (h2 : q ≤ 43) (hq : q.Prime) :
    q ∈ ({37, 41, 43} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_33_47 {q : ℕ} (h1 : 33 ≤ q) (h2 : q ≤ 47) (hq : q.Prime) :
    q ∈ ({37, 41, 43, 47} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_33_59 {q : ℕ} (h1 : 33 ≤ q) (h2 : q ≤ 59) (hq : q.Prime) :
    q ∈ ({37, 41, 43, 47, 53, 59} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_33_58 {q : ℕ} (h1 : 33 ≤ q) (h2 : q ≤ 58) (hq : q.Prime) :
    q ∈ ({37, 41, 43, 47, 53} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_59_83 {q : ℕ} (h1 : 59 ≤ q) (h2 : q ≤ 83) (hq : q.Prime) :
    q ∈ ({59, 61, 67, 71, 73, 79, 83} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_33_83 {q : ℕ} (h1 : 33 ≤ q) (h2 : q ≤ 83) (hq : q.Prime) :
    q ∈ ({37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83} : Finset ℕ) := by
  by_cases hm : q ≤ 58
  · have h := primes_33_58 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  · have h := primes_59_83 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primes_39_41 {q : ℕ} (h1 : 39 ≤ q) (h2 : q ≤ 41) (hq : q.Prime) :
    q ∈ ({41} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_39_43 {q : ℕ} (h1 : 39 ≤ q) (h2 : q ≤ 43) (hq : q.Prime) :
    q ∈ ({41, 43} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_39_47 {q : ℕ} (h1 : 39 ≤ q) (h2 : q ≤ 47) (hq : q.Prime) :
    q ∈ ({41, 43, 47} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_39_67 {q : ℕ} (h1 : 39 ≤ q) (h2 : q ≤ 67) (hq : q.Prime) :
    q ∈ ({41, 43, 47, 53, 59, 61, 67} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_43_47 {q : ℕ} (h1 : 43 ≤ q) (h2 : q ≤ 47) (hq : q.Prime) :
    q ∈ ({43, 47} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_43_61 {q : ℕ} (h1 : 43 ≤ q) (h2 : q ≤ 61) (hq : q.Prime) :
    q ∈ ({43, 47, 53, 59, 61} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_45_59 {q : ℕ} (h1 : 45 ≤ q) (h2 : q ≤ 59) (hq : q.Prime) :
    q ∈ ({47, 53, 59} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_49_53 {q : ℕ} (h1 : 49 ≤ q) (h2 : q ≤ 53) (hq : q.Prime) :
    q ∈ ({53} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma lo_7_5 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 49 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    329554457 * 7 ^ (2 * b.factorization 7) ≤ 282475249 * sigma 1 (7 ^ (2 * b.factorization 7)) := by
  have he2 : 2 ≤ b.factorization 7 := by
    rw [show (49 : ℕ) = 7 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 7).pow_dvd_iff_le_factorization hb0).mp hd2
  have he3 : 3 ≤ b.factorization 7 := by
    by_contra hlt
    have heqk : b.factorization 7 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 2801 ∣ sigma 1 (7 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 2801 (by norm_num) (by norm_num) euler_bad_2801 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 7 := by
    by_contra hlt
    have heqk : b.factorization 7 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (7 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) euler_bad_29 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 7 := by
    by_contra hlt
    have heqk : b.factorization 7 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (7 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 7) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_13_5 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 169 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    149346699503 * 13 ^ (2 * b.factorization 13) ≤ 137858491849 * sigma 1 (13 ^ (2 * b.factorization 13)) := by
  have he2 : 2 ≤ b.factorization 13 := by
    rw [show (169 : ℕ) = 13 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 13).pow_dvd_iff_le_factorization hb0).mp hd2
  have he3 : 3 ≤ b.factorization 13 := by
    by_contra hlt
    have heqk : b.factorization 13 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 30941 ∣ sigma 1 (13 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 30941 (by norm_num) (by norm_num) euler_bad_30941 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 13 := by
    by_contra hlt
    have heqk : b.factorization 13 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 5229043 ∣ sigma 1 (13 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5229043 (by norm_num) (by norm_num) euler_bad_5229043 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 13 := by
    by_contra hlt
    have heqk : b.factorization 13 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (13 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 13) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_17_2 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 289 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    88741 * 17 ^ (2 * b.factorization 17) ≤ 83521 * sigma 1 (17 ^ (2 * b.factorization 17)) := by
  have he2 : 2 ≤ b.factorization 17 := by
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 17).pow_dvd_iff_le_factorization hb0).mp hd2
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 17) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_19_5 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 361 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    6471681049901 * 19 ^ (2 * b.factorization 19) ≤ 6131066257801 * sigma 1 (19 ^ (2 * b.factorization 19)) := by
  have he2 : 2 ≤ b.factorization 19 := by
    rw [show (361 : ℕ) = 19 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 19).pow_dvd_iff_le_factorization hb0).mp hd2
  have he3 : 3 ≤ b.factorization 19 := by
    by_contra hlt
    have heqk : b.factorization 19 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 151 ∣ sigma 1 (19 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 151 (by norm_num) (by norm_num) euler_bad_151 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 19 := by
    by_contra hlt
    have heqk : b.factorization 19 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 701 ∣ sigma 1 (19 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 701 (by norm_num) (by norm_num) euler_bad_701 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 19 := by
    by_contra hlt
    have heqk : b.factorization 19 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (19 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 19) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_23_2 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 529 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    292561 * 23 ^ (2 * b.factorization 23) ≤ 279841 * sigma 1 (23 ^ (2 * b.factorization 23)) := by
  have he2 : 2 ≤ b.factorization 23 := by
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 23).pow_dvd_iff_le_factorization hb0).mp hd2
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 23) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_29_2 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 841 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    732541 * 29 ^ (2 * b.factorization 29) ≤ 707281 * sigma 1 (29 ^ (2 * b.factorization 29)) := by
  have he2 : 2 ≤ b.factorization 29 := by
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 29).pow_dvd_iff_le_factorization hb0).mp hd2
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 29) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_31_3 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 961 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    917087137 * 31 ^ (2 * b.factorization 31) ≤ 887503681 * sigma 1 (31 ^ (2 * b.factorization 31)) := by
  have he2 : 2 ≤ b.factorization 31 := by
    rw [show (961 : ℕ) = 31 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 31).pow_dvd_iff_le_factorization hb0).mp hd2
  have he3 : 3 ≤ b.factorization 31 := by
    by_contra hlt
    have heqk : b.factorization 31 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (31 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 31), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs5 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 31) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_37_2 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 1369 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    1926221 * 37 ^ (2 * b.factorization 37) ≤ 1874161 * sigma 1 (37 ^ (2 * b.factorization 37)) := by
  have he2 : 2 ≤ b.factorization 37 := by
    rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 37).pow_dvd_iff_le_factorization hb0).mp hd2
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 37) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_41_3 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 1681 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    4868856847 * 41 ^ (2 * b.factorization 41) ≤ 4750104241 * sigma 1 (41 ^ (2 * b.factorization 41)) := by
  have he2 : 2 ≤ b.factorization 41 := by
    rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 41).pow_dvd_iff_le_factorization hb0).mp hd2
  have he3 : 3 ≤ b.factorization 41 := by
    by_contra hlt
    have heqk : b.factorization 41 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (41 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 41), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs5 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 41) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_43_5 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 1849 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    22126041415981493 * 43 ^ (2 * b.factorization 43) ≤ 21611482313284249 * sigma 1 (43 ^ (2 * b.factorization 43)) := by
  have he2 : 2 ≤ b.factorization 43 := by
    rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 43).pow_dvd_iff_le_factorization hb0).mp hd2
  have he3 : 3 ≤ b.factorization 43 := by
    by_contra hlt
    have heqk : b.factorization 43 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 3500201 ∣ sigma 1 (43 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 43), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 3500201 (by norm_num) (by norm_num) euler_bad_3500201 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 43 := by
    by_contra hlt
    have heqk : b.factorization 43 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (43 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 43), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs7 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 43 := by
    by_contra hlt
    have heqk : b.factorization 43 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (43 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 43), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 43) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_47_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 47 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    2257 * 47 ^ (2 * b.factorization 47) ≤ 2209 * sigma 1 (47 ^ (2 * b.factorization 47)) := by
  have he1 : 1 ≤ b.factorization 47 := ((by norm_num : Nat.Prime 47).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 47) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_53_2 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 2809 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    8042221 * 53 ^ (2 * b.factorization 53) ≤ 7890481 * sigma 1 (53 ^ (2 * b.factorization 53)) := by
  have he2 : 2 ≤ b.factorization 53 := by
    rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 53).pow_dvd_iff_le_factorization hb0).mp hd2
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 53) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_59_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 59 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    3541 * 59 ^ (2 * b.factorization 59) ≤ 3481 * sigma 1 (59 ^ (2 * b.factorization 59)) := by
  have he1 : 1 ≤ b.factorization 59 := ((by norm_num : Nat.Prime 59).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 59) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_61_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 61 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    52379047267 * 61 ^ (2 * b.factorization 61) ≤ 51520374361 * sigma 1 (61 ^ (2 * b.factorization 61)) := by
  have he1 : 1 ≤ b.factorization 61 := ((by norm_num : Nat.Prime 61).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 61 := by
    by_contra hlt
    have heqk : b.factorization 61 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (61 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 61 := by
    by_contra hlt
    have heqk : b.factorization 61 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (61 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs5 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 61) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_67_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 67 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    20456441 * 67 ^ (2 * b.factorization 67) ≤ 20151121 * sigma 1 (67 ^ (2 * b.factorization 67)) := by
  have he1 : 1 ≤ b.factorization 67 := ((by norm_num : Nat.Prime 67).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 67 := by
    by_contra hlt
    have heqk : b.factorization 67 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (67 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 67) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_71_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 71 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    5113 * 71 ^ (2 * b.factorization 71) ≤ 5041 * sigma 1 (71 ^ (2 * b.factorization 71)) := by
  have he1 : 1 ≤ b.factorization 71 := ((by norm_num : Nat.Prime 71).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 71) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_73_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 73 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    28792661 * 73 ^ (2 * b.factorization 73) ≤ 28398241 * sigma 1 (73 ^ (2 * b.factorization 73)) := by
  have he1 : 1 ≤ b.factorization 73 := ((by norm_num : Nat.Prime 73).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 73 := by
    by_contra hlt
    have heqk : b.factorization 73 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (73 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 73), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 73) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_79_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 79 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    39449441 * 79 ^ (2 * b.factorization 79) ≤ 38950081 * sigma 1 (79 ^ (2 * b.factorization 79)) := by
  have he1 : 1 ≤ b.factorization 79 := ((by norm_num : Nat.Prime 79).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 79 := by
    by_contra hlt
    have heqk : b.factorization 79 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (79 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 79), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 79) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_83_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 83 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    48037081 * 83 ^ (2 * b.factorization 83) ≤ 47458321 * sigma 1 (83 ^ (2 * b.factorization 83)) := by
  have he1 : 1 ≤ b.factorization 83 := ((by norm_num : Nat.Prime 83).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 83 := by
    by_contra hlt
    have heqk : b.factorization 83 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (83 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 83), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs19 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 83) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_89_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 89 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    8011 * 89 ^ (2 * b.factorization 89) ≤ 7921 * sigma 1 (89 ^ (2 * b.factorization 89)) := by
  have he1 : 1 ≤ b.factorization 89 := ((by norm_num : Nat.Prime 89).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 89) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_97_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 97 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    841648796647 * 97 ^ (2 * b.factorization 97) ≤ 832972004929 * sigma 1 (97 ^ (2 * b.factorization 97)) := by
  have he1 : 1 ≤ b.factorization 97 := ((by norm_num : Nat.Prime 97).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 97 := by
    by_contra hlt
    have heqk : b.factorization 97 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (97 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 97 := by
    by_contra hlt
    have heqk : b.factorization 97 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (97 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs31 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 97) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_101_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 101 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    10303 * 101 ^ (2 * b.factorization 101) ≤ 10201 * sigma 1 (101 ^ (2 * b.factorization 101)) := by
  have he1 : 1 ≤ b.factorization 101 := ((by norm_num : Nat.Prime 101).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 101) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_103_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 103 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    113654321 * 103 ^ (2 * b.factorization 103) ≤ 112550881 * sigma 1 (103 ^ (2 * b.factorization 103)) := by
  have he1 : 1 ≤ b.factorization 103 := ((by norm_num : Nat.Prime 103).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 103 := by
    by_contra hlt
    have heqk : b.factorization 103 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (103 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 103), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 103) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_107_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 107 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    132316201 * 107 ^ (2 * b.factorization 107) ≤ 131079601 * sigma 1 (107 ^ (2 * b.factorization 107)) := by
  have he1 : 1 ≤ b.factorization 107 := ((by norm_num : Nat.Prime 107).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 107 := by
    by_contra hlt
    have heqk : b.factorization 107 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (107 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs7 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 107) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_109_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 109 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    1692628815571 * 109 ^ (2 * b.factorization 109) ≤ 1677100110841 * sigma 1 (109 ^ (2 * b.factorization 109)) := by
  have he1 : 1 ≤ b.factorization 109 := ((by norm_num : Nat.Prime 109).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 109 := by
    by_contra hlt
    have heqk : b.factorization 109 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (109 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 109 := by
    by_contra hlt
    have heqk : b.factorization 109 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (109 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs31 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 109) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_113_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 113 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    12883 * 113 ^ (2 * b.factorization 113) ≤ 12769 * sigma 1 (113 ^ (2 * b.factorization 113)) := by
  have he1 : 1 ≤ b.factorization 113 := ((by norm_num : Nat.Prime 113).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 113) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_127_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 127 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    262209281 * 127 ^ (2 * b.factorization 127) ≤ 260144641 * sigma 1 (127 ^ (2 * b.factorization 127)) := by
  have he1 : 1 ≤ b.factorization 127 := ((by norm_num : Nat.Prime 127).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 127 := by
    by_contra hlt
    have heqk : b.factorization 127 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (127 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 127), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 127) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_131_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 131 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    17293 * 131 ^ (2 * b.factorization 131) ≤ 17161 * sigma 1 (131 ^ (2 * b.factorization 131)) := by
  have he1 : 1 ≤ b.factorization 131 := ((by norm_num : Nat.Prime 131).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 131) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_137_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 137 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    354865621 * 137 ^ (2 * b.factorization 137) ≤ 352275361 * sigma 1 (137 ^ (2 * b.factorization 137)) := by
  have he1 : 1 ≤ b.factorization 137 := ((by norm_num : Nat.Prime 137).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 137 := by
    by_contra hlt
    have heqk : b.factorization 137 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (137 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 137), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs7 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 137) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_139_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 139 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    376006121 * 139 ^ (2 * b.factorization 139) ≤ 373301041 * sigma 1 (139 ^ (2 * b.factorization 139)) := by
  have he1 : 1 ≤ b.factorization 139 := ((by norm_num : Nat.Prime 139).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 139 := by
    by_contra hlt
    have heqk : b.factorization 139 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (139 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 139) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_149_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 149 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    496214701 * 149 ^ (2 * b.factorization 149) ≤ 492884401 * sigma 1 (149 ^ (2 * b.factorization 149)) := by
  have he1 : 1 ≤ b.factorization 149 := ((by norm_num : Nat.Prime 149).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 149 := by
    by_contra hlt
    have heqk : b.factorization 149 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (149 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 149), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs7 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 149) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_151_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 151 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (_hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    11932937665657 * 151 ^ (2 * b.factorization 151) ≤ 11853911588401 * sigma 1 (151 ^ (2 * b.factorization 151)) := by
  have he1 : 1 ≤ b.factorization 151 := ((by norm_num : Nat.Prime 151).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 151 := by
    by_contra hlt
    have heqk : b.factorization 151 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (151 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 151 := by
    by_contra hlt
    have heqk : b.factorization 151 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (151 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs5 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 151) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_157_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 157 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    15072072291907 * 157 ^ (2 * b.factorization 157) ≤ 14976071831449 * sigma 1 (157 ^ (2 * b.factorization 157)) := by
  have he1 : 1 ≤ b.factorization 157 := ((by norm_num : Nat.Prime 157).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 157 := by
    by_contra hlt
    have heqk : b.factorization 157 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (157 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 157), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 157 := by
    by_contra hlt
    have heqk : b.factorization 157 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (157 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 157), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs31 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 157) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_163_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 163 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) (_hs5 : ¬ 5 ∣ sigma 1 (b ^ 2)) (_hs7 : ¬ 7 ∣ sigma 1 (b ^ 2)) (_hs17 : ¬ 17 ∣ sigma 1 (b ^ 2)) (_hs19 : ¬ 19 ∣ sigma 1 (b ^ 2)) (hs31 : ¬ 31 ∣ sigma 1 (b ^ 2)) (_hs67 : ¬ 67 ∣ sigma 1 (b ^ 2)) (_hs307 : ¬ 307 ∣ sigma 1 (b ^ 2)) (_hs1723 : ¬ 1723 ∣ sigma 1 (b ^ 2)) :
    18871143464293 * 163 ^ (2 * b.factorization 163) ≤ 18755369578009 * sigma 1 (163 ^ (2 * b.factorization 163)) := by
  have he1 : 1 ≤ b.factorization 163 := ((by norm_num : Nat.Prime 163).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 163 := by
    by_contra hlt
    have heqk : b.factorization 163 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (163 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 163), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 163 := by
    by_contra hlt
    have heqk : b.factorization 163 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (163 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 163), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs31 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 163) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private def SqHyps (b : ℕ) : Prop :=
  (17 ∣ b → 289 ∣ b) ∧ (19 ∣ b → 361 ∣ b) ∧ (23 ∣ b → 529 ∣ b) ∧ (29 ∣ b → 841 ∣ b) ∧
  (31 ∣ b → 961 ∣ b) ∧ (37 ∣ b → 1369 ∣ b) ∧ (41 ∣ b → 1681 ∣ b) ∧ (43 ∣ b → 1849 ∣ b) ∧
  (53 ∣ b → 2809 ∣ b)

private def BadSigHyps (b : ℕ) : Prop :=
  ¬ 3 ∣ sigma 1 (b ^ 2) ∧ ¬ 5 ∣ sigma 1 (b ^ 2) ∧ ¬ 7 ∣ sigma 1 (b ^ 2) ∧
  ¬ 17 ∣ sigma 1 (b ^ 2) ∧ ¬ 19 ∣ sigma 1 (b ^ 2) ∧ ¬ 31 ∣ sigma 1 (b ^ 2) ∧
  ¬ 67 ∣ sigma 1 (b ^ 2) ∧ ¬ 307 ∣ sigma 1 (b ^ 2) ∧ ¬ 1723 ∣ sigma 1 (b ^ 2)

private abbrev Fam1 : Prop :=
  ∀ b q : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 →
    49 ∣ b → ¬ 11 ∣ b → 169 ∣ b → 289 ∣ b → 361 ∣ b → 529 ∣ b →
    q.Prime → 131357 ≤ q → q ≤ 148060 → q ∣ b →
    b.primeFactors = ({7, 13, 17, 19, 23, 83, q} : Finset ℕ) →
    sigma 1 (b ^ 2) % 4 = 1 → 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

private abbrev Fam2 : Prop :=
  ∀ b q : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 →
    49 ∣ b → ¬ 11 ∣ b → 169 ∣ b → 289 ∣ b → 361 ∣ b → 961 ∣ b → 1849 ∣ b →
    q.Prime → 3847 ≤ q → q ≤ 3853 → q ∣ b →
    b.primeFactors = ({7, 13, 17, 19, 31, 43, q} : Finset ℕ) →
    sigma 1 (b ^ 2) % 4 = 1 → 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

private lemma elimA_19_23_29 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 29 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 29 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 29, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_29_2 hb0 (hsq.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_23_31 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 31 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 31 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 31, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_31_3 hb0 (hsq.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_23_37 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 37 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 37 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 37, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_23_41 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 41 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 41 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 41, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_23_43 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 43 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 43 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 43, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_23_47 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 47 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 47 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 47, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_47_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_23_53 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 53 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 53 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 53, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_53_2 hb0 (hsq.2.2.2.2.2.2.2.2 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_23_59 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 59 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 59 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 59, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_59_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_23_61 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 61 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 61 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 61, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_61_3 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_23_67 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 67 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 67 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 67, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_67_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_23_71 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 71 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 71 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 71, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_71_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_23_73 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 73 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 73 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 73, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_73_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_23_79 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 79 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 79 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 79, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_79_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_23_83 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 83 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 83 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 83, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_83_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  by_cases h_lo : p6 ≤ 131321
  · exact close_mono_b7 131321 148061 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl0 hl1 hl2 hl3 hl4 hl5 (Or.inl h_lo) (by norm_num) (by norm_num)
  · by_cases h_hi : 148061 ≤ p6
    · exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h_hi (by norm_num)
    · have hq_lo : 131357 ≤ p6 := (gap_131321_131357 hp6).resolve_left h_lo
      have hq_hi : p6 ≤ 148060 := by linarith only [h_hi]
      exact h1 b p6 hodd h3b h5b hc7 h49 h11b h169 (hsq.1 h2d) (hsq.2.1 h3d) (hsq.2.2.1 h4d) hp6 hq_lo hq_hi h6d hpf hmod4 heq

private lemma elimA_19_23_89 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 89 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 89 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 89, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_89_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 1201 1213 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_1201_1213 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_97 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 97 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 97 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 97, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_97_3 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 563 569 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_563_569 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_101 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 101 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 101 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 101, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_101_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 457 461 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_457_461 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_103 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 103 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 103 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 103, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_103_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 421 431 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_421_431 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_107 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 107 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 107 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 107, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_107_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 359 367 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_359_367 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_109 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 109 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 109 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 109, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_109_3 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 337 347 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_337_347 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_113 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 113 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 113 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 113, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_113_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 307 311 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_307_311 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_127 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 127 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 127 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 127, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_127_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 233 239 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_131 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 131 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 131 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 131, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_131_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 223 227 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_223_227 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_137 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 137 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 137 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 137, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_137_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 199 211 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_139 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 139 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 139 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 139, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_139_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 199 211 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_149 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 149 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 149 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 149, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_149_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 181 191 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_151 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 151 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 151 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 151, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_151_3 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 181 191 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_157 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 157 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 157 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 157, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_157_3 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 173 179 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_173_179 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23_163 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 163 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : 163 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 163, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_23_2 hb0 (hsq.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_163_3 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 167 173 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_167_173 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_23 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 23 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 23 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 167 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 169 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 25 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 163 := (gap_163_167 hp5).resolve_right h5_cut
    have h5_list := primes_25_163 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elimA_19_23_29 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_31 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_37 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_41 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_43 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_47 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_53 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_59 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_61 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_67 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_71 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_73 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_79 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_83 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_89 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_97 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_101 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_103 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_107 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_109 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_113 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_127 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_131 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_137 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_139 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_149 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_151 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_157 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_23_163 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimA_19_29_31 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 31 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 31 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 31, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_31_3 hb0 (hsq.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_29_37 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 37 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 37 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 37, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_29_41 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 41 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 41 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 41, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_29_43 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 43 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 43 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 43, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_29_47 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 47 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 47 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 47, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_47_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_29_53 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 53 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 53 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 53, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_53_2 hb0 (hsq.2.2.2.2.2.2.2.2 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 409 419 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_409_419 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_29_59 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 59 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 59 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 59, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_59_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 227 229 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_227_229 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_29_61 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 61 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 61 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 61, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_61_3 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 199 211 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_29_67 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 67 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 67 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 67, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_67_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 151 157 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_151_157 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_29_71 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 71 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 71 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 71, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_71_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 137 139 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_137_139 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_29_73 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 73 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 73 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 73, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_73_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 127 131 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_127_131 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_29_79 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 79 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 79 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 79, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_79_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 113 127 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_113_127 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_29_83 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 83 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 83 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 83, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_83_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 107 109 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_107_109 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_29_89 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 89 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : 89 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, 89, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_89_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 97 101 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_97_101 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_29 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 29 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 29, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 97 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 99 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 31 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 89 := (gap_89_97 hp5).resolve_right h5_cut
    have h5_list := primes_31_89 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elimA_19_29_31 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29_37 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29_41 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29_43 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29_47 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29_53 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29_59 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29_61 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29_67 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29_71 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29_73 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29_79 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29_83 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29_89 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimA_19_31_37 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 37 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : 37 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, 37, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_31_41 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 41 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : 41 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, 41, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_19_31_43 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 43 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : 43 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, 43, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  by_cases h_lo : p6 ≤ 3833
  · exact close_mono_b7 3833 3863 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl0 hl1 hl2 hl3 hl4 hl5 (Or.inl h_lo) (by norm_num) (by norm_num)
  · by_cases h_hi : 3863 ≤ p6
    · exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h_hi (by norm_num)
    · have hq_lo : 3847 ≤ p6 := (gap_3833_3847 hp6).resolve_left h_lo
      have hq_hi : p6 ≤ 3853 := (gap_3853_3863 hp6).resolve_right h_hi
      exact h2 b p6 hodd h3b h5b hc7 h49 h11b h169 (hsq.1 h2d) (hsq.2.1 h3d) (hsq.2.2.2.2.1 h4d) (hsq.2.2.2.2.2.2.2.1 h5d) hp6 hq_lo hq_hi h6d hpf hmod4 heq

private lemma elimA_19_31_47 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 47 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : 47 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, 47, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_47_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 433 439 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_433_439 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_31_53 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 53 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : 53 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, 53, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_53_2 hb0 (hsq.2.2.2.2.2.2.2.2 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 211 223 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_31_59 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 59 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : 59 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, 59, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_59_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 149 151 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_149_151 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_31_61 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 61 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : 61 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, 61, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_61_3 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 137 139 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_137_139 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_31_67 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 67 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : 67 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, 67, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_67_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 113 127 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_113_127 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_31_71 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 71 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : 71 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, 71, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_71_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 103 107 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_103_107 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_31_73 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 73 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : 73 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, 73, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_73_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 97 101 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_97_101 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_31_79 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 79 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : 79 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, 79, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_79_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 89 97 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_89_97 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_31_83 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 83 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : 83 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, 83, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have h6_cut : 89 ≤ p6 := (gap_83_89 hp6).resolve_left (not_le_of_gt h56)
  exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut (by norm_num)

private lemma elimA_19_31 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 31 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 31, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 89 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 91 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 33 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 83 := (gap_83_89 hp5).resolve_right h5_cut
    have h5_list := primes_33_83 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elimA_19_31_37 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_31_41 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_31_43 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_31_47 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_31_53 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_31_59 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_31_61 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_31_67 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_31_71 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_31_73 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_31_79 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_31_83 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimA_19_37_41 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 41 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 37 ∣ b) (h5d : 41 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 37, 41, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 223 227 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_223_227 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_37_43 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 43 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 37 ∣ b) (h5d : 43 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 37, 43, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 173 179 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_173_179 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_37_47 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 47 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 37 ∣ b) (h5d : 47 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 37, 47, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_47_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 127 131 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_127_131 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_37_53 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 53 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 37 ∣ b) (h5d : 53 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 37, 53, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_53_2 hb0 (hsq.2.2.2.2.2.2.2.2 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 97 101 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_97_101 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_37_59 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 59 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 37 ∣ b) (h5d : 59 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 37, 59, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_59_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 83 89 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_83_89 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_37_61 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 61 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 37 ∣ b) (h5d : 61 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 37, 61, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_61_3 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 79 83 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_79_83 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_37_67 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 67 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 37 ∣ b) (h5d : 67 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 37, 67, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_67_2 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 71 73 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_71_73 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_37 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 37 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 37 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 37, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 71 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 73 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 39 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 67 := (gap_67_71 hp5).resolve_right h5_cut
    have h5_list := primes_39_67 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elimA_19_37_41 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_37_43 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_37_47 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_37_53 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_37_59 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_37_61 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_37_67 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimA_19_41_43 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 43 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 41 ∣ b) (h5d : 43 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 41, 43, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 113 127 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_113_127 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_41_47 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 47 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 41 ∣ b) (h5d : 47 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 41, 47, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_47_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 89 97 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_89_97 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_41_53 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 53 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 41 ∣ b) (h5d : 53 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 41, 53, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_53_2 hb0 (hsq.2.2.2.2.2.2.2.2 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 73 79 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_73_79 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_41_59 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 59 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 41 ∣ b) (h5d : 59 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 41, 59, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_59_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 67 71 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_67_71 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_41_61 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 61 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 41 ∣ b) (h5d : 61 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 41, 61, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have h6_cut : 67 ≤ p6 := (gap_61_67 hp6).resolve_left (not_le_of_gt h56)
  exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut (by norm_num)

private lemma elimA_19_41 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 41 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 41 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 41, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 67 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 69 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 43 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 61 := (gap_61_67 hp5).resolve_right h5_cut
    have h5_list := primes_43_61 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl | rfl | rfl | rfl
    · exact elimA_19_41_43 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_41_47 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_41_53 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_41_59 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_41_61 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimA_19_43_47 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 47 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 43 ∣ b) (h5d : 47 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 43, 47, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_47_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 83 89 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_83_89 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_43_53 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 53 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 43 ∣ b) (h5d : 53 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 43, 53, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_53_2 hb0 (hsq.2.2.2.2.2.2.2.2 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 71 73 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_71_73 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_43_59 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 59 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 43 ∣ b) (h5d : 59 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 43, 59, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_59_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 61 67 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_61_67 hp6) (by norm_num) (by norm_num)

private lemma elimA_19_43 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 43 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 43 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 43, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 61 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 63 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 45 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 59 := odd_le_of_not_le h5_cut (by decide) hp5_o
    have h5_list := primes_45_59 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl | rfl
    · exact elimA_19_43_47 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_43_53 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_43_59 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimA_19_47 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 47 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 47 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 47, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 59 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 61 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 49 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 53 := (gap_53_59 hp5).resolve_right h5_cut
    have h5_list := primes_49_53 h5_lo h5_hi hp5
    simp only [Finset.mem_singleton] at h5_list
    subst h5_list
    have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
    have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
    have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
    have hl3 := lo_19_5 hb0 (hsq.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
    have hl4 := lo_47_1 hb0 h4d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
    have hl5 := lo_53_2 hb0 (hsq.2.2.2.2.2.2.2.2 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
    exact close_mono_b7 61 67 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl0 hl1 hl2 hl3 hl4 hl5 (gap_61_67 hp6) (by norm_num) (by norm_num)

private lemma elimA_19 {b p4 p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h34 : 19 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 19, p4, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h4_cut : 53 ≤ p4
  · have h4_cut' := h4_cut
    have h5_cut : 55 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut' h45) (by decide) hp5_o
    have h6_cut : 57 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl h4_cut' h5_cut h6_cut (by norm_num)
  · have h4_lo : 21 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have h4_hi : p4 ≤ 47 := (gap_47_53 hp4).resolve_right h4_cut
    have h4_list := primes_21_47 h4_lo h4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at h4_list
    rcases h4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elimA_19_23 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_29 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_31 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_37 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_41 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_43 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_19_47 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimA_23_29_31 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 31 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : 31 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 29, 31, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_31_3 hb0 (hsq.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)

private lemma elimA_23_29_37 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 37 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : 37 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 29, 37, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 269 271 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_269_271 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_29_41 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 41 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : 41 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 29, 41, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 151 157 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_151_157 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_29_43 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 43 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : 43 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 29, 43, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 131 137 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_131_137 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_29_47 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 47 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : 47 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 29, 47, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_47_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 103 107 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_103_107 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_29_53 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 53 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : 53 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 29, 53, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_53_2 hb0 (hsq.2.2.2.2.2.2.2.2 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 83 89 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_83_89 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_29_59 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 59 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : 59 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 29, 59, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_59_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 71 73 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_71_73 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_29_61 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 61 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : 61 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 29, 61, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_61_3 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 67 71 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_67_71 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_29 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 29 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 29, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 67 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 69 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 31 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 61 := (gap_61_67 hp5).resolve_right h5_cut
    have h5_list := primes_31_61 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elimA_23_29_31 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_29_37 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_29_41 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_29_43 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_29_47 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_29_53 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_29_59 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_29_61 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimA_23_31_37 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 37 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : 37 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 31, 37, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 163 167 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_163_167 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_31_41 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 41 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : 41 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 31, 41, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 113 127 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_113_127 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_31_43 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 43 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : 43 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 31, 43, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 101 103 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_101_103 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_31_47 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 47 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : 47 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 31, 47, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_47_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 83 89 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_83_89 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_31_53 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 53 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : 53 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 31, 53, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_53_2 hb0 (hsq.2.2.2.2.2.2.2.2 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 67 71 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_67_71 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_31_59 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 59 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : 59 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 31, 59, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_59_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 61 67 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_61_67 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_31 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 31 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 31, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 61 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 63 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 33 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 59 := odd_le_of_not_le h5_cut (by decide) hp5_o
    have h5_list := primes_33_59 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl | rfl | rfl | rfl | rfl
    · exact elimA_23_31_37 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_31_41 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_31_43 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_31_47 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_31_53 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_31_59 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimA_23_37_41 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 41 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 37 ∣ b) (h5d : 41 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 37, 41, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 71 73 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_71_73 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_37_43 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 43 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 37 ∣ b) (h5d : 43 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 37, 43, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 61 67 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_61_67 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_37_47 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 47 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 37 ∣ b) (h5d : 47 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 37, 47, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_47_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 53 59 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_53_59 hp6) (by norm_num) (by norm_num)

private lemma elimA_23_37 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 37 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 37 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 37, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 53 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 55 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 39 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 47 := (gap_47_53 hp5).resolve_right h5_cut
    have h5_list := primes_39_47 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl | rfl
    · exact elimA_23_37_41 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_37_43 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_37_47 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimA_23_41 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 41 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 41 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 41, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 53 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 55 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 43 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 47 := (gap_47_53 hp5).resolve_right h5_cut
    have h5_list := primes_43_47 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
      have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
      have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
      have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
      have hl4 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
      have hl5 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
      exact close_mono_b7 53 59 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_53_59 hp6) (by norm_num) (by norm_num)
    ·
      have h6_cut : 53 ≤ p6 := (gap_47_53 hp6).resolve_left (not_le_of_gt h56)
      exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut (by norm_num)

private lemma elimA_23_43 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 43 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 43 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, 43, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have h5_cut : 47 ≤ p5 := (gap_43_47 hp5).resolve_left (not_le_of_gt h45)
  have h6_cut : 49 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut h56) (by decide) hp6_o
  exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)

private lemma elimA_23 {b p4 p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h34 : 23 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 23, p4, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h4_cut : 47 ≤ p4
  · have h4_cut' := h4_cut
    have h5_cut : 49 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut' h45) (by decide) hp5_o
    have h6_cut : 51 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl h4_cut' h5_cut h6_cut (by norm_num)
  · have h4_lo : 25 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have h4_hi : p4 ≤ 43 := (gap_43_47 hp4).resolve_right h4_cut
    have h4_list := primes_25_43 h4_lo h4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at h4_list
    rcases h4_list with rfl | rfl | rfl | rfl | rfl
    · exact elimA_23_29 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_31 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_37 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_41 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_23_43 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimA_29_31_37 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 37 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 29 ∣ b) (h4d : 31 ∣ b) (h5d : 37 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 29, 31, 37, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_29_2 hb0 (hsq.2.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 61 67 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_61_67 hp6) (by norm_num) (by norm_num)

private lemma elimA_29_31_41 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 41 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 29 ∣ b) (h4d : 31 ∣ b) (h5d : 41 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 29, 31, 41, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_29_2 hb0 (hsq.2.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 53 59 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_53_59 hp6) (by norm_num) (by norm_num)

private lemma elimA_29_31_43 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 43 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 29 ∣ b) (h4d : 31 ∣ b) (h5d : 43 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 29, 31, 43, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_29_2 hb0 (hsq.2.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 47 53 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_47_53 hp6) (by norm_num) (by norm_num)

private lemma elimA_29_31 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 31 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 29 ∣ b) (h4d : 31 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 29, 31, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 47 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 49 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 33 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 43 := (gap_43_47 hp5).resolve_right h5_cut
    have h5_list := primes_33_43 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl | rfl
    · exact elimA_29_31_37 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_29_31_41 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_29_31_43 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimA_29_37 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 37 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 29 ∣ b) (h4d : 37 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 29, 37, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 43 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 45 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 39 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 41 := odd_le_of_not_le h5_cut (by decide) hp5_o
    have h5_list := primes_39_41 h5_lo h5_hi hp5
    simp only [Finset.mem_singleton] at h5_list
    subst h5_list
    have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
    have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
    have hl2 := lo_17_2 hb0 (hsq.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
    have hl3 := lo_29_2 hb0 (hsq.2.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
    have hl4 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
    have hl5 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
    exact close_mono_b7 43 47 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl0 hl1 hl2 hl3 hl4 hl5 (gap_43_47 hp6) (by norm_num) (by norm_num)

private lemma elimA_29 {b p4 p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h34 : 29 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 29 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 29, p4, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h4_cut : 41 ≤ p4
  · have h4_cut' := h4_cut
    have h5_cut : 43 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut' h45) (by decide) hp5_o
    have h6_cut : 45 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl h4_cut' h5_cut h6_cut (by norm_num)
  · have h4_lo : 31 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have h4_hi : p4 ≤ 37 := (gap_37_41 hp4).resolve_right h4_cut
    have h4_list := primes_31_37 h4_lo h4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at h4_list
    rcases h4_list with rfl | rfl
    · exact elimA_29_31 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimA_29_37 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimA_31 {b p4 p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h34 : 31 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 17 ∣ b) (h3d : 31 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 17, 31, p4, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h4_cut : 41 ≤ p4
  · have h4_cut' := h4_cut
    have h5_cut : 43 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut' h45) (by decide) hp5_o
    have h6_cut : 45 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl h4_cut' h5_cut h6_cut (by norm_num)
  · have h4_lo : 33 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have h4_hi : p4 ≤ 37 := (gap_37_41 hp4).resolve_right h4_cut
    have h4_list := primes_33_37 h4_lo h4_hi hp4
    simp only [Finset.mem_singleton] at h4_list
    subst h4_list
    have h5_cut : 41 ≤ p5 := (gap_37_41 hp5).resolve_left (not_le_of_gt h45)
    have h6_cut : 43 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)

private lemma elimB_29_31 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 31 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : 31 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 19, 23, 29, 31, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_19_5 hb0 (hsq.2.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_31_3 hb0 (hsq.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 199 211 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)

private lemma elimB_29_37 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 37 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : 37 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 19, 23, 29, 37, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_19_5 hb0 (hsq.2.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 97 101 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_97_101 hp6) (by norm_num) (by norm_num)

private lemma elimB_29_41 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 41 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : 41 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 19, 23, 29, 41, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_19_5 hb0 (hsq.2.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 73 79 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_73_79 hp6) (by norm_num) (by norm_num)

private lemma elimB_29_43 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 43 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : 43 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 19, 23, 29, 43, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_19_5 hb0 (hsq.2.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 71 73 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_71_73 hp6) (by norm_num) (by norm_num)

private lemma elimB_29_47 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 47 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : 47 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 19, 23, 29, 47, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_19_5 hb0 (hsq.2.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_29_2 hb0 (hsq.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_47_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 61 67 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_61_67 hp6) (by norm_num) (by norm_num)

private lemma elimB_29 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 29 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 19, 23, 29, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 53 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 55 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 31 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 47 := (gap_47_53 hp5).resolve_right h5_cut
    have h5_list := primes_31_47 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl | rfl | rfl | rfl
    · exact elimB_29_31 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimB_29_37 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimB_29_41 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimB_29_43 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimB_29_47 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimB_31_37 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 37 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : 37 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 19, 23, 31, 37, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_19_5 hb0 (hsq.2.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 79 83 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_79_83 hp6) (by norm_num) (by norm_num)

private lemma elimB_31_41 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 41 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : 41 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 19, 23, 31, 41, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_19_5 hb0 (hsq.2.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 61 67 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_61_67 hp6) (by norm_num) (by norm_num)

private lemma elimB_31_43 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 43 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : 43 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 19, 23, 31, 43, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_19_5 hb0 (hsq.2.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_43_5 hb0 (hsq.2.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 61 67 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_61_67 hp6) (by norm_num) (by norm_num)

private lemma elimB_31_47 {b p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h56 : 47 < p6)
    (hp6 : p6.Prime)
    (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : 47 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 19, 23, 31, 47, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl2 := lo_19_5 hb0 (hsq.2.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl4 := lo_31_3 hb0 (hsq.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  have hl5 := lo_47_1 hb0 h5d heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
  exact close_mono_b7 53 59 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hl0 hl1 hl2 hl3 hl4 hl5 (gap_53_59 hp6) (by norm_num) (by norm_num)

private lemma elimB_31 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 31 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 19, 23, 31, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 53 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 55 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 33 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 47 := (gap_47_53 hp5).resolve_right h5_cut
    have h5_list := primes_33_47 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl | rfl | rfl
    · exact elimB_31_37 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimB_31_41 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimB_31_43 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
    · exact elimB_31_47 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h56 hp6 hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

private lemma elimB_37 {b p5 p6 : ℕ}
    (h1 : Fam1) (h2 : Fam2)
    (hb0 : b ≠ 0) (hodd : Odd b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b) (hc7 : b.primeFactors.card = 7)
    (h49 : 49 ∣ b) (h11b : ¬ 11 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b) (hmod4 : sigma 1 (b ^ 2) % 4 = 1)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 37 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h0d : 7 ∣ b) (h1d : 13 ∣ b) (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 37 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = ({7, 13, 19, 23, 37, p5, p6} : Finset ℕ)) : False := by
  have _w0 := h1; have _w1 := h2; have _w2 := hodd; have _w3 := h3b; have _w4 := h5b
  have _w5 := hc7; have _w6 := h11b; have _w7 := hmod4; have _w8 := h0d; have _w9 := h1d; have _w10 := h6d
  have _w11 := hb0; have _w12 := h49; have _w13 := h169; have _w14 := hsq; have _w15 := hbads
  have _w16 := hs_e; have _w17 := h2d; have _w18 := h3d; have _w19 := h4d; have _w20 := h5d
  by_cases h5_cut : 47 ≤ p5
  · have h5_cut' := h5_cut
    have h6_cut : 49 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut' h56) (by decide) hp6_o
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut' h6_cut (by norm_num)
  · have h5_lo : 39 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have h5_hi : p5 ≤ 43 := (gap_43_47 hp5).resolve_right h5_cut
    have h5_list := primes_39_43 h5_lo h5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5_list
    rcases h5_list with rfl | rfl
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
      have hl1 := lo_13_5 hb0 h169 heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
      have hl2 := lo_19_5 hb0 (hsq.2.1 h2d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
      have hl3 := lo_23_2 hb0 (hsq.2.2.1 h3d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
      have hl4 := lo_37_2 hb0 (hsq.2.2.2.2.2.1 h4d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
      have hl5 := lo_41_3 hb0 (hsq.2.2.2.2.2.2.1 h5d) heq hs_e hbads.1 hbads.2.1 hbads.2.2.1 hbads.2.2.2.1 hbads.2.2.2.2.1 hbads.2.2.2.2.2.1 hbads.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.1 hbads.2.2.2.2.2.2.2.2
      exact close_mono_b7 47 53 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_47_53 hp6) (by norm_num) (by norm_num)
    ·
      have h6_cut : 47 ≤ p6 := (gap_43_47 hp6).resolve_left (not_le_of_gt h56)
      exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut (by norm_num)

/-- First remaining family: `b.primeFactors = {7, 13, 17, 19, 23, 83, q}` with `131357 ≤ q ≤ 148060`. -/
def H1 : Prop :=
  ∀ b q : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 →
    49 ∣ b → ¬ 11 ∣ b → 169 ∣ b → 289 ∣ b → 361 ∣ b → 529 ∣ b →
    q.Prime → 131357 ≤ q → q ≤ 148060 → q ∣ b →
    b.primeFactors = ({7, 13, 17, 19, 23, 83, q} : Finset ℕ) →
    sigma 1 (b ^ 2) % 4 = 1 → 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

/-- Second remaining family: `b.primeFactors = {7, 13, 17, 19, 31, 43, q}` with `3847 ≤ q ≤ 3853`. -/
def H2 : Prop :=
  ∀ b q : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 →
    49 ∣ b → ¬ 11 ∣ b → 169 ∣ b → 289 ∣ b → 361 ∣ b → 961 ∣ b → 1849 ∣ b →
    q.Prime → 3847 ≤ q → q ≤ 3853 → q ∣ b →
    b.primeFactors = ({7, 13, 17, 19, 31, 43, q} : Finset ℕ) →
    sigma 1 (b ^ 2) % 4 = 1 → 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 b hodd h3b h5b hc7 h49 h11b h13d h169 hor
    hs17_sq hs19_sq hs23_sq hs29_sq hs31_sq hs37_sq hs41_sq hs43_sq hs53_sq
    hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs1723 hmod4 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hsq : SqHyps b := ⟨hs17_sq, hs19_sq, hs23_sq, hs29_sq, hs31_sq, hs37_sq, hs41_sq, hs43_sq, hs53_sq⟩
  have hbads : BadSigHyps b := ⟨hs3, hs5, hs7, hs17, hs19, hs31, hs67, hs307, hs1723⟩
  have hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2) :=
    fun q hq hq2 hbad => not_dvd_sigma_euler3 q hq hq2 hb0 heq hbad
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, h01, h12, h23, h34, h45, h56,
    hp0, hp1, hp2, hp3, hp4, hp5, hp6, h0d, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega7_decompose hc7
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ b → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp0_o := hodd_p hp0 h0d; have hp1_o := hodd_p hp1 h1d; have hp2_o := hodd_p hp2 h2d
  have hp3_o := hodd_p hp3 h3d; have hp4_o := hodd_p hp4 h4d; have hp5_o := hodd_p hp5 h5d
  have hp6_o := hodd_p hp6 h6d
  have h7d : 7 ∣ b := dvd_trans (by decide : 7 ∣ 49) h49
  have hge7 : ∀ p : ℕ, p.Prime → p ∣ b → 7 ≤ p := by
    intro p hp hd
    by_contra hlt; push Not at hlt
    interval_cases p
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd (Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)) (by decide)
    · exact h3b hd
    · exact absurd hp (by norm_num)
    · exact h5b hd
    · exact absurd hp (by norm_num)
  have hp0_eq : p0 = 7 := by
    have h7m : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7d, hb0⟩
    rw [hpf] at h7m; simp only [Finset.mem_insert, Finset.mem_singleton] at h7m
    have hle : p0 ≤ 7 := by rcases h7m with h | h | h | h | h | h | h <;> linarith only [h, h01, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge7 p0 hp0 h0d)
  subst hp0_eq
  have hge13 : ∀ p : ℕ, p.Prime → 7 < p → p ∣ b → 13 ≤ p := by
    intro p hp h7p hd
    have ho := hodd_p hp hd
    by_contra hlt; push Not at hlt
    interval_cases p <;> first | exact h11b hd | exact absurd ho (by decide) | exact absurd hp (by norm_num)
  have hp1_eq : p1 = 13 := by
    have h13m : 13 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13d, hb0⟩
    rw [hpf] at h13m; simp only [Finset.mem_insert, Finset.mem_singleton] at h13m
    have hle : p1 ≤ 13 := by rcases h13m with h | h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge13 p1 hp1 h01 h1d)
  subst hp1_eq
  have handle_17 : 17 ∣ b → False := by
    intro h17d
    have hge17 : ∀ p : ℕ, p.Prime → 13 < p → p ∣ b → 17 ≤ p := by
      intro p hp h13p hd; have ho := hodd_p hp hd; by_contra hlt; push Not at hlt
      interval_cases p <;> first | exact absurd ho (by decide) | exact absurd hp (by norm_num)
    have hp2_eq : p2 = 17 := by
      have h17m : 17 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17d, hb0⟩
      rw [hpf] at h17m; simp only [Finset.mem_insert, Finset.mem_singleton] at h17m
      have hle : p2 ≤ 17 := by rcases h17m with h | h | h | h | h | h | h <;> linarith only [h, h23, h34, h45, h56]
      exact le_antisymm hle (hge17 p2 hp2 h12 h2d)
    subst hp2_eq

    by_cases h3_cut : 37 ≤ p3
    · have h4_cut : 39 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
      have h5_cut : 41 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
      have h6_cut : 43 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut h56) (by decide) hp6_o
      exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) hp3 hp4 hp5 hp6 (by norm_num) (by norm_num) h23 h34 h45 h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl le_rfl le_rfl h3_cut h4_cut h5_cut h6_cut (by norm_num)
    · have h3_lo : 19 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
      have h3_hi : p3 ≤ 31 := (gap_31_37 hp3).resolve_right h3_cut
      have h3_list := primes_19_31 h3_lo h3_hi hp3
      simp only [Finset.mem_insert, Finset.mem_singleton] at h3_list
      rcases h3_list with rfl | rfl | rfl | rfl
      · exact elimA_19 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
      · exact elimA_23 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
      · exact elimA_29 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
      · exact elimA_31 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
  rcases hor with h17d | ⟨h19d, h23d⟩
  · exact handle_17 h17d
  · by_cases h17d : 17 ∣ b
    · exact handle_17 h17d
    · have hge19 : ∀ p : ℕ, p.Prime → 13 < p → p ∣ b → 19 ≤ p := by
        intro p hp h13p hd; have ho := hodd_p hp hd; by_contra hlt; push Not at hlt
        interval_cases p <;> first | exact h17d hd | exact absurd ho (by decide) | exact absurd hp (by norm_num)
      have hp2_eq : p2 = 19 := by
        have h19m : 19 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19d, hb0⟩
        rw [hpf] at h19m; simp only [Finset.mem_insert, Finset.mem_singleton] at h19m
        have hle : p2 ≤ 19 := by rcases h19m with h | h | h | h | h | h | h <;> linarith only [h, h23, h34, h45, h56]
        exact le_antisymm hle (hge19 p2 hp2 h12 h2d)
      subst hp2_eq
      have hge23 : ∀ p : ℕ, p.Prime → 19 < p → p ∣ b → 23 ≤ p := by
        intro p hp h19p hd; have ho := hodd_p hp hd; by_contra hlt; push Not at hlt
        interval_cases p <;> first | exact absurd ho (by decide) | exact absurd hp (by norm_num)
      have hp3_eq : p3 = 23 := by
        have h23m : 23 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h23d, hb0⟩
        rw [hpf] at h23m; simp only [Finset.mem_insert, Finset.mem_singleton] at h23m
        have hle : p3 ≤ 23 := by rcases h23m with h | h | h | h | h | h | h <;> linarith only [h, h34, h45, h56]
        exact le_antisymm hle (hge23 p3 hp3 h23 h3d)
      subst hp3_eq
      by_cases h4_cut : 41 ≤ p4
      · have h5_cut : 43 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
        have h6_cut : 45 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_cut h56) (by decide) hp6_o
        exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          le_rfl le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
      · have h4_lo : 29 ≤ p4 := by have := odd_ge_of_gt h34 (by decide) hp4_o; by_contra hlt; push Not at hlt; interval_cases p4 <;> exact absurd hp4 (by norm_num)
        have h4_hi : p4 ≤ 37 := (gap_37_41 hp4).resolve_right h4_cut
        have h4_list := primes_29_37 h4_lo h4_hi hp4
        simp only [Finset.mem_insert, Finset.mem_singleton] at h4_list
        rcases h4_list with rfl | rfl | rfl
        · exact elimB_29 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
        · exact elimB_31 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf
        · exact elimB_37 h1 h2 hb0 hodd h3b h5b hc7 h49 h11b h169 hsq hbads hmod4 heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h0d h1d h2d h3d h4d h5d h6d hpf

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1