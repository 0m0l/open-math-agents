import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Seven primes with 11 present, 13 absent and 17 or 19 present

The original Lean statement is by @mgv27. The factorization, divisor-sum
estimates, exponent exclusions at 7, 11 and 19, and decomposition are
adapted from @jacobtop-tcg's work in PR #354669. Here the four intermediate
primes are bounded in succession. The resulting intervals use both
bounds on each ratio, including exact values when a small exponent is fixed.

Source: https://github.com/lefttosolve2/open-math-agents/pull/354669
-/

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

private lemma euler_bad_2801 : (3 : ZMod 2801) ^ ((2801 - 1) / 2) ≠ 1 := by
  have : NeZero 2801 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 2801) ^ 2 = (9 : ZMod 2801) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 2801 = 9)
  have p_4 : (3 : ZMod 2801) ^ 4 = (81 : ZMod 2801) := by
    have hs : (3 : ZMod 2801) ^ 4 = (3 : ZMod 2801) ^ 2 * (3 : ZMod 2801) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 2801 = 81)
  have p_8 : (3 : ZMod 2801) ^ 8 = (959 : ZMod 2801) := by
    have hs : (3 : ZMod 2801) ^ 8 = (3 : ZMod 2801) ^ 4 * (3 : ZMod 2801) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 2801 = 959)
  have p_16 : (3 : ZMod 2801) ^ 16 = (953 : ZMod 2801) := by
    have hs : (3 : ZMod 2801) ^ 16 = (3 : ZMod 2801) ^ 8 * (3 : ZMod 2801) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (959 * 959) % 2801 = 953)
  have p_32 : (3 : ZMod 2801) ^ 32 = (685 : ZMod 2801) := by
    have hs : (3 : ZMod 2801) ^ 32 = (3 : ZMod 2801) ^ 16 * (3 : ZMod 2801) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (953 * 953) % 2801 = 685)
  have p_64 : (3 : ZMod 2801) ^ 64 = (1458 : ZMod 2801) := by
    have hs : (3 : ZMod 2801) ^ 64 = (3 : ZMod 2801) ^ 32 * (3 : ZMod 2801) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (685 * 685) % 2801 = 1458)
  have p_128 : (3 : ZMod 2801) ^ 128 = (2606 : ZMod 2801) := by
    have hs : (3 : ZMod 2801) ^ 128 = (3 : ZMod 2801) ^ 64 * (3 : ZMod 2801) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (1458 * 1458) % 2801 = 2606)
  have p_256 : (3 : ZMod 2801) ^ 256 = (1612 : ZMod 2801) := by
    have hs : (3 : ZMod 2801) ^ 256 = (3 : ZMod 2801) ^ 128 * (3 : ZMod 2801) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (2606 * 2606) % 2801 = 1612)
  have p_512 : (3 : ZMod 2801) ^ 512 = (2017 : ZMod 2801) := by
    have hs : (3 : ZMod 2801) ^ 512 = (3 : ZMod 2801) ^ 256 * (3 : ZMod 2801) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (1612 * 1612) % 2801 = 2017)
  have p_1024 : (3 : ZMod 2801) ^ 1024 = (1237 : ZMod 2801) := by
    have hs : (3 : ZMod 2801) ^ 1024 = (3 : ZMod 2801) ^ 512 * (3 : ZMod 2801) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (2017 * 2017) % 2801 = 1237)
  have hval : (3 : ZMod 2801) ^ ((2801 - 1) / 2) = (2800 : ZMod 2801) := by
    have hexp : (2801 - 1) / 2 = 8 + 16 + 32 + 64 + 256 + 1024 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 2801) ^ k) hexp
    rw [hp]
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
    exact zmul_step (by norm_num : (1302 * 1237) % 2801 = 2800)
  intro h; rw [hval] at h
  change ((2800 : ℕ) : ZMod 2801) = ((1 : ℕ) : ZMod 2801) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_29 : (3 : ZMod 29) ^ ((29 - 1) / 2) ≠ 1 := by
  have : NeZero 29 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 29) ^ 2 = (9 : ZMod 29) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 29 = 9)
  have p_4 : (3 : ZMod 29) ^ 4 = (23 : ZMod 29) := by
    have hs : (3 : ZMod 29) ^ 4 = (3 : ZMod 29) ^ 2 * (3 : ZMod 29) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 29 = 23)
  have p_8 : (3 : ZMod 29) ^ 8 = (7 : ZMod 29) := by
    have hs : (3 : ZMod 29) ^ 8 = (3 : ZMod 29) ^ 4 * (3 : ZMod 29) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (23 * 23) % 29 = 7)
  have hval : (3 : ZMod 29) ^ ((29 - 1) / 2) = (28 : ZMod 29) := by
    have hexp : (29 - 1) / 2 = 2 + 4 + 8 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 29) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_4]
    rw [p_8]
    rw [show (9 : ZMod 29) * (23 : ZMod 29) = (4 : ZMod 29) from zmul_step (by norm_num : (9 * 23) % 29 = 4)]
    exact zmul_step (by norm_num : (4 * 7) % 29 = 28)
  intro h; rw [hval] at h
  change ((28 : ℕ) : ZMod 29) = ((1 : ℕ) : ZMod 29) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_1123 : (3 : ZMod 1123) ^ ((1123 - 1) / 2) ≠ 1 := by
  have : NeZero 1123 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 1123) ^ 2 = (9 : ZMod 1123) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 1123 = 9)
  have p_4 : (3 : ZMod 1123) ^ 4 = (81 : ZMod 1123) := by
    have hs : (3 : ZMod 1123) ^ 4 = (3 : ZMod 1123) ^ 2 * (3 : ZMod 1123) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 1123 = 81)
  have p_8 : (3 : ZMod 1123) ^ 8 = (946 : ZMod 1123) := by
    have hs : (3 : ZMod 1123) ^ 8 = (3 : ZMod 1123) ^ 4 * (3 : ZMod 1123) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 1123 = 946)
  have p_16 : (3 : ZMod 1123) ^ 16 = (1008 : ZMod 1123) := by
    have hs : (3 : ZMod 1123) ^ 16 = (3 : ZMod 1123) ^ 8 * (3 : ZMod 1123) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (946 * 946) % 1123 = 1008)
  have p_32 : (3 : ZMod 1123) ^ 32 = (872 : ZMod 1123) := by
    have hs : (3 : ZMod 1123) ^ 32 = (3 : ZMod 1123) ^ 16 * (3 : ZMod 1123) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (1008 * 1008) % 1123 = 872)
  have p_64 : (3 : ZMod 1123) ^ 64 = (113 : ZMod 1123) := by
    have hs : (3 : ZMod 1123) ^ 64 = (3 : ZMod 1123) ^ 32 * (3 : ZMod 1123) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (872 * 872) % 1123 = 113)
  have p_128 : (3 : ZMod 1123) ^ 128 = (416 : ZMod 1123) := by
    have hs : (3 : ZMod 1123) ^ 128 = (3 : ZMod 1123) ^ 64 * (3 : ZMod 1123) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (113 * 113) % 1123 = 416)
  have p_256 : (3 : ZMod 1123) ^ 256 = (114 : ZMod 1123) := by
    have hs : (3 : ZMod 1123) ^ 256 = (3 : ZMod 1123) ^ 128 * (3 : ZMod 1123) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (416 * 416) % 1123 = 114)
  have p_512 : (3 : ZMod 1123) ^ 512 = (643 : ZMod 1123) := by
    have hs : (3 : ZMod 1123) ^ 512 = (3 : ZMod 1123) ^ 256 * (3 : ZMod 1123) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (114 * 114) % 1123 = 643)
  have hval : (3 : ZMod 1123) ^ ((1123 - 1) / 2) = (1122 : ZMod 1123) := by
    have hexp : (1123 - 1) / 2 = 1 + 16 + 32 + 512 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 1123) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_16]
    rw [p_32]
    rw [p_512]
    rw [show (3 : ZMod 1123) * (1008 : ZMod 1123) = (778 : ZMod 1123) from zmul_step (by norm_num : (3 * 1008) % 1123 = 778)]
    rw [show (778 : ZMod 1123) * (872 : ZMod 1123) = (124 : ZMod 1123) from zmul_step (by norm_num : (778 * 872) % 1123 = 124)]
    exact zmul_step (by norm_num : (124 * 643) % 1123 = 1122)
  intro h; rw [hval] at h
  change ((1122 : ℕ) : ZMod 1123) = ((1 : ℕ) : ZMod 1123) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_43 : (3 : ZMod 43) ^ ((43 - 1) / 2) ≠ 1 := by
  have : NeZero 43 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 43) ^ 2 = (9 : ZMod 43) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 43 = 9)
  have p_4 : (3 : ZMod 43) ^ 4 = (38 : ZMod 43) := by
    have hs : (3 : ZMod 43) ^ 4 = (3 : ZMod 43) ^ 2 * (3 : ZMod 43) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 43 = 38)
  have p_8 : (3 : ZMod 43) ^ 8 = (25 : ZMod 43) := by
    have hs : (3 : ZMod 43) ^ 8 = (3 : ZMod 43) ^ 4 * (3 : ZMod 43) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (38 * 38) % 43 = 25)
  have p_16 : (3 : ZMod 43) ^ 16 = (23 : ZMod 43) := by
    have hs : (3 : ZMod 43) ^ 16 = (3 : ZMod 43) ^ 8 * (3 : ZMod 43) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (25 * 25) % 43 = 23)
  have hval : (3 : ZMod 43) ^ ((43 - 1) / 2) = (42 : ZMod 43) := by
    have hexp : (43 - 1) / 2 = 1 + 4 + 16 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 43) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_4]
    rw [p_16]
    rw [show (3 : ZMod 43) * (38 : ZMod 43) = (28 : ZMod 43) from zmul_step (by norm_num : (3 * 38) % 43 = 28)]
    exact zmul_step (by norm_num : (28 * 23) % 43 = 42)
  intro h; rw [hval] at h
  change ((42 : ℕ) : ZMod 43) = ((1 : ℕ) : ZMod 43) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_15797 : (3 : ZMod 15797) ^ ((15797 - 1) / 2) ≠ 1 := by
  have : NeZero 15797 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 15797) ^ 2 = (9 : ZMod 15797) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 15797 = 9)
  have p_4 : (3 : ZMod 15797) ^ 4 = (81 : ZMod 15797) := by
    have hs : (3 : ZMod 15797) ^ 4 = (3 : ZMod 15797) ^ 2 * (3 : ZMod 15797) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 15797 = 81)
  have p_8 : (3 : ZMod 15797) ^ 8 = (6561 : ZMod 15797) := by
    have hs : (3 : ZMod 15797) ^ 8 = (3 : ZMod 15797) ^ 4 * (3 : ZMod 15797) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 15797 = 6561)
  have p_16 : (3 : ZMod 15797) ^ 16 = (15693 : ZMod 15797) := by
    have hs : (3 : ZMod 15797) ^ 16 = (3 : ZMod 15797) ^ 8 * (3 : ZMod 15797) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 15797 = 15693)
  have p_32 : (3 : ZMod 15797) ^ 32 = (10816 : ZMod 15797) := by
    have hs : (3 : ZMod 15797) ^ 32 = (3 : ZMod 15797) ^ 16 * (3 : ZMod 15797) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (15693 * 15693) % 15797 = 10816)
  have p_64 : (3 : ZMod 15797) ^ 64 = (9071 : ZMod 15797) := by
    have hs : (3 : ZMod 15797) ^ 64 = (3 : ZMod 15797) ^ 32 * (3 : ZMod 15797) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (10816 * 10816) % 15797 = 9071)
  have p_128 : (3 : ZMod 15797) ^ 128 = (12265 : ZMod 15797) := by
    have hs : (3 : ZMod 15797) ^ 128 = (3 : ZMod 15797) ^ 64 * (3 : ZMod 15797) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (9071 * 9071) % 15797 = 12265)
  have p_256 : (3 : ZMod 15797) ^ 256 = (11191 : ZMod 15797) := by
    have hs : (3 : ZMod 15797) ^ 256 = (3 : ZMod 15797) ^ 128 * (3 : ZMod 15797) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (12265 * 12265) % 15797 = 11191)
  have p_512 : (3 : ZMod 15797) ^ 512 = (15662 : ZMod 15797) := by
    have hs : (3 : ZMod 15797) ^ 512 = (3 : ZMod 15797) ^ 256 * (3 : ZMod 15797) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (11191 * 11191) % 15797 = 15662)
  have p_1024 : (3 : ZMod 15797) ^ 1024 = (2428 : ZMod 15797) := by
    have hs : (3 : ZMod 15797) ^ 1024 = (3 : ZMod 15797) ^ 512 * (3 : ZMod 15797) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (15662 * 15662) % 15797 = 2428)
  have p_2048 : (3 : ZMod 15797) ^ 2048 = (2903 : ZMod 15797) := by
    have hs : (3 : ZMod 15797) ^ 2048 = (3 : ZMod 15797) ^ 1024 * (3 : ZMod 15797) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (2428 * 2428) % 15797 = 2903)
  have p_4096 : (3 : ZMod 15797) ^ 4096 = (7608 : ZMod 15797) := by
    have hs : (3 : ZMod 15797) ^ 4096 = (3 : ZMod 15797) ^ 2048 * (3 : ZMod 15797) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (2903 * 2903) % 15797 = 7608)
  have hval : (3 : ZMod 15797) ^ ((15797 - 1) / 2) = (15796 : ZMod 15797) := by
    have hexp : (15797 - 1) / 2 = 2 + 8 + 16 + 64 + 128 + 512 + 1024 + 2048 + 4096 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 15797) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_8]
    rw [p_16]
    rw [p_64]
    rw [p_128]
    rw [p_512]
    rw [p_1024]
    rw [p_2048]
    rw [p_4096]
    rw [show (9 : ZMod 15797) * (6561 : ZMod 15797) = (11658 : ZMod 15797) from zmul_step (by norm_num : (9 * 6561) % 15797 = 11658)]
    rw [show (11658 : ZMod 15797) * (15693 : ZMod 15797) = (3937 : ZMod 15797) from zmul_step (by norm_num : (11658 * 15693) % 15797 = 3937)]
    rw [show (3937 : ZMod 15797) * (9071 : ZMod 15797) = (11307 : ZMod 15797) from zmul_step (by norm_num : (3937 * 9071) % 15797 = 11307)]
    rw [show (11307 : ZMod 15797) * (12265 : ZMod 15797) = (14289 : ZMod 15797) from zmul_step (by norm_num : (11307 * 12265) % 15797 = 14289)]
    rw [show (14289 : ZMod 15797) * (15662 : ZMod 15797) = (14016 : ZMod 15797) from zmul_step (by norm_num : (14289 * 15662) % 15797 = 14016)]
    rw [show (14016 : ZMod 15797) * (2428 : ZMod 15797) = (4110 : ZMod 15797) from zmul_step (by norm_num : (14016 * 2428) % 15797 = 4110)]
    rw [show (4110 : ZMod 15797) * (2903 : ZMod 15797) = (4595 : ZMod 15797) from zmul_step (by norm_num : (4110 * 2903) % 15797 = 4595)]
    exact zmul_step (by norm_num : (4595 * 7608) % 15797 = 15796)
  intro h; rw [hval] at h
  change ((15796 : ℕ) : ZMod 15797) = ((1 : ℕ) : ZMod 15797) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv





private lemma euler_bad_151 : (3 : ZMod 151) ^ ((151 - 1) / 2) ≠ 1 := by
  have : NeZero 151 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 151) ^ 2 = (9 : ZMod 151) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 151 = 9)
  have p_4 : (3 : ZMod 151) ^ 4 = (81 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 4 = (3 : ZMod 151) ^ 2 * (3 : ZMod 151) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 151 = 81)
  have p_8 : (3 : ZMod 151) ^ 8 = (68 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 8 = (3 : ZMod 151) ^ 4 * (3 : ZMod 151) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 151 = 68)
  have p_16 : (3 : ZMod 151) ^ 16 = (94 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 16 = (3 : ZMod 151) ^ 8 * (3 : ZMod 151) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (68 * 68) % 151 = 94)
  have p_32 : (3 : ZMod 151) ^ 32 = (78 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 32 = (3 : ZMod 151) ^ 16 * (3 : ZMod 151) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (94 * 94) % 151 = 78)
  have p_64 : (3 : ZMod 151) ^ 64 = (44 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 64 = (3 : ZMod 151) ^ 32 * (3 : ZMod 151) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (78 * 78) % 151 = 44)
  have hval : (3 : ZMod 151) ^ ((151 - 1) / 2) = (150 : ZMod 151) := by
    have hexp : (151 - 1) / 2 = 1 + 2 + 8 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 151) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_8]
    rw [p_64]
    rw [show (3 : ZMod 151) * (9 : ZMod 151) = (27 : ZMod 151) from zmul_step (by norm_num : (3 * 9) % 151 = 27)]
    rw [show (27 : ZMod 151) * (68 : ZMod 151) = (24 : ZMod 151) from zmul_step (by norm_num : (27 * 68) % 151 = 24)]
    exact zmul_step (by norm_num : (24 * 44) % 151 = 150)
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
    have hs : (3 : ZMod 701) ^ 4 = (3 : ZMod 701) ^ 2 * (3 : ZMod 701) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 701 = 81)
  have p_8 : (3 : ZMod 701) ^ 8 = (252 : ZMod 701) := by
    have hs : (3 : ZMod 701) ^ 8 = (3 : ZMod 701) ^ 4 * (3 : ZMod 701) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 701 = 252)
  have p_16 : (3 : ZMod 701) ^ 16 = (414 : ZMod 701) := by
    have hs : (3 : ZMod 701) ^ 16 = (3 : ZMod 701) ^ 8 * (3 : ZMod 701) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (252 * 252) % 701 = 414)
  have p_32 : (3 : ZMod 701) ^ 32 = (352 : ZMod 701) := by
    have hs : (3 : ZMod 701) ^ 32 = (3 : ZMod 701) ^ 16 * (3 : ZMod 701) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (414 * 414) % 701 = 352)
  have p_64 : (3 : ZMod 701) ^ 64 = (528 : ZMod 701) := by
    have hs : (3 : ZMod 701) ^ 64 = (3 : ZMod 701) ^ 32 * (3 : ZMod 701) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (352 * 352) % 701 = 528)
  have p_128 : (3 : ZMod 701) ^ 128 = (487 : ZMod 701) := by
    have hs : (3 : ZMod 701) ^ 128 = (3 : ZMod 701) ^ 64 * (3 : ZMod 701) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (528 * 528) % 701 = 487)
  have p_256 : (3 : ZMod 701) ^ 256 = (231 : ZMod 701) := by
    have hs : (3 : ZMod 701) ^ 256 = (3 : ZMod 701) ^ 128 * (3 : ZMod 701) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (487 * 487) % 701 = 231)
  have hval : (3 : ZMod 701) ^ ((701 - 1) / 2) = (700 : ZMod 701) := by
    have hexp : (701 - 1) / 2 = 2 + 4 + 8 + 16 + 64 + 256 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 701) ^ k) hexp
    rw [hp]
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
    exact zmul_step (by norm_num : (88 * 231) % 701 = 700)
  intro h; rw [hval] at h
  change ((700 : ℕ) : ZMod 701) = ((1 : ℕ) : ZMod 701) at h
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

private def SqHyps (b : ℕ) : Prop :=
  (17 ∣ b → 289 ∣ b) ∧ (19 ∣ b → 361 ∣ b) ∧ (23 ∣ b → 529 ∣ b) ∧ (29 ∣ b → 841 ∣ b) ∧
  (31 ∣ b → 961 ∣ b) ∧ (37 ∣ b → 1369 ∣ b) ∧ (41 ∣ b → 1681 ∣ b) ∧ (43 ∣ b → 1849 ∣ b) ∧
  (53 ∣ b → 2809 ∣ b)

private def BadSigHyps (b : ℕ) : Prop :=
  ¬ 3 ∣ sigma 1 (b ^ 2) ∧ ¬ 5 ∣ sigma 1 (b ^ 2) ∧ ¬ 7 ∣ sigma 1 (b ^ 2) ∧
  ¬ 17 ∣ sigma 1 (b ^ 2) ∧ ¬ 19 ∣ sigma 1 (b ^ 2) ∧ ¬ 31 ∣ sigma 1 (b ^ 2) ∧
  ¬ 67 ∣ sigma 1 (b ^ 2) ∧ ¬ 307 ∣ sigma 1 (b ^ 2) ∧ ¬ 1723 ∣ sigma 1 (b ^ 2)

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

private lemma lo_7_6 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 49 ∣ b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 16148168401 * 7 ^ (2 * b.factorization 7) ≤ 13841287201 * sigma 1 (7 ^ (2 * b.factorization 7)) := by
  have he2 : 2 ≤ b.factorization 7 := by rw [show (49 : ℕ) = 7 ^ 2 by norm_num] at hd2; exact ((by norm_num : Nat.Prime 7).pow_dvd_iff_le_factorization hb0).mp hd2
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
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 7 := by
    by_contra hlt
    have heqk : b.factorization 7 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 1123 ∣ sigma 1 (7 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 1123 (by norm_num) (by norm_num) euler_bad_1123 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 7) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_11_6 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 121 ∣ b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 3452271214393 * 11 ^ (2 * b.factorization 11) ≤ 3138428376721 * sigma 1 (11 ^ (2 * b.factorization 11)) := by
  have he2 : 2 ≤ b.factorization 11 := by rw [show (121 : ℕ) = 11 ^ 2 by norm_num] at hd2; exact ((by norm_num : Nat.Prime 11).pow_dvd_iff_le_factorization hb0).mp hd2
  have he3 : 3 ≤ b.factorization 11 := by
    by_contra hlt
    have heqk : b.factorization 11 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (11 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 11 := by
    by_contra hlt
    have heqk : b.factorization 11 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (11 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 43 (by norm_num) (by norm_num) euler_bad_43 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 11 := by
    by_contra hlt
    have heqk : b.factorization 11 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (11 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 11 := by
    by_contra hlt
    have heqk : b.factorization 11 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 15797 ∣ sigma 1 (11 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 15797 (by norm_num) (by norm_num) euler_bad_15797 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 11) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_19_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 19 ∣ b) (hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 6471681049901 * 19 ^ (2 * b.factorization 19) ≤ 6131066257801 * sigma 1 (19 ^ (2 * b.factorization 19)) := by
  have hsqp : 361 ∣ b := hsq.2.1 hd
  have he2 : 2 ≤ b.factorization 19 := by rw [show (361 : ℕ) = 19 ^ 2 by norm_num] at hsqp; exact ((by norm_num : Nat.Prime 19).pow_dvd_iff_le_factorization hb0).mp hsqp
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
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 19) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h


/- Bounds on the ratio of a single prime power. For exponent one we can
use the same exact ratio on both sides. -/
private lemma consecutive (x n : ℕ) : x ≤ n ∨ n + 1 ≤ x := by omega

private def Band (p e n d u v : ℕ) : Prop :=
  0 < d ∧ n * p ^ (2 * e) ≤ d * sigma 1 (p ^ (2 * e)) ∧
    v * sigma 1 (p ^ (2 * e)) ≤ u * p ^ (2 * e) ∧ v ≤ p ^ (2 * e)

private lemma band_basic {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    Band p e (p ^ 2 + p + 1) (p ^ 2) p (p - 1) :=
  ⟨pow_pos hp.pos _, lo_mono hp he le_rfl, up_mono hp hp.one_lt le_rfl,
    le_trans (Nat.sub_le _ _) (Nat.le_self_pow (by omega) p)⟩

private lemma band_two {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    Band p e (1 + p + p ^ 2 + p ^ 3 + p ^ 4) (p ^ 4) p (p - 1) := by
  refine ⟨pow_pos hp.pos _, ?_, up_mono hp hp.one_lt le_rfl,
    le_trans (Nat.sub_le _ _) (Nat.le_self_pow (by omega) p)⟩
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simpa only [pow_zero, pow_one, zero_add] using h

private lemma band_exact {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    Band p e (1 + p + p ^ 2) (p ^ 2) (1 + p + p ^ 2) (p ^ 2) := by
  subst e
  have h : sigma 1 (p ^ (2 * 1)) = 1 + p + p ^ 2 := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp
  unfold Band
  rw [h, mul_one, mul_comm (1 + p + p ^ 2) (p ^ 2)]
  exact ⟨pow_pos hp.pos _, le_rfl, le_rfl, le_rfl⟩

private lemma band_three {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    Band p e (1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6) (p ^ 6) p (p - 1) := by
  refine ⟨pow_pos hp.pos _, ?_, up_mono hp hp.one_lt le_rfl,
    le_trans (Nat.sub_le _ _) (Nat.le_self_pow (by omega) p)⟩
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at h
  simpa only [pow_zero, pow_one, zero_add] using h

private lemma band_exact_two {p e : ℕ} (hp : p.Prime) (he : e = 2) :
    Band p e (1 + p + p ^ 2 + p ^ 3 + p ^ 4) (p ^ 4)
      (1 + p + p ^ 2 + p ^ 3 + p ^ 4) (p ^ 4) := by
  subst e
  have h : sigma 1 (p ^ (2 * 2)) = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp
  unfold Band
  rw [h, show (2 : ℕ) * 2 = 4 by rfl, mul_comm (1 + p + p ^ 2 + p ^ 3 + p ^ 4) (p ^ 4)]
  exact ⟨pow_pos hp.pos _, le_rfl, le_rfl, le_rfl⟩

private lemma band_exact_three {p e : ℕ} (hp : p.Prime) (he : e = 3) :
    Band p e (1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6) (p ^ 6)
      (1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6) (p ^ 6) := by
  subst e
  have h : sigma 1 (p ^ (2 * 3)) = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6 := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp
  unfold Band
  rw [h, show (2 : ℕ) * 3 = 6 by rfl, mul_comm (1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6) (p ^ 6)]
  exact ⟨pow_pos hp.pos _, le_rfl, le_rfl, le_rfl⟩

private lemma band_four {p e : ℕ} (hp : p.Prime) (he : 4 ≤ e) :
    Band p e (1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8) (p ^ 8) p (p - 1) := by
  refine ⟨pow_pos hp.pos _, ?_, up_mono hp hp.one_lt le_rfl,
    le_trans (Nat.sub_le _ _) (Nat.le_self_pow (by omega) p)⟩
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simpa only [pow_zero, pow_one, zero_add] using h

private lemma close_band {b p0 p1 p2 p3 p4 p5 p6 n0 d0 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 u2 v2 u3 v3 u4 v4 u5 v5 : ℕ}
    (Nlo Mup : ℕ)
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : b.primeFactors = {p0, p1, p2, p3, p4, p5, p6})
    (hd0 : 0 < d0) (hd1 : 0 < d1)
    (hq0 : 1 < p0) (hq1 : 1 < p1) (hM1 : 1 < Mup)
    (hl0 : n0 * p0 ^ (2 * b.factorization p0) ≤ d0 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : n1 * p1 ^ (2 * b.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (bd : Band p2 (b.factorization p2) n2 d2 u2 v2)
    (bc : Band p3 (b.factorization p3) n3 d3 u3 v3)
    (ba : Band p4 (b.factorization p4) n4 d4 u4 v4)
    (bb : Band p5 (b.factorization p5) n5 d5 u5 v5)
    (hsplit : p6 ≤ Nlo ∨ Mup ≤ p6)
    (hr_lo : 3 * (d0 * d1 * d2 * d3 * d4 * d5 * Nlo ^ 2) ≤
      2 * (n0 * n1 * n2 * n3 * n4 * n5 * (Nlo ^ 2 + Nlo + 1)))
    (hr_up : 2 * (p0 * p1 * u2 * u3 * u4 * u5 * Mup) <
      3 * ((p0 - 1) * (p1 - 1) * v2 * v3 * v4 * v5 * (Mup - 1))) :
    False := by
  obtain ⟨hbsq, hs0⟩ := factor_b7 hb0 hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
  have hb_ge : ∀ {p : ℕ}, p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he6 : 1 ≤ b.factorization p6 := hb_ge hp6 (by rw [hpf]; simp)
  obtain ⟨hd2, hl2, hu2, h2p⟩ := bd
  obtain ⟨hd3, hl3, hu3, h3p⟩ := bc
  obtain ⟨hd4, hl4, hu4, h4p⟩ := ba
  obtain ⟨hd5, hl5, hu5, h5p⟩ := bb
  rcases hsplit with hlo | hup
  · have hl6 := lo_mono hp6 he6 hlo
    have hL := lo_step (lo_step (lo_step (lo_step (lo_step (lo_step hl0 hl1) hl2) hl3) hl4) hl5) hl6
    rw [← hbsq, ← hs0] at hL
    have hNlo : 0 < Nlo := lt_of_lt_of_le hp6.pos hlo
    exact elim_lower3 (by positivity) heq hb0 hL hr_lo
  · have he0 := hb_ge hp0 (by rw [hpf]; simp)
    have he1 := hb_ge hp1 (by rw [hpf]; simp)
    have hu0 := up_mono (e := b.factorization p0) hp0 hq0 le_rfl
    have hu1 := up_mono (e := b.factorization p1) hp1 hq1 le_rfl
    have hu6 := up_mono (e := b.factorization p6) hp6 hM1 hup
    have hU := up_step (up_step (up_step (up_step (up_step (up_step hu0 hu1) hu2) hu3) hu4) hu5) hu6
    rw [← hbsq, ← hs0] at hU
    have h0p : p0 - 1 < p0 ^ (2 * b.factorization p0) :=
      lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
        (le_trans le_rfl (Nat.le_self_pow (by linarith only [he0]) p0))
    have h1p : p1 - 1 ≤ p1 ^ (2 * b.factorization p1) :=
      le_trans (Nat.sub_le p1 1) (le_trans le_rfl (Nat.le_self_pow (by linarith only [he1]) p1))
    have h6p : Mup - 1 ≤ p6 ^ (2 * b.factorization p6) :=
      le_trans (Nat.sub_le Mup 1) (le_trans hup (Nat.le_self_pow (by linarith only [he6]) p6))
    have hDb : (p0 - 1) * (p1 - 1) * v2 * v3 * v4 * v5 * (Mup - 1) < b ^ 2 := by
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
    exact elim_upper3 heq hb0 hDb hU hr_up



private lemma band19 {b : ℕ} (hb0 : b ≠ 0) (hd : 19 ∣ b) (hsq : SqHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    Band 19 (b.factorization 19) 6471681049901 6131066257801 19 (19 - 1) := by
  have hp : Nat.Prime 19 := by decide
  have he := (hp.dvd_iff_one_le_factorization hb0).mp hd
  exact ⟨by decide, lo_19_5 hb0 hd hsq heq hs_e hbads, up_mono hp hp.one_lt le_rfl,
    le_trans (Nat.sub_le _ _) (Nat.le_self_pow (by omega) 19)⟩

private lemma third_factor {p b : ℕ} (hb0 : b ≠ 0) (hd : p ∣ b) (hp : p.Prime)
    (h3 : 3 ∣ 1 + p + p ^ 2) (hbads : BadSigHyps b) : 2 ≤ b.factorization p := by
  have he := (hp.dvd_iff_one_le_factorization hb0).mp hd
  by_contra hh
  have ht : b.factorization p = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hh)) he
  have hdiv : 3 ∣ sigma 1 (p ^ (2 * 1)) := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simpa using h3
  exact hbads.1 (dvd_sigma_of_factorization_eq hb0 hp ht hdiv)


private lemma skip241 {q : ℕ} (h : q ≠ 241) : q ≤ 240 ∨ 242 ≤ q := by omega

private def screened (xs : List ℕ) (a size : ℕ) : Bool :=
  (List.range size).all fun j =>
    decide (a + j ∈ xs) || [2, 3, 5, 7, 11, 13, 17, 19, 23].any
      (fun d => decide (1 < d ∧ d < a + j ∧ d ∣ a + j))

private lemma screened_mem {q a size : ℕ} (xs : List ℕ)
    (hp : q.Prime) (hlo : a ≤ q) (hhi : q < a + size)
    (hs : screened xs a size = true) : q ∈ xs := by
  unfold screened at hs
  have hw := (List.all_eq_true.mp hs) (q - a) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hlo, Bool.or_eq_true] at hw
  rcases hw with hw | hw
  · exact of_decide_eq_true hw
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hw
    have hv : 1 < d ∧ d < q ∧ d ∣ q := of_decide_eq_true hd
    exact (ne_of_lt hv.2.1 ((Nat.dvd_prime_two_le hp hv.1).mp hv.2.2)).elim

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_19_29 {x : ℕ} (l : 157 < x) (u : x < 331)
    (hp : x.Prime) : x ∈ ([163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ) := by
  exact screened_mem (a := 158) (size := 173) [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_19_29 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 19) (hp4 : Nat.Prime 29) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 19) (h34 : 19 < 29) (h45 : 29 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 29 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 19, 29, p5, p6}) : False := by
  by_cases hcut : 331 ≤ p5
  · have u6 : 332 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have b3 := band19 hb0 h3d hsq heq hs_e hbads
  have he4 : 2 ≤ b.factorization 29 := by
    have hsq' : 841 ∣ b := hsq.2.2.2.1 h4d
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  by_cases hsmall : p5 ≤ 157
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_17_19_29 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
    · have b2 := band_exact_two hp2 hh.symm
      rcases eq_or_lt_of_le he5 with hh | he5
      · have b5 := band_exact hp5 hh.symm
        rcases eq_or_lt_of_le (show 2 ≤ _ from he4) with hh | he4
        · have b4 := band_exact_two hp4 hh.symm
          exact close_band 14662 14663 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 14662) (by decide) (by decide)
        · have b4 := band_three hp4 he4
          exact close_band 14672 14673 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 14672) (by decide) (by decide)
      · have b5 := band_two hp5 he5
        rcases eq_or_lt_of_le (show 2 ≤ _ from he4) with hh | he4
        · have b4 := band_exact_two hp4 hh.symm
          exact close_band 14712 14713 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 14712) (by decide) (by decide)
        · have b4 := band_three hp4 he4
          exact close_band 14722 14723 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 14722) (by decide) (by decide)
    · have b2 := band_three hp2 he2
      rcases eq_or_lt_of_le he5 with hh | he5
      · have b5 := band_exact hp5 hh.symm
        rcases eq_or_lt_of_le (show 2 ≤ _ from he4) with hh | he4
        · have b4 := band_exact_two hp4 hh.symm
          exact close_band 14814 14816 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
        · have b4 := band_three hp4 he4
          exact close_band 14825 14827 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b5 := band_two hp5 he5
        rcases eq_or_lt_of_le (show 2 ≤ _ from he4) with hh | he4
        · have b4 := band_exact_two hp4 hh.symm
          exact close_band 14865 14867 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
        · have b4 := band_three hp4 he4
          exact close_band 14876 14878 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
    · have b2 := band_exact_two hp2 hh.symm
      exact close_band 4629 4636 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b2 := band_three hp2 he2
      rcases eq_or_lt_of_le he5 with hh | he5
      · have b5 := band_exact hp5 hh.symm
        exact close_band 4644 4646 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b5 := band_two hp5 he5
        exact close_band 4649 4651 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
    · have b2 := band_exact_two hp2 hh.symm
      exact close_band 2353 2356 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b2 := band_three hp2 he2
      exact close_band 2357 2360 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1614 1617 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1467 1470 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1028 1030 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 974 975 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 974) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 883 884 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 883) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 844 846 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 680 681 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 680) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 579 580 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 579) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 553 555 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 542 543 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 542) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 521 522 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 521) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 493 494 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 493) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 485 486 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 485) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
    · have b2 := band_exact_two hp2 hh.symm
      exact close_band 448 449 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 448) (by decide) (by decide)
    · have b2 := band_three hp2 he2
      exact close_band 449 450 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 449) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
    · have b2 := band_exact_two hp2 hh.symm
      exact close_band 430 431 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 430) (by decide) (by decide)
    · have b2 := band_three hp2 he2
      exact close_band 431 432 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 431) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 415 416 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 415) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
    · have b2 := band_exact_two hp2 hh.symm
      exact close_band 400 401 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 400) (by decide) (by decide)
    · have b2 := band_three hp2 he2
      exact close_band 401 402 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 401) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 396 397 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 396) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 384 385 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 384) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 376 378 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 373 374 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 373) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 357 358 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 357) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 338 339 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 338) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 333 334 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 333) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 331 332 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 331) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 327 328 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 327) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_19_31 {x : ℕ} (l : 113 < x) (u : x < 239)
    (hp : x.Prime) : x ∈ ([127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] : List ℕ) := by
  exact screened_mem (a := 114) (size := 125) [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_19_31 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 19) (hp4 : Nat.Prime 31) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 19) (h34 : 19 < 31) (h45 : 31 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 31 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 19, 31, p5, p6}) : False := by
  by_cases hcut : 239 ≤ p5
  · have u6 : 240 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have b3 := band19 hb0 h3d hsq heq hs_e hbads
  have he4 : 2 ≤ b.factorization 31 := by
    have hsq' : 961 ∣ b := hsq.2.2.2.2.1 h4d
    rw [show (961 : ℕ) = 31 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  by_cases hsmall : p5 ≤ 113
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_17_19_31 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
    · have b2 := band_exact_two hp2 hh.symm
      exact close_band 1616 1619 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b2 := band_three hp2 he2
      rcases eq_or_lt_of_le he5 with hh | he5
      · have b5 := band_exact hp5 hh.symm
        exact close_band 1618 1619 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1618) (by decide) (by decide)
      · have b5 := band_two hp5 he5
        exact close_band 1620 1621 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1620) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
    · have b2 := band_exact_two hp2 hh.symm
      exact close_band 1162 1163 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 1162) (by decide) (by decide)
    · have b2 := band_three hp2 he2
      exact close_band 1163 1164 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 1163) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 835 837 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 767 769 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 559 560 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 559) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 532 533 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 532) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 469 470 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 469) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 422 423 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 422) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 397 398 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 397) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 367 368 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 367) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 342 343 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 342) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 335 336 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 335) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 305 307 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 300 302 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 291 292 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 291) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 287 288 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 287) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 265 266 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 265) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 248 249 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 248) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 243 244 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 243) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 241 242 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 241) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 237 238 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 237) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_19_37 {x : ℕ} (l : 71 < x) (u : x < 149)
    (hp : x.Prime) : x ∈ ([73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139] : List ℕ) := by
  exact screened_mem (a := 72) (size := 77) [73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_19_37 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 19) (hp4 : Nat.Prime 37) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 19) (h34 : 19 < 37) (h45 : 37 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 37 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 19, 37, p5, p6}) : False := by
  by_cases hcut : 149 ≤ p5
  · have u6 : 150 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have b3 := band19 hb0 h3d hsq heq hs_e hbads
  have he4 : 2 ≤ b.factorization 37 := by
    have hsq' : 1369 ∣ b := hsq.2.2.2.2.2.1 h4d
    rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  by_cases hsmall : p5 ≤ 71
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_17_19_37 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he5 with hh | he5
    · have b5 := band_exact hp5 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
      · have b2 := band_exact_two hp2 hh.symm
        exact close_band 8104 8106 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b2 := band_three hp2 he2
        exact close_band 8150 8152 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b5 := band_two hp5 he5
      rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
      · have b2 := band_exact_two hp2 hh.symm
        exact close_band 8276 8278 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b2 := band_three hp2 he2
        exact close_band 8325 8327 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 850 852 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 557 559 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he5 with hh | he5
    · have b5 := band_exact hp5 hh.symm
      exact close_band 382 383 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 382) (by decide) (by decide)
    · have b5 := band_two hp5 he5
      rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
      · have b2 := band_exact_two hp2 hh.symm
        exact close_band 382 383 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 382) (by decide) (by decide)
      · have b2 := band_three hp2 he2
        exact close_band 383 384 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 383) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 281 283 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 252 253 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 252) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    have he5 := third_factor hb0 h5d hp5 (by decide) hbads
    have b5 := band_two hp5 he5
    by_cases hx : p6 = 241
    · subst p6
      have he6 := third_factor hb0 h6d hp6 (by decide) hbads
      have b6 := band_two hp6 he6
      obtain ⟨hbsq, hs0⟩ := factor_b7 hb0 hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
      have hL := lo_step (lo_step (lo_step (lo_step (lo_step (lo_step hl0 hl1)
        b2.2.1) b3.2.1) b4.2.1) b5.2.1) b6.2.1
      rw [← hbsq, ← hs0] at hL
      exact elim_lower3 (by decide) heq hb0 hL (by decide)
    · exact close_band 240 242 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (skip241 hx) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 221 222 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 221) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 213 214 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 213) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 199 200 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 199) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 166 167 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 166) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 160 161 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 160) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 152 153 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 152) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 149 150 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 149) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_19_41 {x : ℕ} (l : 59 < x) (u : x < 127)
    (hp : x.Prime) : x ∈ ([61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113] : List ℕ) := by
  exact screened_mem (a := 60) (size := 67) [61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_19_41 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 19) (hp4 : Nat.Prime 41) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 19) (h34 : 19 < 41) (h45 : 41 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 41 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 19, 41, p5, p6}) : False := by
  by_cases hcut : 127 ≤ p5
  · have u6 : 128 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have b3 := band19 hb0 h3d hsq heq hs_e hbads
  have he4 : 2 ≤ b.factorization 41 := by
    have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h4d
    rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  by_cases hsmall : p5 ≤ 59
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_17_19_41 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he5 with hh | he5
    · have b5 := band_exact hp5 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
      · have b2 := band_exact_two hp2 hh.symm
        exact close_band 10459 10461 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b2 := band_three hp2 he2
        exact close_band 10537 10539 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b5 := band_two hp5 he5
      rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
      · have b2 := band_exact_two hp2 hh.symm
        exact close_band 10964 10966 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b2 := band_three hp2 he2
        exact close_band 11049 11052 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 631 633 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 410 412 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 353 355 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 257 259 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 222 223 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 222) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 188 189 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 188) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 160 161 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 160) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 150 151 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 150) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 146 147 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 146) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 138 139 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 138) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 135 136 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 135) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 129 130 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 129) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_19_43 {x : ℕ} (l : 53 < x) (u : x < 113)
    (hp : x.Prime) : x ∈ ([59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] : List ℕ) := by
  exact screened_mem (a := 54) (size := 59) [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_19_43 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 19) (hp4 : Nat.Prime 43) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 19) (h34 : 19 < 43) (h45 : 43 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 43 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 19, 43, p5, p6}) : False := by
  by_cases hcut : 113 ≤ p5
  · have u6 : 114 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have b3 := band19 hb0 h3d hsq heq hs_e hbads
  have he4 : 2 ≤ b.factorization 43 := by
    have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h4d
    rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  by_cases hsmall : p5 ≤ 53
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_17_19_43 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he5 with hh | he5
    · have b5 := band_exact hp5 hh.symm
      exact close_band 1443 1445 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b5 := band_two hp5 he5
      exact close_band 1453 1456 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he5 with hh | he5
    · have b5 := band_exact hp5 hh.symm
      exact close_band 795 797 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b5 := band_two hp5 he5
      exact close_band 798 799 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 798) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 364 365 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 364) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 278 279 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 278) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 251 252 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 251) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 198 199 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 198) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 177 178 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 177) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 154 155 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 154) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 135 136 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 135) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 128 129 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 128) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 125 126 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 125) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 119 120 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 119) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 117 118 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 117) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_19_47 {x : ℕ} (l : 47 < x) (u : x < 101)
    (hp : x.Prime) : x ∈ ([53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) := by
  exact screened_mem (a := 48) (size := 53) [53, 59, 61, 67, 71, 73, 79, 83, 89, 97] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_19_47 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 19) (hp4 : Nat.Prime 47) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 19) (h34 : 19 < 47) (h45 : 47 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 47 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 19, 47, p5, p6}) : False := by
  by_cases hcut : 101 ≤ p5
  · have u6 : 102 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have b3 := band19 hb0 h3d hsq heq hs_e hbads
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  have li := cases_eliminate_17_19_47 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
      · have b2 := band_exact_two hp2 hh.symm
        exact close_band 1302 1303 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1302) (by decide) (by decide)
      · have b2 := band_three hp2 he2
        exact close_band 1303 1304 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1303) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
      · have b2 := band_exact_two hp2 hh.symm
        exact close_band 1318 1319 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1318) (by decide) (by decide)
      · have b2 := band_three hp2 he2
        exact close_band 1319 1320 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1319) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 367 370 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 304 306 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 209 211 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 177 179 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 166 167 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 166) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 141 142 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 141) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 130 131 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 130) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 117 119 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 106 107 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 106) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_19_53 {x : ℕ} (l : 53 < x) (u : x < 97)
    (hp : x.Prime) : x ∈ ([59, 61, 67, 71, 73, 79, 83, 89] : List ℕ) := by
  exact screened_mem (a := 54) (size := 43) [59, 61, 67, 71, 73, 79, 83, 89] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_19_53 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 19) (hp4 : Nat.Prime 53) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 19) (h34 : 19 < 53) (h45 : 53 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 53 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 19, 53, p5, p6}) : False := by
  by_cases hcut : 97 ≤ p5
  · have u6 : 98 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have b3 := band19 hb0 h3d hsq heq hs_e hbads
  have he4 : 2 ≤ b.factorization 53 := by
    have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h4d
    rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_17_19_53 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 193 194 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 193) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 174 175 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 174) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 138 139 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 138) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 124 125 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 124) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 118 119 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 118) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 105 106 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 105) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 99 100 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 99) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 91 92 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 91) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_19_59 {x : ℕ} (l : 59 < x) (u : x < 83)
    (hp : x.Prime) : x ∈ ([61, 67, 71, 73, 79] : List ℕ) := by
  exact screened_mem (a := 60) (size := 23) [61, 67, 71, 73, 79] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_19_59 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 19) (hp4 : Nat.Prime 59) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 19) (h34 : 19 < 59) (h45 : 59 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 59 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 19, 59, p5, p6}) : False := by
  by_cases hcut : 83 ≤ p5
  · have u6 : 84 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have b3 := band19 hb0 h3d hsq heq hs_e hbads
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  have li := cases_eliminate_17_19_59 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 130 131 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 130) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 109 110 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 109) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 100 101 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 100) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 96 97 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 96) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 87 88 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 87) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_19_61 {x : ℕ} (l : 61 < x) (u : x < 83)
    (hp : x.Prime) : x ∈ ([67, 71, 73, 79] : List ℕ) := by
  exact screened_mem (a := 62) (size := 21) [67, 71, 73, 79] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_19_61 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 19) (hp4 : Nat.Prime 61) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 19) (h34 : 19 < 61) (h45 : 61 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 61 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 19, 61, p5, p6}) : False := by
  by_cases hcut : 83 ≤ p5
  · have u6 : 84 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have b3 := band19 hb0 h3d hsq heq hs_e hbads
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  have li := cases_eliminate_17_19_61 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 103 104 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 103) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 94 95 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 94) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 91 92 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 91) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 83 84 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 83) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_19_67 {x : ℕ} (l : 67 < x) (u : x < 79)
    (hp : x.Prime) : x ∈ ([71, 73] : List ℕ) := by
  exact screened_mem (a := 68) (size := 11) [71, 73] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_19_67 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 19) (hp4 : Nat.Prime 67) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 19) (h34 : 19 < 67) (h45 : 67 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 67 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 19, 67, p5, p6}) : False := by
  by_cases hcut : 79 ≤ p5
  · have u6 : 80 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have b3 := band19 hb0 h3d hsq heq hs_e hbads
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  have li := cases_eliminate_17_19_67 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 83 84 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 83) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 80 81 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 80) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_19_71 {x : ℕ} (l : 71 < x) (u : x < 79)
    (hp : x.Prime) : x ∈ ([73] : List ℕ) := by
  exact screened_mem (a := 72) (size := 7) [73] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_19_71 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 19) (hp4 : Nat.Prime 71) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 19) (h34 : 19 < 71) (h45 : 71 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : 71 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 19, 71, p5, p6}) : False := by
  by_cases hcut : 79 ≤ p5
  · have u6 : 80 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have b3 := band19 hb0 h3d hsq heq hs_e hbads
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  have li := cases_eliminate_17_19_71 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 75 76 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 75) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_19 {x : ℕ} (l : 23 < x) (u : x < 73)
    (hp : x.Prime) : x ∈ ([29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71] : List ℕ) := by
  exact screened_mem (a := 24) (size := 49) [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_19 {b p4 p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 19) (hp4 : Nat.Prime p4) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 19) (h34 : 19 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 19 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 19, p4, p5, p6}) : False := by
  by_cases hcut : 73 ≤ p4
  · have u5 : 74 ≤ p5 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h45)
    have u6 : 75 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt u5 h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt (by decide) (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl hcut u5 u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have b3 := band19 hb0 h3d hsq heq hs_e hbads
  by_cases hsmall : p4 ≤ 23
  · have he := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
    have hl := lo_mono hp4 he hsmall
    have hu : 1 * p5 ^ (2 * b.factorization p5) ≤ 1 * sigma 1 (p5 ^ (2 * b.factorization p5)) := by
      simpa using self_le_sigma_one (pow_ne_zero (2 * b.factorization p5) hp5.ne_zero)
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 hl hu (by decide)
  have li := cases_eliminate_17_19 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eliminate_17_19_29 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_19_31 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_19_37 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_19_41 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_19_43 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_19_47 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_19_53 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_19_59 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_19_61 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_19_67 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_19_71 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_23_29 {x : ℕ} (l : 61 < x) (u : x < 127)
    (hp : x.Prime) : x ∈ ([67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113] : List ℕ) := by
  exact screened_mem (a := 62) (size := 65) [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_23_29 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime 29) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 23) (h34 : 23 < 29) (h45 : 29 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 23, 29, p5, p6}) : False := by
  by_cases hcut : 127 ≤ p5
  · have u6 : 128 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 23 := by
    have hsq' : 529 ∣ b := hsq.2.2.1 h3d
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 29 := by
    have hsq' : 841 ∣ b := hsq.2.2.2.1 h4d
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  by_cases hsmall : p5 ≤ 61
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_17_23_29 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he5 with hh | he5
    · have b5 := band_exact hp5 hh.symm
      exact close_band 1245 1248 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b5 := band_two hp5 he5
      exact close_band 1251 1253 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 604 606 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 489 490 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 489) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 323 324 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 323) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 269 270 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 269) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 220 221 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 220) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 183 184 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 183) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 170 171 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 170) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 164 165 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 164) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 155 156 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 155) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 151 152 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 151) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 144 145 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 144) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_23_31 {x : ℕ} (l : 53 < x) (u : x < 113)
    (hp : x.Prime) : x ∈ ([59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] : List ℕ) := by
  exact screened_mem (a := 54) (size := 59) [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_23_31 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime 31) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 23) (h34 : 23 < 31) (h45 : 31 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 23, 31, p5, p6}) : False := by
  by_cases hcut : 113 ≤ p5
  · have u6 : 114 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 23 := by
    have hsq' : 529 ∣ b := hsq.2.2.1 h3d
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 31 := by
    have hsq' : 961 ∣ b := hsq.2.2.2.2.1 h4d
    rw [show (961 : ℕ) = 31 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  by_cases hsmall : p5 ≤ 53
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_17_23_31 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 953 959 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 620 623 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 322 324 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 253 254 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 253) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 230 231 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 230) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 185 186 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 185) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 166 167 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 166) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 146 147 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 146) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 129 130 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 129) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 122 123 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 122) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 119 120 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 119) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 114 115 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 114) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 112 113 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 112) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_23_37 {x : ℕ} (l : 41 < x) (u : x < 89)
    (hp : x.Prime) : x ∈ ([43, 47, 53, 59, 61, 67, 71, 73, 79, 83] : List ℕ) := by
  exact screened_mem (a := 42) (size := 47) [43, 47, 53, 59, 61, 67, 71, 73, 79, 83] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_23_37 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime 37) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 23) (h34 : 23 < 37) (h45 : 37 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 37 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 23, 37, p5, p6}) : False := by
  by_cases hcut : 89 ≤ p5
  · have u6 : 90 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 23 := by
    have hsq' : 529 ∣ b := hsq.2.2.1 h3d
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 37 := by
    have hsq' : 1369 ∣ b := hsq.2.2.2.2.2.1 h4d
    rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  by_cases hsmall : p5 ≤ 41
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_17_23_37 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 b5.2.1 (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 492 495 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 223 224 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 223) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 155 156 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 155) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 143 144 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 143) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 118 119 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 118) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 107 108 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 107) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 103 104 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 103) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 93 94 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 93) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 88 89 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 88) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_23_41 {x : ℕ} (l : 41 < x) (u : x < 79)
    (hp : x.Prime) : x ∈ ([43, 47, 53, 59, 61, 67, 71, 73] : List ℕ) := by
  exact screened_mem (a := 42) (size := 37) [43, 47, 53, 59, 61, 67, 71, 73] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_23_41 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime 41) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 23) (h34 : 23 < 41) (h45 : 41 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 41 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 23, 41, p5, p6}) : False := by
  by_cases hcut : 79 ≤ p5
  · have u6 : 80 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 23 := by
    have hsq' : 529 ∣ b := hsq.2.2.1 h3d
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 41 := by
    have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h4d
    rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_17_23_41 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 370 371 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 370) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 211 212 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 211) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 139 140 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 139) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 109 110 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 109) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 103 104 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 103) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 89 90 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 89) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 83 84 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 83) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 80 81 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 80) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_23_43 {x : ℕ} (l : 43 < x) (u : x < 79)
    (hp : x.Prime) : x ∈ ([47, 53, 59, 61, 67, 71, 73] : List ℕ) := by
  exact screened_mem (a := 44) (size := 35) [47, 53, 59, 61, 67, 71, 73] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_23_43 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime 43) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 23) (h34 : 23 < 43) (h45 : 43 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 43 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 23, 43, p5, p6}) : False := by
  by_cases hcut : 79 ≤ p5
  · have u6 : 80 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 23 := by
    have hsq' : 529 ∣ b := hsq.2.2.1 h3d
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 43 := by
    have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h4d
    rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_17_23_43 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 169 171 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 120 121 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 120) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 97 98 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 97) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 92 93 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 92) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 81 82 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 81) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 76 77 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 76) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 73 75 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_23_47 {x : ℕ} (l : 47 < x) (u : x < 71)
    (hp : x.Prime) : x ∈ ([53, 59, 61, 67] : List ℕ) := by
  exact screened_mem (a := 48) (size := 23) [53, 59, 61, 67] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_23_47 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime 47) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 23) (h34 : 23 < 47) (h45 : 47 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 47 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 23, 47, p5, p6}) : False := by
  by_cases hcut : 71 ≤ p5
  · have u6 : 72 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 23 := by
    have hsq' : 529 ∣ b := hsq.2.2.1 h3d
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  have li := cases_eliminate_17_23_47 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 96 97 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 96) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 81 82 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 81) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 77 79 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 69 71 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_23_53 {x : ℕ} (l : 53 < x) (u : x < 67)
    (hp : x.Prime) : x ∈ ([59, 61] : List ℕ) := by
  exact screened_mem (a := 54) (size := 13) [59, 61] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_23_53 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime 53) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 23) (h34 : 23 < 53) (h45 : 53 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : 53 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 23, 53, p5, p6}) : False := by
  by_cases hcut : 67 ≤ p5
  · have u6 : 68 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 23 := by
    have hsq' : 529 ∣ b := hsq.2.2.1 h3d
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 53 := by
    have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h4d
    rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_17_23_53 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 68 69 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 68) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 65 66 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 65) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_23 {x : ℕ} (l : 23 < x) (u : x < 59)
    (hp : x.Prime) : x ∈ ([29, 31, 37, 41, 43, 47, 53] : List ℕ) := by
  exact screened_mem (a := 24) (size := 35) [29, 31, 37, 41, 43, 47, 53] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_23 {b p4 p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime p4) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 23) (h34 : 23 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 23 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 23, p4, p5, p6}) : False := by
  by_cases hcut : 59 ≤ p4
  · have u5 : 60 ≤ p5 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h45)
    have u6 : 61 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt u5 h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt (by decide) (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl hcut u5 u6 (by decide)
  have li := cases_eliminate_17_23 h34 (Nat.lt_of_not_ge hcut) hp4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eliminate_17_23_29 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_23_31 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_23_37 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_23_41 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_23_43 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_23_47 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_23_53 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_29_31 {x : ℕ} (l : 31 < x) (u : x < 73)
    (hp : x.Prime) : x ∈ ([37, 41, 43, 47, 53, 59, 61, 67, 71] : List ℕ) := by
  exact screened_mem (a := 32) (size := 41) [37, 41, 43, 47, 53, 59, 61, 67, 71] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_29_31 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 29) (hp4 : Nat.Prime 31) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 29) (h34 : 29 < 31) (h45 : 31 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 29 ∣ b) (h4d : 31 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 29, 31, p5, p6}) : False := by
  by_cases hcut : 73 ≤ p5
  · have u6 : 74 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 29 := by
    have hsq' : 841 ∣ b := hsq.2.2.2.1 h3d
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 31 := by
    have hsq' : 961 ∣ b := hsq.2.2.2.2.1 h4d
    rw [show (961 : ℕ) = 31 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_17_29_31 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 37 := by
      have hsq' : 1369 ∣ b := hsq.2.2.2.2.2.1 h5d
      rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he2) with hh | he2
    · have b2 := band_exact_two hp2 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        rcases eq_or_lt_of_le (show 2 ≤ _ from he4) with hh | he4
        · have b4 := band_exact_two hp4 hh.symm
          exact close_band 9969 9971 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
        · have b4 := band_three hp4 he4
          rcases eq_or_lt_of_le (show 2 ≤ _ from he5) with hh | he5
          · have b5 := band_exact_two hp5 hh.symm
            exact close_band 9972 9973 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (consecutive p6 9972) (by decide) (by decide)
          · have b5 := band_three hp5 he5
            exact close_band 9974 9975 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (consecutive p6 9974) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 9974 9980 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b2 := band_three hp2 he2
      exact close_band 10039 10050 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 41 := by
      have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h5d
      rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 356 357 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 356) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 252 253 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 252) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 167 168 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 167) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 118 119 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 118) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 96 97 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 96) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 91 92 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 91) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 80 81 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 80) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 75 76 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 75) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_29_37 {x : ℕ} (l : 37 < x) (u : x < 61)
    (hp : x.Prime) : x ∈ ([41, 43, 47, 53, 59] : List ℕ) := by
  exact screened_mem (a := 38) (size := 23) [41, 43, 47, 53, 59] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_29_37 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 29) (hp4 : Nat.Prime 37) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 29) (h34 : 29 < 37) (h45 : 37 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 29 ∣ b) (h4d : 37 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 29, 37, p5, p6}) : False := by
  by_cases hcut : 61 ≤ p5
  · have u6 : 62 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 29 := by
    have hsq' : 841 ∣ b := hsq.2.2.2.1 h3d
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 37 := by
    have hsq' : 1369 ∣ b := hsq.2.2.2.2.2.1 h4d
    rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_17_29_37 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 41 := by
      have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h5d
      rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 122 123 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 122) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 107 108 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 107) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 88 89 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 88) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 72 73 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 72) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 63 64 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 63) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_29_41 {x : ℕ} (l : 41 < x) (u : x < 59)
    (hp : x.Prime) : x ∈ ([43, 47, 53] : List ℕ) := by
  exact screened_mem (a := 42) (size := 17) [43, 47, 53] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_29_41 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 29) (hp4 : Nat.Prime 41) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 29) (h34 : 29 < 41) (h45 : 41 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 29 ∣ b) (h4d : 41 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 29, 41, p5, p6}) : False := by
  by_cases hcut : 59 ≤ p5
  · have u6 : 60 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 29 := by
    have hsq' : 841 ∣ b := hsq.2.2.2.1 h3d
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 41 := by
    have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h4d
    rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_17_29_41 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 83 84 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 83) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 71 72 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 71) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 60 61 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 60) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_29_43 {x : ℕ} (l : 43 < x) (u : x < 59)
    (hp : x.Prime) : x ∈ ([47, 53] : List ℕ) := by
  exact screened_mem (a := 44) (size := 15) [47, 53] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_29_43 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 29) (hp4 : Nat.Prime 43) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 29) (h34 : 29 < 43) (h45 : 43 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 29 ∣ b) (h4d : 43 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 29, 43, p5, p6}) : False := by
  by_cases hcut : 59 ≤ p5
  · have u6 : 60 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 29 := by
    have hsq' : 841 ∣ b := hsq.2.2.2.1 h3d
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 43 := by
    have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h4d
    rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_17_29_43 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 66 67 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 66) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 56 57 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 56) (by decide) (by decide)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_29_47 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 29) (hp4 : Nat.Prime 47) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 29) (h34 : 29 < 47) (h45 : 47 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 29 ∣ b) (h4d : 47 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 29, 47, p5, p6}) : False := by
  by_cases hcut : 53 ≤ p5
  · have u6 : 54 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 29 := by
    have hsq' : 841 ∣ b := hsq.2.2.2.1 h3d
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  have hh : p5 < 53 := Nat.lt_of_not_ge hcut
  have ll : 47 < p5 := h45
  interval_cases p5 <;> exact absurd hp5 (by norm_num)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_29 {x : ℕ} (l : 29 < x) (u : x < 53)
    (hp : x.Prime) : x ∈ ([31, 37, 41, 43, 47] : List ℕ) := by
  exact screened_mem (a := 30) (size := 23) [31, 37, 41, 43, 47] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_29 {b p4 p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 29) (hp4 : Nat.Prime p4) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 29) (h34 : 29 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 29 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 29, p4, p5, p6}) : False := by
  by_cases hcut : 53 ≤ p4
  · have u5 : 54 ≤ p5 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h45)
    have u6 : 55 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt u5 h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt (by decide) (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl hcut u5 u6 (by decide)
  have li := cases_eliminate_17_29 h34 (Nat.lt_of_not_ge hcut) hp4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl
  · exact eliminate_17_29_31 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_29_37 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_29_41 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_29_43 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_29_47 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_31_37 {x : ℕ} (l : 37 < x) (u : x < 59)
    (hp : x.Prime) : x ∈ ([41, 43, 47, 53] : List ℕ) := by
  exact screened_mem (a := 38) (size := 21) [41, 43, 47, 53] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_31_37 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 31) (hp4 : Nat.Prime 37) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 31) (h34 : 31 < 37) (h45 : 37 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 31 ∣ b) (h4d : 37 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 31, 37, p5, p6}) : False := by
  by_cases hcut : 59 ≤ p5
  · have u6 : 60 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 31 := by
    have hsq' : 961 ∣ b := hsq.2.2.2.2.1 h3d
    rw [show (961 : ℕ) = 31 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 37 := by
    have hsq' : 1369 ∣ b := hsq.2.2.2.2.2.1 h4d
    rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_17_31_37 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 41 := by
      have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h5d
      rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 95 96 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 95) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 86 87 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 86) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 73 74 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 73) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 62 63 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 62) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_31_41 {x : ℕ} (l : 41 < x) (u : x < 53)
    (hp : x.Prime) : x ∈ ([43, 47] : List ℕ) := by
  exact screened_mem (a := 42) (size := 11) [43, 47] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_31_41 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 31) (hp4 : Nat.Prime 41) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 31) (h34 : 31 < 41) (h45 : 41 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 31 ∣ b) (h4d : 41 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 31, 41, p5, p6}) : False := by
  by_cases hcut : 53 ≤ p5
  · have u6 : 54 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 31 := by
    have hsq' : 961 ∣ b := hsq.2.2.2.2.1 h3d
    rw [show (961 : ℕ) = 31 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 41 := by
    have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h4d
    rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_17_31_41 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 70 71 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 70) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 61 62 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 61) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_31_43 {x : ℕ} (l : 43 < x) (u : x < 53)
    (hp : x.Prime) : x ∈ ([47] : List ℕ) := by
  exact screened_mem (a := 44) (size := 9) [47] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_31_43 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 31) (hp4 : Nat.Prime 43) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 31) (h34 : 31 < 43) (h45 : 43 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 31 ∣ b) (h4d : 43 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 31, 43, p5, p6}) : False := by
  by_cases hcut : 53 ≤ p5
  · have u6 : 54 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 31 := by
    have hsq' : 961 ∣ b := hsq.2.2.2.2.1 h3d
    rw [show (961 : ℕ) = 31 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 43 := by
    have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h4d
    rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_17_31_43 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 57 58 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 57) (by decide) (by decide)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_31_47 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 31) (hp4 : Nat.Prime 47) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 31) (h34 : 31 < 47) (h45 : 47 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 31 ∣ b) (h4d : 47 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 31, 47, p5, p6}) : False := by
  by_cases hcut : 53 ≤ p5
  · have u6 : 54 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 31 := by
    have hsq' : 961 ∣ b := hsq.2.2.2.2.1 h3d
    rw [show (961 : ℕ) = 31 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  have hh : p5 < 53 := Nat.lt_of_not_ge hcut
  have ll : 47 < p5 := h45
  interval_cases p5 <;> exact absurd hp5 (by norm_num)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_31 {x : ℕ} (l : 31 < x) (u : x < 53)
    (hp : x.Prime) : x ∈ ([37, 41, 43, 47] : List ℕ) := by
  exact screened_mem (a := 32) (size := 21) [37, 41, 43, 47] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_31 {b p4 p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 31) (hp4 : Nat.Prime p4) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 31) (h34 : 31 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 31 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 31, p4, p5, p6}) : False := by
  by_cases hcut : 53 ≤ p4
  · have u5 : 54 ≤ p5 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h45)
    have u6 : 55 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt u5 h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt (by decide) (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl hcut u5 u6 (by decide)
  have li := cases_eliminate_17_31 h34 (Nat.lt_of_not_ge hcut) hp4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl
  · exact eliminate_17_31_37 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_31_41 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_31_43 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_31_47 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_37_41 {x : ℕ} (l : 41 < x) (u : x < 47)
    (hp : x.Prime) : x ∈ ([43] : List ℕ) := by
  exact screened_mem (a := 42) (size := 5) [43] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_37_41 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 37) (hp4 : Nat.Prime 41) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 37) (h34 : 37 < 41) (h45 : 41 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 37 ∣ b) (h4d : 41 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 37, 41, p5, p6}) : False := by
  by_cases hcut : 47 ≤ p5
  · have u6 : 48 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 37 := by
    have hsq' : 1369 ∣ b := hsq.2.2.2.2.2.1 h3d
    rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 41 := by
    have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h4d
    rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_17_37_41 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 51 52 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 51) (by decide) (by decide)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_37_43 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 37) (hp4 : Nat.Prime 43) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 37) (h34 : 37 < 43) (h45 : 43 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 37 ∣ b) (h4d : 43 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 37, 43, p5, p6}) : False := by
  by_cases hcut : 47 ≤ p5
  · have u6 : 48 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have he2 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h2d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp2.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b2 := band_two hp2 he2
  have he3 : 2 ≤ b.factorization 37 := by
    have hsq' : 1369 ∣ b := hsq.2.2.2.2.2.1 h3d
    rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 43 := by
    have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h4d
    rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have hh : p5 < 47 := Nat.lt_of_not_ge hcut
  have ll : 43 < p5 := h45
  interval_cases p5 <;> exact absurd hp5 (by norm_num)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17_37 {x : ℕ} (l : 37 < x) (u : x < 47)
    (hp : x.Prime) : x ∈ ([41, 43] : List ℕ) := by
  exact screened_mem (a := 38) (size := 9) [41, 43] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17_37 {b p4 p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime 37) (hp4 : Nat.Prime p4) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < 37) (h34 : 37 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : 37 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, 37, p4, p5, p6}) : False := by
  by_cases hcut : 47 ≤ p4
  · have u5 : 48 ≤ p5 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h45)
    have u6 : 49 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt u5 h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt (by decide) (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl hcut u5 u6 (by decide)
  have li := cases_eliminate_17_37 h34 (Nat.lt_of_not_ge hcut) hp4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl
  · exact eliminate_17_37_41 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_37_43 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_17 {x : ℕ} (l : 17 < x) (u : x < 41)
    (hp : x.Prime) : x ∈ ([19, 23, 29, 31, 37] : List ℕ) := by
  exact screened_mem (a := 18) (size := 23) [19, 23, 29, 31, 37] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_17 {b p3 p4 p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 17) (hp3 : Nat.Prime p3) (hp4 : Nat.Prime p4) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 17) (h23 : 17 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h2d : 17 ∣ b) (h3d : p3 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 17, p3, p4, p5, p6}) : False := by
  by_cases hcut : 41 ≤ p3
  · have u4 : 42 ≤ p4 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h34)
    have u5 : 43 ≤ p5 := Nat.succ_le_of_lt (lt_of_le_of_lt u4 h45)
    have u6 : 44 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt u5 h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt (by decide) (by decide) (by decide) (by decide)
      le_rfl le_rfl le_rfl hcut u4 u5 u6 (by decide)
  have li := cases_eliminate_17 h23 (Nat.lt_of_not_ge hcut) hp3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl
  · exact eliminate_17_19 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_23 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_29 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_31 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_17_37 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_23_29 {x : ℕ} (l : 43 < x) (u : x < 97)
    (hp : x.Prime) : x ∈ ([47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ) := by
  exact screened_mem (a := 44) (size := 53) [47, 53, 59, 61, 67, 71, 73, 79, 83, 89] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_23_29 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime 29) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 23) (h34 : 23 < 29) (h45 : 29 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 29 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 23, 29, p5, p6}) : False := by
  by_cases hcut : 97 ≤ p5
  · have u6 : 98 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band19 hb0 h2d hsq heq hs_e hbads
  have he3 : 2 ≤ b.factorization 23 := by
    have hsq' : 529 ∣ b := hsq.2.2.1 h3d
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 29 := by
    have hsq' : 841 ∣ b := hsq.2.2.2.1 h4d
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  by_cases hsmall : p5 ≤ 43
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_19_23_29 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he5 with hh | he5
    · have b5 := band_exact hp5 hh.symm
      exact close_band 1114 1115 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 1114) (by decide) (by decide)
    · have b5 := band_two hp5 he5
      exact close_band 1126 1127 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 1126) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 299 300 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 299) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 189 190 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 189) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 170 172 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 136 137 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 136) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 122 123 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 122) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 116 117 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 116) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 104 105 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 104) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 97 98 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 97) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 90 91 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 90) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_23_31 {x : ℕ} (l : 37 < x) (u : x < 83)
    (hp : x.Prime) : x ∈ ([41, 43, 47, 53, 59, 61, 67, 71, 73, 79] : List ℕ) := by
  exact screened_mem (a := 38) (size := 45) [41, 43, 47, 53, 59, 61, 67, 71, 73, 79] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_23_31 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime 31) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 23) (h34 : 23 < 31) (h45 : 31 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 31 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 23, 31, p5, p6}) : False := by
  by_cases hcut : 83 ≤ p5
  · have u6 : 84 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band19 hb0 h2d hsq heq hs_e hbads
  have he3 : 2 ≤ b.factorization 23 := by
    have hsq' : 529 ∣ b := hsq.2.2.1 h3d
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 31 := by
    have hsq' : 961 ∣ b := hsq.2.2.2.2.1 h4d
    rw [show (961 : ℕ) = 31 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  by_cases hsmall : p5 ≤ 37
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_19_23_31 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 41 := by
      have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h5d
      rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
    · have b3 := band_exact_two hp3 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he4) with hh | he4
      · have b4 := band_exact_two hp4 hh.symm
        rcases eq_or_lt_of_le (show 2 ≤ _ from he5) with hh | he5
        · have b5 := band_exact_two hp5 hh.symm
          exact close_band 330233 330236 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
        · have b5 := band_three hp5 he5
          exact close_band 331177 331180 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b4 := band_three hp4 he4
        rcases eq_or_lt_of_le (show 2 ≤ _ from he5) with hh | he5
        · have b5 := band_exact_two hp5 hh.symm
          exact close_band 334083 334089 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
        · have b5 := band_three hp5 he5
          rcases eq_or_lt_of_le (show 3 ≤ _ from he4) with hh | he4
          · have b4 := band_exact_three hp4 hh.symm
            exact close_band 335049 335051 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
          · have b4 := band_four hp4 he4
            exact close_band 335053 335055 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b3 := band_three hp3 he3
      rcases eq_or_lt_of_le (show 2 ≤ _ from he4) with hh | he4
      · have b4 := band_exact_two hp4 hh.symm
        rcases eq_or_lt_of_le (show 2 ≤ _ from he5) with hh | he5
        · have b5 := band_exact_two hp5 hh.symm
          rcases eq_or_lt_of_le (show 3 ≤ _ from he3) with hh | he3
          · have b3 := band_exact_three hp3 hh.symm
            exact close_band 348058 348060 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
          · have b3 := band_four hp3 he3
            exact close_band 348093 348096 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
        · have b5 := band_three hp5 he5
          rcases eq_or_lt_of_le (show 3 ≤ _ from he3) with hh | he3
          · have b3 := band_exact_three hp3 hh.symm
            exact close_band 349106 349109 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
          · have b3 := band_four hp3 he3
            exact close_band 349142 349145 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b4 := band_three hp4 he4
        rcases eq_or_lt_of_le (show 2 ≤ _ from he5) with hh | he5
        · have b5 := band_exact_two hp5 hh.symm
          rcases eq_or_lt_of_le (show 3 ≤ _ from he3) with hh | he3
          · have b3 := band_exact_three hp3 hh.symm
            exact close_band 352337 352344 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
          · have b3 := band_four hp3 he3
            exact close_band 352373 352380 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
        · have b5 := band_three hp5 he5
          rcases eq_or_lt_of_le (show 3 ≤ _ from he3) with hh | he3
          · have b3 := band_exact_three hp3 hh.symm
            exact close_band 353411 353418 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
          · have b3 := band_four hp3 he3
            rcases eq_or_lt_of_le (show 3 ≤ _ from he4) with hh | he4
            · have b4 := band_exact_three hp4 hh.symm
              exact close_band 353447 353451 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
                (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
                hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
            · have b4 := band_four hp4 he4
              have h' : 4 ≤ b.factorization 41 := by
                by_contra h
                have hh : b.factorization 41 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h)) he5
                have hv : 43 ∣ sigma 1 (41 ^ (2 * 3)) := by
                  rw [sigma_one_apply_prime_pow hp5, Finset.sum_range_succ, Finset.sum_range_succ,
                    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
                    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
                  norm_num
                exact (hs_e 43 (by norm_num) (by decide) euler_bad_43) (dvd_sigma_of_factorization_eq hb0 hp5 hh hv)
              have b5 := band_four hp5 h'
              exact close_band 353453 353455 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
                (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
                hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 858 859 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 858) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 313 315 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 177 178 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 177) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 131 133 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 122 123 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 122) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 103 105 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 95 96 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 95) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 92 93 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 92) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 84 85 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 84) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_23_37 {x : ℕ} (l : 37 < x) (u : x < 67)
    (hp : x.Prime) : x ∈ ([41, 43, 47, 53, 59, 61] : List ℕ) := by
  exact screened_mem (a := 38) (size := 29) [41, 43, 47, 53, 59, 61] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_23_37 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime 37) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 23) (h34 : 23 < 37) (h45 : 37 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 37 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 23, 37, p5, p6}) : False := by
  by_cases hcut : 67 ≤ p5
  · have u6 : 68 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band19 hb0 h2d hsq heq hs_e hbads
  have he3 : 2 ≤ b.factorization 23 := by
    have hsq' : 529 ∣ b := hsq.2.2.1 h3d
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 37 := by
    have hsq' : 1369 ∣ b := hsq.2.2.2.2.2.1 h4d
    rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_19_23_37 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 41 := by
      have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h5d
      rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 185 186 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 185) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 153 154 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 153) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 116 118 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 91 92 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 91) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 77 78 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 77) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 74 75 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 74) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_23_41 {x : ℕ} (l : 41 < x) (u : x < 61)
    (hp : x.Prime) : x ∈ ([43, 47, 53, 59] : List ℕ) := by
  exact screened_mem (a := 42) (size := 19) [43, 47, 53, 59] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_23_41 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime 41) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 23) (h34 : 23 < 41) (h45 : 41 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 41 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 23, 41, p5, p6}) : False := by
  by_cases hcut : 61 ≤ p5
  · have u6 : 62 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band19 hb0 h2d hsq heq hs_e hbads
  have he3 : 2 ≤ b.factorization 23 := by
    have hsq' : 529 ∣ b := hsq.2.2.1 h3d
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 41 := by
    have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h4d
    rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_19_23_41 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 108 109 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 108) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 89 90 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 89) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 73 74 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 73) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 64 65 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 64) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_23_43 {x : ℕ} (l : 43 < x) (u : x < 59)
    (hp : x.Prime) : x ∈ ([47, 53] : List ℕ) := by
  exact screened_mem (a := 44) (size := 15) [47, 53] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_23_43 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime 43) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 23) (h34 : 23 < 43) (h45 : 43 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 43 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 23, 43, p5, p6}) : False := by
  by_cases hcut : 59 ≤ p5
  · have u6 : 60 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band19 hb0 h2d hsq heq hs_e hbads
  have he3 : 2 ≤ b.factorization 23 := by
    have hsq' : 529 ∣ b := hsq.2.2.1 h3d
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 43 := by
    have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h4d
    rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_19_23_43 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 80 81 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 80) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 67 68 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 67) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_23_47 {x : ℕ} (l : 47 < x) (u : x < 59)
    (hp : x.Prime) : x ∈ ([53] : List ℕ) := by
  exact screened_mem (a := 48) (size := 11) [53] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_23_47 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime 47) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 23) (h34 : 23 < 47) (h45 : 47 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : 47 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 23, 47, p5, p6}) : False := by
  by_cases hcut : 59 ≤ p5
  · have u6 : 60 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band19 hb0 h2d hsq heq hs_e hbads
  have he3 : 2 ≤ b.factorization 23 := by
    have hsq' : 529 ∣ b := hsq.2.2.1 h3d
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  have li := cases_eliminate_19_23_47 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 59 60 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 59) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_23 {x : ℕ} (l : 23 < x) (u : x < 53)
    (hp : x.Prime) : x ∈ ([29, 31, 37, 41, 43, 47] : List ℕ) := by
  exact screened_mem (a := 24) (size := 29) [29, 31, 37, 41, 43, 47] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_23 {b p4 p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 23) (hp4 : Nat.Prime p4) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 23) (h34 : 23 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 23 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 23, p4, p5, p6}) : False := by
  by_cases hcut : 53 ≤ p4
  · have u5 : 54 ≤ p5 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h45)
    have u6 : 55 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt u5 h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt (by decide) (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl hcut u5 u6 (by decide)
  have li := cases_eliminate_19_23 h34 (Nat.lt_of_not_ge hcut) hp4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl
  · exact eliminate_19_23_29 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_19_23_31 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_19_23_37 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_19_23_41 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_19_23_43 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_19_23_47 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_29_31 {x : ℕ} (l : 31 < x) (u : x < 59)
    (hp : x.Prime) : x ∈ ([37, 41, 43, 47, 53] : List ℕ) := by
  exact screened_mem (a := 32) (size := 27) [37, 41, 43, 47, 53] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_29_31 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 29) (hp4 : Nat.Prime 31) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 29) (h34 : 29 < 31) (h45 : 31 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 29 ∣ b) (h4d : 31 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 29, 31, p5, p6}) : False := by
  by_cases hcut : 59 ≤ p5
  · have u6 : 60 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band19 hb0 h2d hsq heq hs_e hbads
  have he3 : 2 ≤ b.factorization 29 := by
    have hsq' : 841 ∣ b := hsq.2.2.2.1 h3d
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 31 := by
    have hsq' : 961 ∣ b := hsq.2.2.2.2.1 h4d
    rw [show (961 : ℕ) = 31 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_19_29_31 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 37 := by
      have hsq' : 1369 ∣ b := hsq.2.2.2.2.2.1 h5d
      rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 150 151 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 150) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 41 := by
      have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h5d
      rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 107 108 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 107) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 95 96 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 95) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 80 81 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 80) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 53 := by
      have hsq' : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 h5d
      rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 67 68 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 67) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_29_37 {x : ℕ} (l : 37 < x) (u : x < 53)
    (hp : x.Prime) : x ∈ ([41, 43, 47] : List ℕ) := by
  exact screened_mem (a := 38) (size := 15) [41, 43, 47] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_29_37 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 29) (hp4 : Nat.Prime 37) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 29) (h34 : 29 < 37) (h45 : 37 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 29 ∣ b) (h4d : 37 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 29, 37, p5, p6}) : False := by
  by_cases hcut : 53 ≤ p5
  · have u6 : 54 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band19 hb0 h2d hsq heq hs_e hbads
  have he3 : 2 ≤ b.factorization 29 := by
    have hsq' : 841 ∣ b := hsq.2.2.2.1 h3d
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 37 := by
    have hsq' : 1369 ∣ b := hsq.2.2.2.2.2.1 h4d
    rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_19_29_37 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 41 := by
      have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h5d
      rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 68 69 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 68) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 63 64 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 63) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 56 57 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 56) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_29_41 {x : ℕ} (l : 41 < x) (u : x < 53)
    (hp : x.Prime) : x ∈ ([43, 47] : List ℕ) := by
  exact screened_mem (a := 42) (size := 11) [43, 47] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_29_41 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 29) (hp4 : Nat.Prime 41) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 29) (h34 : 29 < 41) (h45 : 41 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 29 ∣ b) (h4d : 41 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 29, 41, p5, p6}) : False := by
  by_cases hcut : 53 ≤ p5
  · have u6 : 54 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band19 hb0 h2d hsq heq hs_e hbads
  have he3 : 2 ≤ b.factorization 29 := by
    have hsq' : 841 ∣ b := hsq.2.2.2.1 h3d
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 41 := by
    have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h4d
    rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_19_29_41 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 54 55 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 54) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 48 49 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 48) (by decide) (by decide)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_29_43 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 29) (hp4 : Nat.Prime 43) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 29) (h34 : 29 < 43) (h45 : 43 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 29 ∣ b) (h4d : 43 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 29, 43, p5, p6}) : False := by
  by_cases hcut : 47 ≤ p5
  · have u6 : 48 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band19 hb0 h2d hsq heq hs_e hbads
  have he3 : 2 ≤ b.factorization 29 := by
    have hsq' : 841 ∣ b := hsq.2.2.2.1 h3d
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 43 := by
    have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h4d
    rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have hh : p5 < 47 := Nat.lt_of_not_ge hcut
  have ll : 43 < p5 := h45
  interval_cases p5 <;> exact absurd hp5 (by norm_num)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_29 {x : ℕ} (l : 29 < x) (u : x < 47)
    (hp : x.Prime) : x ∈ ([31, 37, 41, 43] : List ℕ) := by
  exact screened_mem (a := 30) (size := 17) [31, 37, 41, 43] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_29 {b p4 p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 29) (hp4 : Nat.Prime p4) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 29) (h34 : 29 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 29 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 29, p4, p5, p6}) : False := by
  by_cases hcut : 47 ≤ p4
  · have u5 : 48 ≤ p5 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h45)
    have u6 : 49 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt u5 h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt (by decide) (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl hcut u5 u6 (by decide)
  have li := cases_eliminate_19_29 h34 (Nat.lt_of_not_ge hcut) hp4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl
  · exact eliminate_19_29_31 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_19_29_37 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_19_29_41 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_19_29_43 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_31_37 {x : ℕ} (l : 37 < x) (u : x < 53)
    (hp : x.Prime) : x ∈ ([41, 43, 47] : List ℕ) := by
  exact screened_mem (a := 38) (size := 15) [41, 43, 47] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_31_37 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 31) (hp4 : Nat.Prime 37) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 31) (h34 : 31 < 37) (h45 : 37 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 31 ∣ b) (h4d : 37 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 31, 37, p5, p6}) : False := by
  by_cases hcut : 53 ≤ p5
  · have u6 : 54 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band19 hb0 h2d hsq heq hs_e hbads
  have he3 : 2 ≤ b.factorization 31 := by
    have hsq' : 961 ∣ b := hsq.2.2.2.2.1 h3d
    rw [show (961 : ℕ) = 31 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 37 := by
    have hsq' : 1369 ∣ b := hsq.2.2.2.2.2.1 h4d
    rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_19_31_37 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl
  · have he5 : 2 ≤ b.factorization 41 := by
      have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h5d
      rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 59 60 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 59) (by decide) (by decide)
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 55 56 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 55) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 49 50 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 49) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_31_41 {x : ℕ} (l : 41 < x) (u : x < 47)
    (hp : x.Prime) : x ∈ ([43] : List ℕ) := by
  exact screened_mem (a := 42) (size := 5) [43] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_31_41 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 31) (hp4 : Nat.Prime 41) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 31) (h34 : 31 < 41) (h45 : 41 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 31 ∣ b) (h4d : 41 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 31, 41, p5, p6}) : False := by
  by_cases hcut : 47 ≤ p5
  · have u6 : 48 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band19 hb0 h2d hsq heq hs_e hbads
  have he3 : 2 ≤ b.factorization 31 := by
    have hsq' : 961 ∣ b := hsq.2.2.2.2.1 h3d
    rw [show (961 : ℕ) = 31 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 : 2 ≤ b.factorization 41 := by
    have hsq' : 1681 ∣ b := hsq.2.2.2.2.2.2.1 h4d
    rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsq'
    exact (hp4.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b4 := band_two hp4 he4
  have li := cases_eliminate_19_31_41 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl
  · have he5 : 2 ≤ b.factorization 43 := by
      have hsq' : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 h5d
      rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsq'
      exact (hp5.pow_dvd_iff_le_factorization hb0).mp hsq'
    have b5 := band_two hp5 he5
    exact close_band 48 49 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 48) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19_31 {x : ℕ} (l : 31 < x) (u : x < 43)
    (hp : x.Prime) : x ∈ ([37, 41] : List ℕ) := by
  exact screened_mem (a := 32) (size := 11) [37, 41] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_31 {b p4 p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 31) (hp4 : Nat.Prime p4) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 31) (h34 : 31 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 31 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 31, p4, p5, p6}) : False := by
  by_cases hcut : 43 ≤ p4
  · have u5 : 44 ≤ p5 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h45)
    have u6 : 45 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt u5 h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt (by decide) (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl hcut u5 u6 (by decide)
  have li := cases_eliminate_19_31 h34 (Nat.lt_of_not_ge hcut) hp4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl
  · exact eliminate_19_31_37 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_19_31_41 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf

set_option maxHeartbeats 5000000 in
private lemma eliminate_19_37 {b p4 p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime 37) (hp4 : Nat.Prime p4) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < 37) (h34 : 37 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : 37 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, 37, p4, p5, p6}) : False := by
  by_cases hcut : 41 ≤ p4
  · have u5 : 42 ≤ p5 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h45)
    have u6 : 43 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt u5 h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt (by decide) (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl hcut u5 u6 (by decide)
  have hh : p4 < 41 := Nat.lt_of_not_ge hcut
  have ll : 37 < p4 := h34
  interval_cases p4 <;> exact absurd hp4 (by norm_num)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_19 {x : ℕ} (l : 19 < x) (u : x < 41)
    (hp : x.Prime) : x ∈ ([23, 29, 31, 37] : List ℕ) := by
  exact screened_mem (a := 20) (size := 21) [23, 29, 31, 37] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_19 {b p3 p4 p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 19) (hp3 : Nat.Prime p3) (hp4 : Nat.Prime p4) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 19) (h23 : 19 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h2d : 19 ∣ b) (h3d : p3 ∣ b) (h4d : p4 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 19, p3, p4, p5, p6}) : False := by
  by_cases hcut : 41 ≤ p3
  · have u4 : 42 ≤ p4 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h34)
    have u5 : 43 ≤ p5 := Nat.succ_le_of_lt (lt_of_le_of_lt u4 h45)
    have u6 : 44 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt u5 h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt (by decide) (by decide) (by decide) (by decide)
      le_rfl le_rfl le_rfl hcut u4 u5 u6 (by decide)
  have li := cases_eliminate_19 h23 (Nat.lt_of_not_ge hcut) hp3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl
  · exact eliminate_19_23 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_19_29 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_19_31 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_19_37 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro b hodd h3b h5b hc7 h49 h11d h13n h121 hone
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
  have hp4_o := hodd_p hp4 h4d; have hp5_o := hodd_p hp5 h5d; have hp6_o := hodd_p hp6 h6d
  have h7d : 7 ∣ b := dvd_trans (by decide : 7 ∣ 49) h49
  have hge7 : ∀ p : ℕ, p.Prime → p ∣ b → 7 ≤ p := by
    intro p hp hd; by_contra hlt; push Not at hlt
    interval_cases p
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd (Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)) (by decide)
    · exact h3b hd
    · exact absurd hp (by norm_num)
    · exact h5b hd
    · exact absurd hp (by norm_num)
  have hp0_eq : p0 = 7 := by
    have hm : 7 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7d, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : p0 ≤ 7 := by rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h01, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge7 p0 hp0 h0d)
  subst hp0_eq
  have hp1_eq : p1 = 11 := by
    have hm : 11 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11d, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : p1 ≤ 11 := by rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    have hp1_o := hodd_p hp1 h1d
    have hge11 : 11 ≤ p1 := by
      by_contra hlt; push Not at hlt
      interval_cases p1 <;> first | exact absurd hp1_o (by decide) | exact absurd hp1 (by norm_num) | omega
    exact le_antisymm hle hge11
  subst hp1_eq

  have hl : 17 ≤ p2 := by
    by_contra ht
    push Not at ht
    interval_cases p2 <;> first | exact h13n h2d | exact absurd hp2 (by norm_num)
  have hh : p2 ≤ 19 := by
    rcases hone with x | x
    · have hm := Nat.mem_primeFactors.mpr ⟨by decide, x, hb0⟩
      rw [hpf] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h23, h34, h45, h56]
    · have hm := Nat.mem_primeFactors.mpr ⟨by decide, x, hb0⟩
      rw [hpf] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h23, h34, h45, h56]
  have hc : p2 = 17 ∨ p2 = 19 := by
    interval_cases p2 <;> first | decide | exact absurd hp2 (by norm_num)
  rcases hc with rfl | rfl
  · exact eliminate_17 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_19 hb0 h49 h121 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
