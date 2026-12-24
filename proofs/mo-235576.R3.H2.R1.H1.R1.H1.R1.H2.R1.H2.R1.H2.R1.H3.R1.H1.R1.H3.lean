import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

/-!
# Seven primes with 17 present and fifth prime in [97, 131]

The original Lean statement is by @mgv27. The factorization, divisor-sum
estimates, exponent exclusions at 7, 11 and 13, and decomposition are
adapted from @jacobtop-tcg's work in PRs #354669 and #354797. Here the four intermediate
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

private lemma euler_bad_30941 : (3 : ZMod 30941) ^ ((30941 - 1) / 2) ≠ 1 := by
  have : NeZero 30941 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 30941) ^ 2 = (9 : ZMod 30941) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 30941 = 9)
  have p_4 : (3 : ZMod 30941) ^ 4 = (81 : ZMod 30941) := by
    have hs : (3 : ZMod 30941) ^ 4 = (3 : ZMod 30941) ^ 2 * (3 : ZMod 30941) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 30941 = 81)
  have p_8 : (3 : ZMod 30941) ^ 8 = (6561 : ZMod 30941) := by
    have hs : (3 : ZMod 30941) ^ 8 = (3 : ZMod 30941) ^ 4 * (3 : ZMod 30941) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 30941 = 6561)
  have p_16 : (3 : ZMod 30941) ^ 16 = (7790 : ZMod 30941) := by
    have hs : (3 : ZMod 30941) ^ 16 = (3 : ZMod 30941) ^ 8 * (3 : ZMod 30941) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 30941 = 7790)
  have p_32 : (3 : ZMod 30941) ^ 32 = (8799 : ZMod 30941) := by
    have hs : (3 : ZMod 30941) ^ 32 = (3 : ZMod 30941) ^ 16 * (3 : ZMod 30941) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (7790 * 7790) % 30941 = 8799)
  have p_64 : (3 : ZMod 30941) ^ 64 = (8019 : ZMod 30941) := by
    have hs : (3 : ZMod 30941) ^ 64 = (3 : ZMod 30941) ^ 32 * (3 : ZMod 30941) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (8799 * 8799) % 30941 = 8019)
  have p_128 : (3 : ZMod 30941) ^ 128 = (8963 : ZMod 30941) := by
    have hs : (3 : ZMod 30941) ^ 128 = (3 : ZMod 30941) ^ 64 * (3 : ZMod 30941) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (8019 * 8019) % 30941 = 8963)
  have p_256 : (3 : ZMod 30941) ^ 256 = (12533 : ZMod 30941) := by
    have hs : (3 : ZMod 30941) ^ 256 = (3 : ZMod 30941) ^ 128 * (3 : ZMod 30941) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (8963 * 8963) % 30941 = 12533)
  have p_512 : (3 : ZMod 30941) ^ 512 = (19573 : ZMod 30941) := by
    have hs : (3 : ZMod 30941) ^ 512 = (3 : ZMod 30941) ^ 256 * (3 : ZMod 30941) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (12533 * 12533) % 30941 = 19573)
  have p_1024 : (3 : ZMod 30941) ^ 1024 = (21808 : ZMod 30941) := by
    have hs : (3 : ZMod 30941) ^ 1024 = (3 : ZMod 30941) ^ 512 * (3 : ZMod 30941) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (19573 * 19573) % 30941 = 21808)
  have p_2048 : (3 : ZMod 30941) ^ 2048 = (25694 : ZMod 30941) := by
    have hs : (3 : ZMod 30941) ^ 2048 = (3 : ZMod 30941) ^ 1024 * (3 : ZMod 30941) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (21808 * 21808) % 30941 = 25694)
  have p_4096 : (3 : ZMod 30941) ^ 4096 = (24460 : ZMod 30941) := by
    have hs : (3 : ZMod 30941) ^ 4096 = (3 : ZMod 30941) ^ 2048 * (3 : ZMod 30941) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (25694 * 25694) % 30941 = 24460)
  have p_8192 : (3 : ZMod 30941) ^ 8192 = (16424 : ZMod 30941) := by
    have hs : (3 : ZMod 30941) ^ 8192 = (3 : ZMod 30941) ^ 4096 * (3 : ZMod 30941) ^ 4096 := by rw [← pow_add]
    rw [hs, p_4096]
    exact zmul_step (by decide : (24460 * 24460) % 30941 = 16424)
  have hval : (3 : ZMod 30941) ^ ((30941 - 1) / 2) = (30940 : ZMod 30941) := by
    have hexp : (30941 - 1) / 2 = 2 + 4 + 8 + 32 + 64 + 1024 + 2048 + 4096 + 8192 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 30941) ^ k) hexp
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
    exact zmul_step (by norm_num : (9881 * 16424) % 30941 = 30940)
  intro h; rw [hval] at h
  change ((30940 : ℕ) : ZMod 30941) = ((1 : ℕ) : ZMod 30941) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_5229043 : (3 : ZMod 5229043) ^ ((5229043 - 1) / 2) ≠ 1 := by
  have : NeZero 5229043 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 5229043) ^ 2 = (9 : ZMod 5229043) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 5229043 = 9)
  have p_4 : (3 : ZMod 5229043) ^ 4 = (81 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 4 = (3 : ZMod 5229043) ^ 2 * (3 : ZMod 5229043) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 5229043 = 81)
  have p_8 : (3 : ZMod 5229043) ^ 8 = (6561 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 8 = (3 : ZMod 5229043) ^ 4 * (3 : ZMod 5229043) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 5229043 = 6561)
  have p_16 : (3 : ZMod 5229043) ^ 16 = (1214377 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 16 = (3 : ZMod 5229043) ^ 8 * (3 : ZMod 5229043) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 5229043 = 1214377)
  have p_32 : (3 : ZMod 5229043) ^ 32 = (1104140 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 32 = (3 : ZMod 5229043) ^ 16 * (3 : ZMod 5229043) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (1214377 * 1214377) % 5229043 = 1104140)
  have p_64 : (3 : ZMod 5229043) ^ 64 = (5138408 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 64 = (3 : ZMod 5229043) ^ 32 * (3 : ZMod 5229043) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (1104140 * 1104140) % 5229043 = 5138408)
  have p_128 : (3 : ZMod 5229043) ^ 128 = (5105715 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 128 = (3 : ZMod 5229043) ^ 64 * (3 : ZMod 5229043) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (5138408 * 5138408) % 5229043 = 5105715)
  have p_256 : (3 : ZMod 5229043) ^ 256 = (3738540 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 256 = (3 : ZMod 5229043) ^ 128 * (3 : ZMod 5229043) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (5105715 * 5105715) % 5229043 = 3738540)
  have p_512 : (3 : ZMod 5229043) ^ 512 = (3671158 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 512 = (3 : ZMod 5229043) ^ 256 * (3 : ZMod 5229043) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (3738540 * 3738540) % 5229043 = 3671158)
  have p_1024 : (3 : ZMod 5229043) ^ 1024 = (2884248 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 1024 = (3 : ZMod 5229043) ^ 512 * (3 : ZMod 5229043) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (3671158 * 3671158) % 5229043 = 2884248)
  have p_2048 : (3 : ZMod 5229043) ^ 2048 = (2016804 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 2048 = (3 : ZMod 5229043) ^ 1024 * (3 : ZMod 5229043) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (2884248 * 2884248) % 5229043 = 2016804)
  have p_4096 : (3 : ZMod 5229043) ^ 4096 = (3612178 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 4096 = (3 : ZMod 5229043) ^ 2048 * (3 : ZMod 5229043) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (2016804 * 2016804) % 5229043 = 3612178)
  have p_8192 : (3 : ZMod 5229043) ^ 8192 = (2838461 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 8192 = (3 : ZMod 5229043) ^ 4096 * (3 : ZMod 5229043) ^ 4096 := by rw [← pow_add]
    rw [hs, p_4096]
    exact zmul_step (by decide : (3612178 * 3612178) % 5229043 = 2838461)
  have p_16384 : (3 : ZMod 5229043) ^ 16384 = (3684551 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 16384 = (3 : ZMod 5229043) ^ 8192 * (3 : ZMod 5229043) ^ 8192 := by rw [← pow_add]
    rw [hs, p_8192]
    exact zmul_step (by decide : (2838461 * 2838461) % 5229043 = 3684551)
  have p_32768 : (3 : ZMod 5229043) ^ 32768 = (2724765 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 32768 = (3 : ZMod 5229043) ^ 16384 * (3 : ZMod 5229043) ^ 16384 := by rw [← pow_add]
    rw [hs, p_16384]
    exact zmul_step (by decide : (3684551 * 3684551) % 5229043 = 2724765)
  have p_65536 : (3 : ZMod 5229043) ^ 65536 = (2640621 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 65536 = (3 : ZMod 5229043) ^ 32768 * (3 : ZMod 5229043) ^ 32768 := by rw [← pow_add]
    rw [hs, p_32768]
    exact zmul_step (by decide : (2724765 * 2724765) % 5229043 = 2640621)
  have p_131072 : (3 : ZMod 5229043) ^ 131072 = (2715571 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 131072 = (3 : ZMod 5229043) ^ 65536 * (3 : ZMod 5229043) ^ 65536 := by rw [← pow_add]
    rw [hs, p_65536]
    exact zmul_step (by decide : (2640621 * 2640621) % 5229043 = 2715571)
  have p_262144 : (3 : ZMod 5229043) ^ 262144 = (5216775 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 262144 = (3 : ZMod 5229043) ^ 131072 * (3 : ZMod 5229043) ^ 131072 := by rw [← pow_add]
    rw [hs, p_131072]
    exact zmul_step (by decide : (2715571 * 2715571) % 5229043 = 5216775)
  have p_524288 : (3 : ZMod 5229043) ^ 524288 = (4090620 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 524288 = (3 : ZMod 5229043) ^ 262144 * (3 : ZMod 5229043) ^ 262144 := by rw [← pow_add]
    rw [hs, p_262144]
    exact zmul_step (by decide : (5216775 * 5216775) % 5229043 = 4090620)
  have p_1048576 : (3 : ZMod 5229043) ^ 1048576 = (4306508 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 1048576 = (3 : ZMod 5229043) ^ 524288 * (3 : ZMod 5229043) ^ 524288 := by rw [← pow_add]
    rw [hs, p_524288]
    exact zmul_step (by decide : (4090620 * 4090620) % 5229043 = 4306508)
  have p_2097152 : (3 : ZMod 5229043) ^ 2097152 = (2245631 : ZMod 5229043) := by
    have hs : (3 : ZMod 5229043) ^ 2097152 = (3 : ZMod 5229043) ^ 1048576 * (3 : ZMod 5229043) ^ 1048576 := by rw [← pow_add]
    rw [hs, p_1048576]
    exact zmul_step (by decide : (4306508 * 4306508) % 5229043 = 2245631)
  have hval : (3 : ZMod 5229043) ^ ((5229043 - 1) / 2) = (5229042 : ZMod 5229043) := by
    have hexp : (5229043 - 1) / 2 = 1 + 8 + 16 + 32 + 64 + 128 + 1024 + 8192 + 16384 + 32768 + 65536 + 131072 + 262144 + 2097152 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 5229043) ^ k) hexp
    rw [hp]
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
    exact zmul_step (by norm_num : (3922592 * 2245631) % 5229043 = 5229042)
  intro h; rw [hval] at h
  change ((5229042 : ℕ) : ZMod 5229043) = ((1 : ℕ) : ZMod 5229043) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_859 : (3 : ZMod 859) ^ ((859 - 1) / 2) ≠ 1 := by
  have : NeZero 859 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 859) ^ 2 = (9 : ZMod 859) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 859 = 9)
  have p_4 : (3 : ZMod 859) ^ 4 = (81 : ZMod 859) := by
    have hs : (3 : ZMod 859) ^ 4 = (3 : ZMod 859) ^ 2 * (3 : ZMod 859) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 859 = 81)
  have p_8 : (3 : ZMod 859) ^ 8 = (548 : ZMod 859) := by
    have hs : (3 : ZMod 859) ^ 8 = (3 : ZMod 859) ^ 4 * (3 : ZMod 859) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 859 = 548)
  have p_16 : (3 : ZMod 859) ^ 16 = (513 : ZMod 859) := by
    have hs : (3 : ZMod 859) ^ 16 = (3 : ZMod 859) ^ 8 * (3 : ZMod 859) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (548 * 548) % 859 = 513)
  have p_32 : (3 : ZMod 859) ^ 32 = (315 : ZMod 859) := by
    have hs : (3 : ZMod 859) ^ 32 = (3 : ZMod 859) ^ 16 * (3 : ZMod 859) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (513 * 513) % 859 = 315)
  have p_64 : (3 : ZMod 859) ^ 64 = (440 : ZMod 859) := by
    have hs : (3 : ZMod 859) ^ 64 = (3 : ZMod 859) ^ 32 * (3 : ZMod 859) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (315 * 315) % 859 = 440)
  have p_128 : (3 : ZMod 859) ^ 128 = (325 : ZMod 859) := by
    have hs : (3 : ZMod 859) ^ 128 = (3 : ZMod 859) ^ 64 * (3 : ZMod 859) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (440 * 440) % 859 = 325)
  have p_256 : (3 : ZMod 859) ^ 256 = (827 : ZMod 859) := by
    have hs : (3 : ZMod 859) ^ 256 = (3 : ZMod 859) ^ 128 * (3 : ZMod 859) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (325 * 325) % 859 = 827)
  have hval : (3 : ZMod 859) ^ ((859 - 1) / 2) = (858 : ZMod 859) := by
    have hexp : (859 - 1) / 2 = 1 + 4 + 8 + 32 + 128 + 256 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 859) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_4]
    rw [p_8]
    rw [p_32]
    rw [p_128]
    rw [p_256]
    rw [show (3 : ZMod 859) * (81 : ZMod 859) = (243 : ZMod 859) from zmul_step (by norm_num : (3 * 81) % 859 = 243)]
    rw [show (243 : ZMod 859) * (548 : ZMod 859) = (19 : ZMod 859) from zmul_step (by norm_num : (243 * 548) % 859 = 19)]
    rw [show (19 : ZMod 859) * (315 : ZMod 859) = (831 : ZMod 859) from zmul_step (by norm_num : (19 * 315) % 859 = 831)]
    rw [show (831 : ZMod 859) * (325 : ZMod 859) = (349 : ZMod 859) from zmul_step (by norm_num : (831 * 325) % 859 = 349)]
    exact zmul_step (by norm_num : (349 * 827) % 859 = 858)
  intro h; rw [hval] at h
  change ((858 : ℕ) : ZMod 859) = ((1 : ℕ) : ZMod 859) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_53 : (3 : ZMod 53) ^ ((53 - 1) / 2) ≠ 1 := by
  have : NeZero 53 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 53) ^ 2 = (9 : ZMod 53) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 53 = 9)
  have p_4 : (3 : ZMod 53) ^ 4 = (28 : ZMod 53) := by
    have hs : (3 : ZMod 53) ^ 4 = (3 : ZMod 53) ^ 2 * (3 : ZMod 53) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 53 = 28)
  have p_8 : (3 : ZMod 53) ^ 8 = (42 : ZMod 53) := by
    have hs : (3 : ZMod 53) ^ 8 = (3 : ZMod 53) ^ 4 * (3 : ZMod 53) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (28 * 28) % 53 = 42)
  have p_16 : (3 : ZMod 53) ^ 16 = (15 : ZMod 53) := by
    have hs : (3 : ZMod 53) ^ 16 = (3 : ZMod 53) ^ 8 * (3 : ZMod 53) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (42 * 42) % 53 = 15)
  have hval : (3 : ZMod 53) ^ ((53 - 1) / 2) = (52 : ZMod 53) := by
    have hexp : (53 - 1) / 2 = 2 + 8 + 16 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 53) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_8]
    rw [p_16]
    rw [show (9 : ZMod 53) * (42 : ZMod 53) = (7 : ZMod 53) from zmul_step (by norm_num : (9 * 42) % 53 = 7)]
    exact zmul_step (by norm_num : (7 * 15) % 53 = 52)
  intro h; rw [hval] at h
  change ((52 : ℕ) : ZMod 53) = ((1 : ℕ) : ZMod 53) at h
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

private lemma lo_13_7 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 169 ∣ b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 4265491084507563 * 13 ^ (2 * b.factorization 13) ≤ 3937376385699289 * sigma 1 (13 ^ (2 * b.factorization 13)) := by
  have he2 : 2 ≤ b.factorization 13 := by rw [show (169 : ℕ) = 13 ^ 2 by norm_num] at hd2; exact ((by norm_num : Nat.Prime 13).pow_dvd_iff_le_factorization hb0).mp hd2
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
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 13 := by
    by_contra hlt
    have heqk : b.factorization 13 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 859 ∣ sigma 1 (13 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 859 (by norm_num) (by norm_num) euler_bad_859 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ b.factorization 13 := by
    by_contra hlt
    have heqk : b.factorization 13 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 53 ∣ sigma 1 (13 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 53 (by norm_num) (by norm_num) euler_bad_53 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 13) he7
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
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



private lemma band13 {b : ℕ} (hb0 : b ≠ 0) (hd : 169 ∣ b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    Band 13 (b.factorization 13) 4265491084507563 3937376385699289 13 (13 - 1) := by
  have hp : Nat.Prime 13 := by decide
  have he := (hp.dvd_iff_one_le_factorization hb0).mp (dvd_trans (by decide : 13 ∣ 169) hd)
  exact ⟨by decide, lo_13_7 hb0 hd heq hs_e hbads, up_mono hp hp.one_lt le_rfl,
    le_trans (Nat.sub_le _ _) (Nat.le_self_pow (by omega) 13)⟩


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
private lemma cases_eliminate_13_17_97 {x : ℕ} (l : 199 < x) (u : x < 409)
    (hp : x.Prime) : x ∈ ([211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] : List ℕ) := by
  exact screened_mem (a := 200) (size := 209) [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_13_17_97 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 13) (hp3 : Nat.Prime 17) (hp4 : Nat.Prime 97) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 13) (h23 : 13 < 17) (h34 : 17 < 97) (h45 : 97 < p5) (h56 : p5 < p6)
    (h2d : 13 ∣ b) (h3d : 17 ∣ b) (h4d : 97 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 97, p5, p6}) : False := by
  by_cases hcut : 409 ≤ p5
  · have u6 : 410 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band13 hb0 h169 heq hs_e hbads
  have he3 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h3d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  by_cases hsmall : p5 ≤ 199
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_13_17_97 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 4436 4439 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 4450 4451 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 4450) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 4452 4453 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 4452) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 4458 4461 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 4472 4475 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      exact close_band 2076 2081 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 2081 2082 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 2081) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 2084 2085 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 2084) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      exact close_band 1783 1786 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 1786 1787 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1786) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 1788 1789 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 1788) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 1789 1790 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 1789) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 1668 1669 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1668) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 1670 1671 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1670) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      exact close_band 1671 1674 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 1482 1483 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1482) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 1483 1484 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1483) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      exact close_band 1484 1487 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      exact close_band 1277 1279 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      exact close_band 1279 1281 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1223 1226 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1016 1019 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 928 929 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 928) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 929 930 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 929) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      exact close_band 929 931 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      exact close_band 857 859 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 858 859 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 858) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 859 860 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 859) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 799 801 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 782 784 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 736 738 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 709 711 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 696 698 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      exact close_band 642 643 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 642) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      exact close_band 643 644 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 643) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 584 585 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 584) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 570 571 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 570) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 563 565 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 551 552 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 551) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 513 514 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 513) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 499 500 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 499) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 478 479 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 478) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 479 480 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 479) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      exact close_band 479 480 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 479) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 475 476 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 475) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 467 469 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 457 459 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 445 446 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 445) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 436 438 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 428 430 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 423 425 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 416 418 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 408 409 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 408) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 403 405 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_13_17_101 {x : ℕ} (l : 181 < x) (u : x < 373)
    (hp : x.Prime) : x ∈ ([191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367] : List ℕ) := by
  exact screened_mem (a := 182) (size := 191) [191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_13_17_101 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 13) (hp3 : Nat.Prime 17) (hp4 : Nat.Prime 101) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 13) (h23 : 13 < 17) (h34 : 17 < 101) (h45 : 101 < p5) (h56 : p5 < p6)
    (h2d : 13 ∣ b) (h3d : 17 ∣ b) (h4d : 101 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 101, p5, p6}) : False := by
  by_cases hcut : 373 ≤ p5
  · have u6 : 374 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band13 hb0 h169 heq hs_e hbads
  have he3 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h3d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  by_cases hsmall : p5 ≤ 181
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_13_17_101 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 7192 7193 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 7192) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 7199 7200 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 7199) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 7228 7229 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 7228) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 7236 7237 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 7236) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 7242 7243 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 7242) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 7250 7251 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 7250) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 7279 7280 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 7279) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 7287 7288 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 7287) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 5166 5167 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 5166) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 5169 5170 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 5169) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 5184 5189 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 5192 5196 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 5211 5216 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 3341 3343 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 3349 3351 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 3352 3354 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 3360 3361 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 3360) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 3361 3362 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 3361) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 2852 2854 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 2858 2860 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 2860 2861 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 2860) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 2861 2862 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 2861) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 2866 2868 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      exact close_band 1568 1571 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 1570 1571 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 1570) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 1571 1572 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 1571) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 1572 1573 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1572) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1119 1122 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1027 1030 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 988 991 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 920 922 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 836 839 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 813 815 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 716 718 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 671 673 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 633 635 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 601 603 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 591 593 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 564 566 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 548 550 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 541 542 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 541) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 508 509 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 508) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 470 472 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 461 463 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 457 458 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 457) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 449 450 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 449) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 423 425 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 414 415 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 414) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 400 401 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 400) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 397 398 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 397) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 392 393 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 392) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 385 386 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 385) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 376 377 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 376) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_13_17_103 {x : ℕ} (l : 179 < x) (u : x < 359)
    (hp : x.Prime) : x ∈ ([181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353] : List ℕ) := by
  exact screened_mem (a := 180) (size := 179) [181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_13_17_103 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 13) (hp3 : Nat.Prime 17) (hp4 : Nat.Prime 103) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 13) (h23 : 13 < 17) (h34 : 17 < 103) (h45 : 103 < p5) (h56 : p5 < p6)
    (h2d : 13 ∣ b) (h3d : 17 ∣ b) (h4d : 103 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 103, p5, p6}) : False := by
  by_cases hcut : 359 ≤ p5
  · have u6 : 360 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band13 hb0 h169 heq hs_e hbads
  have he3 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h3d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  by_cases hsmall : p5 ≤ 179
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_13_17_103 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 23612 23613 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 23612) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 23706 23707 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 23706) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 24010 24012 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          rcases eq_or_lt_of_le (show 3 ≤ _ from he3) with hh | he3
          · have b3 := band_exact_three hp3 hh.symm
            exact close_band 24107 24108 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (consecutive p6 24107) (by decide) (by decide)
          · have b3 := band_four hp3 he3
            exact close_band 24109 24110 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (consecutive p6 24109) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 24133 24134 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 24133) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 24232 24233 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 24232) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          rcases eq_or_lt_of_le (show 3 ≤ _ from he3) with hh | he3
          · have b3 := band_exact_three hp3 hh.symm
            exact close_band 24549 24550 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
              (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
              hl0 hl1 b2 b3 b4 b5 (consecutive p6 24549) (by decide) (by decide)
          · have b3 := band_four hp3 he3
            rcases eq_or_lt_of_le (show 2 ≤ _ from he4) with hh | he4
            · have b4 := band_exact_two hp4 hh.symm
              exact close_band 24550 24551 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
                (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
                hl0 hl1 b2 b3 b4 b5 (consecutive p6 24550) (by decide) (by decide)
            · have b4 := band_three hp4 he4
              exact close_band 24551 24552 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
                (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
                hl0 hl1 b2 b3 b4 b5 (consecutive p6 24551) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 24651 24654 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      exact close_band 3002 3010 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 3010 3011 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 3010) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 3011 3012 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 3011) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 3016 3019 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      exact close_band 2579 2586 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 2586 2587 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 2586) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 2590 2591 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 2590) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 2591 2592 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 2591) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 2027 2028 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 2027) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 2030 2031 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 2030) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      exact close_band 2030 2035 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1836 1843 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1202 1206 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 919 922 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 857 859 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 829 831 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 780 782 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 720 722 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 702 704 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 629 630 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 629) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 594 595 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 594) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 564 566 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 538 540 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 530 532 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 509 510 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 509) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 496 497 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 496) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 490 491 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 490) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      exact close_band 462 463 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 462) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 462 463 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 462) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 463 464 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 463) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 431 432 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 431) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 423 425 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 420 421 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 420) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 413 414 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 413) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 391 392 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 391) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 383 384 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 383) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 371 372 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 371) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 369 370 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 369) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 364 365 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 364) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_13_17_107 {x : ℕ} (l : 167 < x) (u : x < 337)
    (hp : x.Prime) : x ∈ ([173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331] : List ℕ) := by
  exact screened_mem (a := 168) (size := 169) [173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_13_17_107 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 13) (hp3 : Nat.Prime 17) (hp4 : Nat.Prime 107) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 13) (h23 : 13 < 17) (h34 : 17 < 107) (h45 : 107 < p5) (h56 : p5 < p6)
    (h2d : 13 ∣ b) (h3d : 17 ∣ b) (h4d : 107 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 107, p5, p6}) : False := by
  by_cases hcut : 337 ≤ p5
  · have u6 : 338 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band13 hb0 h169 heq hs_e hbads
  have he3 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h3d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  by_cases hsmall : p5 ≤ 167
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_13_17_107 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 6589 6598 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 6619 6629 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 6624 6634 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 6655 6656 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 6655) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 6664 6665 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 6664) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 2885 2887 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 2891 2893 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 2892 2894 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 2898 2900 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 2447 2458 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      exact close_band 1430 1432 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 1431 1433 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 1433 1434 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1433) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 1326 1327 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1326) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 1327 1329 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      exact close_band 1328 1330 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1163 1166 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1098 1101 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 835 837 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 688 689 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 688) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      exact close_band 652 653 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 652) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 652 653 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 652) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 653 654 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 653) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 636 638 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 607 608 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 607) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 570 571 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 570) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 558 560 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 511 512 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 511) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 488 489 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 488) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 467 469 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 450 451 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 450) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 444 445 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 444) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 429 430 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 429) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 420 421 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 420) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 415 416 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 415) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 395 397 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      exact close_band 372 373 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 372) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 372 373 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 372) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 372 373 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 372) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 373 374 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 373) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 367 368 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 367) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 364 365 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 364) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 359 360 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 359) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 342 343 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 342) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_13_17_109 {x : ℕ} (l : 163 < x) (u : x < 331)
    (hp : x.Prime) : x ∈ ([167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] : List ℕ) := by
  exact screened_mem (a := 164) (size := 167) [167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_13_17_109 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 13) (hp3 : Nat.Prime 17) (hp4 : Nat.Prime 109) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 13) (h23 : 13 < 17) (h34 : 17 < 109) (h45 : 109 < p5) (h56 : p5 < p6)
    (h2d : 13 ∣ b) (h3d : 17 ∣ b) (h4d : 109 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 109, p5, p6}) : False := by
  by_cases hcut : 331 ≤ p5
  · have u6 : 332 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band13 hb0 h169 heq hs_e hbads
  have he3 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h3d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  by_cases hsmall : p5 ≤ 163
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_13_17_109 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 8626 8627 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 8626) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 8642 8643 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 8642) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 8678 8680 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 8695 8696 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 8695) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 8684 8685 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 8684) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 8700 8701 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 8700) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 8737 8738 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 8737) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 8753 8755 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 3079 3081 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 3085 3088 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 3086 3089 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 3093 3096 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1924 1931 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 1719 1721 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 1721 1723 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 1721 1723 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 1723 1725 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1146 1149 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1079 1082 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 968 971 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 922 925 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 729 731 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 614 616 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 586 587 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 586) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 573 574 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 573) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 549 551 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 518 520 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 509 511 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 470 471 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 470) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 450 451 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 450) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le he4 with hh | he4
    · have b4 := band_exact hp4 hh.symm
      rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
      · have b3 := band_exact_two hp3 hh.symm
        exact close_band 432 433 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 432) (by decide) (by decide)
      · have b3 := band_three hp3 he3
        exact close_band 433 434 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 433) (by decide) (by decide)
    · have b4 := band_two hp4 he4
      exact close_band 433 434 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 433) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 417 418 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 417) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 412 414 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 399 400 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 399) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 391 392 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 391) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 387 389 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 370 371 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 370) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 350 351 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 350) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 345 346 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 345) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 342 343 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 342) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 338 339 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 338) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_13_17_113 {x : ℕ} (l : 151 < x) (u : x < 311)
    (hp : x.Prime) : x ∈ ([157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307] : List ℕ) := by
  exact screened_mem (a := 152) (size := 159) [157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_13_17_113 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 13) (hp3 : Nat.Prime 17) (hp4 : Nat.Prime 113) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 13) (h23 : 13 < 17) (h34 : 17 < 113) (h45 : 113 < p5) (h56 : p5 < p6)
    (h2d : 13 ∣ b) (h3d : 17 ∣ b) (h4d : 113 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 113, p5, p6}) : False := by
  by_cases hcut : 311 ≤ p5
  · have u6 : 312 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band13 hb0 h169 heq hs_e hbads
  have he3 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h3d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  by_cases hsmall : p5 ≤ 151
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_13_17_113 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
    · have b3 := band_exact_two hp3 hh.symm
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 16714 16715 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 16714) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 16787 16788 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 16787) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 16910 16911 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 16910) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 16984 16985 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 16984) (by decide) (by decide)
    · have b3 := band_three hp3 he3
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 16913 16914 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 16913) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 16987 16989 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 17113 17115 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 17189 17191 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
    · have b3 := band_exact_two hp3 hh.symm
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        exact close_band 3381 3385 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 3389 3390 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 3389) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 3392 3393 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 3392) (by decide) (by decide)
    · have b3 := band_three hp3 he3
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 3389 3390 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 3389) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 3392 3393 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 3392) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        exact close_band 3397 3401 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 2254 2264 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1533 1537 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
    · have b3 := band_exact_two hp3 hh.symm
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        exact close_band 1180 1181 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1180) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        exact close_band 1181 1182 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1181) (by decide) (by decide)
    · have b3 := band_three hp3 he3
      exact close_band 1181 1183 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1100 1103 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 833 835 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 797 799 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 735 737 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
    · have b3 := band_exact_two hp3 hh.symm
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        exact close_band 708 709 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 708) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        exact close_band 709 710 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 709) (by decide) (by decide)
    · have b3 := band_three hp3 he3
      exact close_band 709 710 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 709) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 589 590 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 589) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 511 513 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 492 493 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 492) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 482 484 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 465 467 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 443 444 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 443) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 436 438 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 407 408 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 407) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 392 393 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 392) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 379 380 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 379) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 367 368 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 367) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 363 364 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 363) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 353 354 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 353) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 347 348 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 347) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 344 345 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 344) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 330 331 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 330) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 314 315 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 314) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_13_17_127 {x : ℕ} (l : 131 < x) (u : x < 271)
    (hp : x.Prime) : x ∈ ([137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269] : List ℕ) := by
  exact screened_mem (a := 132) (size := 139) [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_13_17_127 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 13) (hp3 : Nat.Prime 17) (hp4 : Nat.Prime 127) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 13) (h23 : 13 < 17) (h34 : 17 < 127) (h45 : 127 < p5) (h56 : p5 < p6)
    (h2d : 13 ∣ b) (h3d : 17 ∣ b) (h4d : 127 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 127, p5, p6}) : False := by
  by_cases hcut : 271 ≤ p5
  · have u6 : 272 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band13 hb0 h169 heq hs_e hbads
  have he3 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h3d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  by_cases hsmall : p5 ≤ 131
  · have he := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have hl := lo_mono hp5 he hsmall
    exact close_lo6 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hl0 hl1 b2.2.1 b3.2.1 b4.2.1 hl (by decide)
  have li := cases_eliminate_13_17_127 (Nat.lt_of_not_ge hsmall) (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
    · have b3 := band_exact_two hp3 hh.symm
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 9321 9322 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 9321) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 9355 9356 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 9355) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 9364 9365 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 9364) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 9398 9399 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 9398) (by decide) (by decide)
    · have b3 := band_three hp3 he3
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 9383 9384 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 9383) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 9417 9418 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 9417) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 9426 9427 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 9426) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 9461 9462 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 9461) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
    · have b3 := band_exact_two hp3 hh.symm
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        exact close_band 4694 4703 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        exact close_band 4704 4714 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b3 := band_three hp3 he3
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        exact close_band 4709 4718 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 4720 4721 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 4720) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 4728 4729 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 4728) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
    · have b3 := band_exact_two hp3 hh.symm
      exact close_band 1430 1433 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b3 := band_three hp3 he3
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        exact close_band 1432 1433 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1432) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        exact close_band 1433 1434 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1433) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 1268 1271 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 958 961 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 782 784 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 701 702 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 701) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 611 613 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
    · have b3 := band_exact_two hp3 hh.symm
      exact close_band 546 547 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 546) (by decide) (by decide)
    · have b3 := band_three hp3 he3
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        exact close_band 546 547 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 546) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        exact close_band 547 548 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 547) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 528 530 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 458 459 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 458) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 447 448 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 447) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 427 428 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 427) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 417 419 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 373 374 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 373) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 340 341 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 340) (by decide) (by decide)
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
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 319 320 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 319) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 309 310 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 309) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 305 306 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 305) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 291 292 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 291) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 283 284 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 283) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 276 277 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 276) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 270 271 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 270) (by decide) (by decide)

set_option maxHeartbeats 3000000 in
private lemma cases_eliminate_13_17_131 {x : ℕ} (l : 131 < x) (u : x < 263)
    (hp : x.Prime) : x ∈ ([137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] : List ℕ) := by
  exact screened_mem (a := 132) (size := 131) [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] hp l u (by decide +kernel)

set_option maxHeartbeats 5000000 in
private lemma eliminate_13_17_131 {b p5 p6 : ℕ} (hb0 : b ≠ 0) (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hp0 : Nat.Prime 7) (hp1 : Nat.Prime 11) (hp2 : Nat.Prime 13) (hp3 : Nat.Prime 17) (hp4 : Nat.Prime 131) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6)
    (h01 : 7 < 11) (h12 : 11 < 13) (h23 : 13 < 17) (h34 : 17 < 131) (h45 : 131 < p5) (h56 : p5 < p6)
    (h2d : 13 ∣ b) (h3d : 17 ∣ b) (h4d : 131 ∣ b) (h5d : p5 ∣ b) (h6d : p6 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 131, p5, p6}) : False := by
  by_cases hcut : 263 ≤ p5
  · have u6 : 264 ≤ p6 := Nat.succ_le_of_lt (lt_of_le_of_lt hcut h56)
    exact elim_upper_b7 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      hp0.one_lt hp1.one_lt hp2.one_lt hp3.one_lt hp4.one_lt (by decide) (by decide)
      le_rfl le_rfl le_rfl le_rfl le_rfl hcut u6 (by decide)
  have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
  have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
  have b2 := band13 hb0 h169 heq hs_e hbads
  have he3 : 2 ≤ b.factorization 17 := by
    have hsq' : 289 ∣ b := hsq.1 h3d
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hsq'
    exact (hp3.pow_dvd_iff_le_factorization hb0).mp hsq'
  have b3 := band_two hp3 he3
  have he4 := (hp4.dvd_iff_one_le_factorization hb0).mp h4d
  have b4 := band_basic hp4 he4
  have li := cases_eliminate_13_17_131 h45 (Nat.lt_of_not_ge hcut) hp5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 2861 2875 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
    · have b3 := band_exact_two hp3 hh.symm
      exact close_band 2196 2201 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
    · have b3 := band_three hp3 he3
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        exact close_band 2200 2202 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 2202 2203 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 2202) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 2204 2205 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 2204) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
    · have b3 := band_exact_two hp3 hh.symm
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 1062 1063 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 1062) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 1063 1064 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 1063) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        exact close_band 1063 1064 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 1063) (by decide) (by decide)
    · have b3 := band_three hp3 he3
      exact close_band 1063 1065 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    rcases eq_or_lt_of_le (show 2 ≤ _ from he3) with hh | he3
    · have b3 := band_exact_two hp3 hh.symm
      rcases eq_or_lt_of_le he4 with hh | he4
      · have b4 := band_exact hp4 hh.symm
        exact close_band 970 971 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
          (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
          hl0 hl1 b2 b3 b4 b5 (consecutive p6 970) (by decide) (by decide)
      · have b4 := band_two hp4 he4
        rcases eq_or_lt_of_le he5 with hh | he5
        · have b5 := band_exact hp5 hh.symm
          exact close_band 970 971 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 970) (by decide) (by decide)
        · have b5 := band_two hp5 he5
          exact close_band 971 972 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
            (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
            hl0 hl1 b2 b3 b4 b5 (consecutive p6 971) (by decide) (by decide)
    · have b3 := band_three hp3 he3
      exact close_band 971 972 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
        (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
        hl0 hl1 b2 b3 b4 b5 (consecutive p6 971) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 778 780 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 657 659 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 599 601 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 532 534 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 482 484 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 468 470 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 412 413 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 412) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 403 404 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 403) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 387 388 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 387) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 379 380 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 379) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 342 343 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 342) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 314 315 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 314) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 307 308 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 307) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 303 304 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 303) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 296 297 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 296) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 287 288 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 287) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 284 285 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 284) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 271 273 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (by by_contra h; push Not at h; obtain ⟨u, v⟩ := h; interval_cases p6 <;> exact absurd hp6 (by norm_num)) (by decide) (by decide)
  · have he5 := (hp5.dvd_iff_one_le_factorization hb0).mp h5d
    have b5 := band_basic hp5 he5
    exact close_band 265 266 hb0 heq hp0 hp1 hp2 hp3 hp4 hp5 hp6 h01 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) hp0.one_lt hp1.one_lt (by decide)
      hl0 hl1 b2 b3 b4 b5 (consecutive p6 265) (by decide) (by decide)

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro b hodd h3b h5b hc7 h49 h11d h13d h121 h169 h17d hlow hhigh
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
  have hp2_eq : p2 = 13 := by
    have hm : 13 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13d, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : p2 ≤ 13 := by rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h23, h34, h45, h56]
    have hp2_o := hodd_p hp2 h2d
    have hge13 : 13 ≤ p2 := by
      by_contra hlt; push Not at hlt
      interval_cases p2 <;> first | exact absurd hp2_o (by decide) | omega
    exact le_antisymm hle hge13
  subst hp2_eq
  have hp3_eq : p3 = 17 := by
    have hm : 17 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17d, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : p3 ≤ 17 := by rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h34, h45, h56]
    have hp3_o := hodd_p hp3 h3d
    have hge17 : 17 ≤ p3 := by
      by_contra hlt; push Not at hlt
      interval_cases p3 <;> first | exact absurd hp3_o (by decide) | exact absurd hp3 (by norm_num) | omega
    exact le_antisymm hle hge17
  subst hp3_eq
  have hge_after17 : ∀ lo : ℕ, lo ≤ p4 → ∀ p : ℕ, p.Prime → 17 < p → p ∣ b → lo ≤ p := by
    intro lo hlo p hqp h17p hqd
    have hqm : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hb0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [hlo, h17p, h45, h56]
  obtain ⟨p, hp, hgt, hd, h131⟩ := hhigh
  have hl := hlow p4 hp4 h34 h4d
  have hu := (hge_after17 p4 le_rfl p hp hgt hd).trans h131
  have li : p4 ∈ ([97, 101, 103, 107, 109, 113, 127, 131] : List ℕ) :=
    screened_mem (a := 97) (size := 35) [97, 101, 103, 107, 109, 113, 127, 131] hp4 hl (Nat.lt_succ_of_le hu) (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at li
  rcases li with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eliminate_13_17_97 hb0 h49 h121 h169 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_13_17_101 hb0 h49 h121 h169 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_13_17_103 hb0 h49 h121 h169 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_13_17_107 hb0 h49 h121 h169 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_13_17_109 hb0 h49 h121 h169 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_13_17_113 hb0 h49 h121 h169 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_13_17_127 hb0 h49 h121 h169 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
  · exact eliminate_13_17_131 hb0 h49 h121 h169 hsq hbads heq hs_e hp0 hp1 hp2 hp3 hp4 hp5 hp6
      h01 h12 h23 h34 h45 h56 h2d h3d h4d h5d h6d hpf
