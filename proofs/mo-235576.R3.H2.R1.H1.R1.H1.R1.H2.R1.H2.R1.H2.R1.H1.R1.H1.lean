import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1`

Eliminates `b.primeFactors = {7, 13, 17, 19, 23, 83, q}` with `131357 ≤ q ≤ 148060`
by case-splitting `b.factorization 17 = 2` vs `3 ≤ b.factorization 17` and
`b.factorization 23 = 2` vs `3 ≤ b.factorization 23`, combined with Euler quadratic
obstructions on `7, 13, 17, 19, 23, 83`.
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

private lemma not_dvd_3_sigma {b : ℕ} (hb0 : b ≠ 0)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) : ¬ 3 ∣ sigma 1 (b ^ 2) := by
  intro ⟨k, hk⟩
  have h3b1 : 1 ≤ 3 * b ^ 2 := by
    have := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0); omega
  rw [hk] at heq; omega

private lemma euler_bad_7 : (3 : ZMod 7) ^ ((7 - 1) / 2) ≠ 1 := by
  have : NeZero 7 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 7) ^ 2 = (2 : ZMod 7) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 7 = 2)
  have hval : (3 : ZMod 7) ^ ((7 - 1) / 2) = (6 : ZMod 7) := by
    have hexp : (7 - 1) / 2 = 1 + 2 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 7) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    exact zmul_step (by decide : (3 * 2) % 7 = 6)
  intro h; rw [hval] at h
  change ((6 : ℕ) : ZMod 7) = ((1 : ℕ) : ZMod 7) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_19 : (3 : ZMod 19) ^ ((19 - 1) / 2) ≠ 1 := by
  have : NeZero 19 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 19) ^ 2 = (9 : ZMod 19) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 19 = 9)
  have p_4 : (3 : ZMod 19) ^ 4 = (5 : ZMod 19) := by
    have hs : (3 : ZMod 19) ^ 4 = (3 : ZMod 19) ^ 2 * (3 : ZMod 19) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 19 = 5)
  have p_8 : (3 : ZMod 19) ^ 8 = (6 : ZMod 19) := by
    have hs : (3 : ZMod 19) ^ 8 = (3 : ZMod 19) ^ 4 * (3 : ZMod 19) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (5 * 5) % 19 = 6)
  have hval : (3 : ZMod 19) ^ ((19 - 1) / 2) = (18 : ZMod 19) := by
    have hexp : (19 - 1) / 2 = 1 + 8 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 19) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_one]
    rw [p_8]
    exact zmul_step (by decide : (3 * 6) % 19 = 18)
  intro h; rw [hval] at h
  change ((18 : ℕ) : ZMod 19) = ((1 : ℕ) : ZMod 19) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_29 : (3 : ZMod 29) ^ ((29 - 1) / 2) ≠ 1 := by
  have : NeZero 29 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 29) ^ 2 = (9 : ZMod 29) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 29 = 9)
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
    rw [show (9 : ZMod 29) * (23 : ZMod 29) = (4 : ZMod 29) from zmul_step (by decide : (9 * 23) % 29 = 4)]
    exact zmul_step (by decide : (4 * 7) % 29 = 28)
  intro h; rw [hval] at h
  change ((28 : ℕ) : ZMod 29) = ((1 : ℕ) : ZMod 29) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_151 : (3 : ZMod 151) ^ ((151 - 1) / 2) ≠ 1 := by
  have : NeZero 151 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 151) ^ 2 = (9 : ZMod 151) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 151 = 9)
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
    rw [show (3 : ZMod 151) * (9 : ZMod 151) = (27 : ZMod 151) from zmul_step (by decide : (3 * 9) % 151 = 27)]
    rw [show (27 : ZMod 151) * (68 : ZMod 151) = (24 : ZMod 151) from zmul_step (by decide : (27 * 68) % 151 = 24)]
    exact zmul_step (by decide : (24 * 44) % 151 = 150)
  intro h; rw [hval] at h
  change ((150 : ℕ) : ZMod 151) = ((1 : ℕ) : ZMod 151) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_701 : (3 : ZMod 701) ^ ((701 - 1) / 2) ≠ 1 := by
  have : NeZero 701 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 701) ^ 2 = (9 : ZMod 701) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 701 = 9)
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
    rw [show (9 : ZMod 701) * (81 : ZMod 701) = (28 : ZMod 701) from zmul_step (by decide : (9 * 81) % 701 = 28)]
    rw [show (28 : ZMod 701) * (252 : ZMod 701) = (46 : ZMod 701) from zmul_step (by decide : (28 * 252) % 701 = 46)]
    rw [show (46 : ZMod 701) * (414 : ZMod 701) = (117 : ZMod 701) from zmul_step (by decide : (46 * 414) % 701 = 117)]
    rw [show (117 : ZMod 701) * (528 : ZMod 701) = (88 : ZMod 701) from zmul_step (by decide : (117 * 528) % 701 = 88)]
    exact zmul_step (by decide : (88 * 231) % 701 = 700)
  intro h; rw [hval] at h
  change ((700 : ℕ) : ZMod 701) = ((1 : ℕ) : ZMod 701) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_1123 : (3 : ZMod 1123) ^ ((1123 - 1) / 2) ≠ 1 := by
  have : NeZero 1123 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 1123) ^ 2 = (9 : ZMod 1123) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 1123 = 9)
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
    rw [show (3 : ZMod 1123) * (1008 : ZMod 1123) = (778 : ZMod 1123) from zmul_step (by decide : (3 * 1008) % 1123 = 778)]
    rw [show (778 : ZMod 1123) * (872 : ZMod 1123) = (124 : ZMod 1123) from zmul_step (by decide : (778 * 872) % 1123 = 124)]
    exact zmul_step (by decide : (124 * 643) % 1123 = 1122)
  intro h; rw [hval] at h
  change ((1122 : ℕ) : ZMod 1123) = ((1 : ℕ) : ZMod 1123) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_2801 : (3 : ZMod 2801) ^ ((2801 - 1) / 2) ≠ 1 := by
  have : NeZero 2801 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 2801) ^ 2 = (9 : ZMod 2801) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 2801 = 9)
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
    rw [show (959 : ZMod 2801) * (953 : ZMod 2801) = (801 : ZMod 2801) from zmul_step (by decide : (959 * 953) % 2801 = 801)]
    rw [show (801 : ZMod 2801) * (685 : ZMod 2801) = (2490 : ZMod 2801) from zmul_step (by decide : (801 * 685) % 2801 = 2490)]
    rw [show (2490 : ZMod 2801) * (1458 : ZMod 2801) = (324 : ZMod 2801) from zmul_step (by decide : (2490 * 1458) % 2801 = 324)]
    rw [show (324 : ZMod 2801) * (1612 : ZMod 2801) = (1302 : ZMod 2801) from zmul_step (by decide : (324 * 1612) % 2801 = 1302)]
    exact zmul_step (by decide : (1302 * 1237) % 2801 = 2800)
  intro h; rw [hval] at h
  change ((2800 : ℕ) : ZMod 2801) = ((1 : ℕ) : ZMod 2801) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_30941 : (3 : ZMod 30941) ^ ((30941 - 1) / 2) ≠ 1 := by
  have : NeZero 30941 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 30941) ^ 2 = (9 : ZMod 30941) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 30941 = 9)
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
    rw [show (9 : ZMod 30941) * (81 : ZMod 30941) = (729 : ZMod 30941) from zmul_step (by decide : (9 * 81) % 30941 = 729)]
    rw [show (729 : ZMod 30941) * (6561 : ZMod 30941) = (18055 : ZMod 30941) from zmul_step (by decide : (729 * 6561) % 30941 = 18055)]
    rw [show (18055 : ZMod 30941) * (8799 : ZMod 30941) = (14851 : ZMod 30941) from zmul_step (by decide : (18055 * 8799) % 30941 = 14851)]
    rw [show (14851 : ZMod 30941) * (8019 : ZMod 30941) = (29201 : ZMod 30941) from zmul_step (by decide : (14851 * 8019) % 30941 = 29201)]
    rw [show (29201 : ZMod 30941) * (21808 : ZMod 30941) = (18687 : ZMod 30941) from zmul_step (by decide : (29201 * 21808) % 30941 = 18687)]
    rw [show (18687 : ZMod 30941) * (25694 : ZMod 30941) = (1340 : ZMod 30941) from zmul_step (by decide : (18687 * 25694) % 30941 = 1340)]
    rw [show (1340 : ZMod 30941) * (24460 : ZMod 30941) = (9881 : ZMod 30941) from zmul_step (by decide : (1340 * 24460) % 30941 = 9881)]
    exact zmul_step (by decide : (9881 * 16424) % 30941 = 30940)
  intro h; rw [hval] at h
  change ((30940 : ℕ) : ZMod 30941) = ((1 : ℕ) : ZMod 30941) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_5229043 : (3 : ZMod 5229043) ^ ((5229043 - 1) / 2) ≠ 1 := by
  have : NeZero 5229043 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 5229043) ^ 2 = (9 : ZMod 5229043) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 5229043 = 9)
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
    rw [show (3 : ZMod 5229043) * (6561 : ZMod 5229043) = (19683 : ZMod 5229043) from zmul_step (by decide : (3 * 6561) % 5229043 = 19683)]
    rw [show (19683 : ZMod 5229043) * (1214377 : ZMod 5229043) = (626938 : ZMod 5229043) from zmul_step (by decide : (19683 * 1214377) % 5229043 = 626938)]
    rw [show (626938 : ZMod 5229043) * (1104140 : ZMod 5229043) = (1381937 : ZMod 5229043) from zmul_step (by decide : (626938 * 1104140) % 5229043 = 1381937)]
    rw [show (1381937 : ZMod 5229043) * (5138408 : ZMod 5229043) = (4636027 : ZMod 5229043) from zmul_step (by decide : (1381937 * 5138408) % 5229043 = 4636027)]
    rw [show (4636027 : ZMod 5229043) * (5105715 : ZMod 5229043) = (2081850 : ZMod 5229043) from zmul_step (by decide : (4636027 * 5105715) % 5229043 = 2081850)]
    rw [show (2081850 : ZMod 5229043) * (2884248 : ZMod 5229043) = (4102427 : ZMod 5229043) from zmul_step (by decide : (2081850 * 2884248) % 5229043 = 4102427)]
    rw [show (4102427 : ZMod 5229043) * (2838461 : ZMod 5229043) = (2271975 : ZMod 5229043) from zmul_step (by decide : (4102427 * 2838461) % 5229043 = 2271975)]
    rw [show (2271975 : ZMod 5229043) * (3684551 : ZMod 5229043) = (1445267 : ZMod 5229043) from zmul_step (by decide : (2271975 * 3684551) % 5229043 = 1445267)]
    rw [show (1445267 : ZMod 5229043) * (2724765 : ZMod 5229043) = (4966826 : ZMod 5229043) from zmul_step (by decide : (1445267 * 2724765) % 5229043 = 4966826)]
    rw [show (4966826 : ZMod 5229043) * (2640621 : ZMod 5229043) = (3699217 : ZMod 5229043) from zmul_step (by decide : (4966826 * 2640621) % 5229043 = 3699217)]
    rw [show (3699217 : ZMod 5229043) * (2715571 : ZMod 5229043) = (3274865 : ZMod 5229043) from zmul_step (by decide : (3699217 * 2715571) % 5229043 = 3274865)]
    rw [show (3274865 : ZMod 5229043) * (5216775 : ZMod 5229043) = (3922592 : ZMod 5229043) from zmul_step (by decide : (3274865 * 5216775) % 5229043 = 3922592)]
    exact zmul_step (by decide : (3922592 * 2245631) % 5229043 = 5229042)
  intro h; rw [hval] at h
  change ((5229042 : ℕ) : ZMod 5229043) = ((1 : ℕ) : ZMod 5229043) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_25646167 : (3 : ZMod 25646167) ^ ((25646167 - 1) / 2) ≠ 1 := by
  have : NeZero 25646167 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 25646167) ^ 2 = (9 : ZMod 25646167) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 25646167 = 9)
  have p_4 : (3 : ZMod 25646167) ^ 4 = (81 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 4 = (3 : ZMod 25646167) ^ 2 * (3 : ZMod 25646167) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 25646167 = 81)
  have p_8 : (3 : ZMod 25646167) ^ 8 = (6561 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 8 = (3 : ZMod 25646167) ^ 4 * (3 : ZMod 25646167) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 25646167 = 6561)
  have p_16 : (3 : ZMod 25646167) ^ 16 = (17400554 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 16 = (3 : ZMod 25646167) ^ 8 * (3 : ZMod 25646167) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 25646167 = 17400554)
  have p_32 : (3 : ZMod 25646167) ^ 32 = (16396908 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 32 = (3 : ZMod 25646167) ^ 16 * (3 : ZMod 25646167) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (17400554 * 17400554) % 25646167 = 16396908)
  have p_64 : (3 : ZMod 25646167) ^ 64 = (817503 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 64 = (3 : ZMod 25646167) ^ 32 * (3 : ZMod 25646167) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (16396908 * 16396908) % 25646167 = 817503)
  have p_128 : (3 : ZMod 25646167) ^ 128 = (23335323 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 128 = (3 : ZMod 25646167) ^ 64 * (3 : ZMod 25646167) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (817503 * 817503) % 25646167 = 23335323)
  have p_256 : (3 : ZMod 25646167) ^ 256 = (6391930 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 256 = (3 : ZMod 25646167) ^ 128 * (3 : ZMod 25646167) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (23335323 * 23335323) % 25646167 = 6391930)
  have p_512 : (3 : ZMod 25646167) ^ 512 = (14354202 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 512 = (3 : ZMod 25646167) ^ 256 * (3 : ZMod 25646167) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (6391930 * 6391930) % 25646167 = 14354202)
  have p_1024 : (3 : ZMod 25646167) ^ 1024 = (14147114 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 1024 = (3 : ZMod 25646167) ^ 512 * (3 : ZMod 25646167) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (14354202 * 14354202) % 25646167 = 14147114)
  have p_2048 : (3 : ZMod 25646167) ^ 2048 = (19431187 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 2048 = (3 : ZMod 25646167) ^ 1024 * (3 : ZMod 25646167) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (14147114 * 14147114) % 25646167 = 19431187)
  have p_4096 : (3 : ZMod 25646167) ^ 4096 = (2173863 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 4096 = (3 : ZMod 25646167) ^ 2048 * (3 : ZMod 25646167) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (19431187 * 19431187) % 25646167 = 2173863)
  have p_8192 : (3 : ZMod 25646167) ^ 8192 = (15026681 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 8192 = (3 : ZMod 25646167) ^ 4096 * (3 : ZMod 25646167) ^ 4096 := by rw [← pow_add]
    rw [hs, p_4096]
    exact zmul_step (by decide : (2173863 * 2173863) % 25646167 = 15026681)
  have p_16384 : (3 : ZMod 25646167) ^ 16384 = (3093768 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 16384 = (3 : ZMod 25646167) ^ 8192 * (3 : ZMod 25646167) ^ 8192 := by rw [← pow_add]
    rw [hs, p_8192]
    exact zmul_step (by decide : (15026681 * 15026681) % 25646167 = 3093768)
  have p_32768 : (3 : ZMod 25646167) ^ 32768 = (20097921 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 32768 = (3 : ZMod 25646167) ^ 16384 * (3 : ZMod 25646167) ^ 16384 := by rw [← pow_add]
    rw [hs, p_16384]
    exact zmul_step (by decide : (3093768 * 3093768) % 25646167 = 20097921)
  have p_65536 : (3 : ZMod 25646167) ^ 65536 = (16364917 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 65536 = (3 : ZMod 25646167) ^ 32768 * (3 : ZMod 25646167) ^ 32768 := by rw [← pow_add]
    rw [hs, p_32768]
    exact zmul_step (by decide : (20097921 * 20097921) % 25646167 = 16364917)
  have p_131072 : (3 : ZMod 25646167) ^ 131072 = (24826884 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 131072 = (3 : ZMod 25646167) ^ 65536 * (3 : ZMod 25646167) ^ 65536 := by rw [← pow_add]
    rw [hs, p_65536]
    exact zmul_step (by decide : (16364917 * 16364917) % 25646167 = 24826884)
  have p_262144 : (3 : ZMod 25646167) ^ 262144 = (13151365 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 262144 = (3 : ZMod 25646167) ^ 131072 * (3 : ZMod 25646167) ^ 131072 := by rw [← pow_add]
    rw [hs, p_131072]
    exact zmul_step (by decide : (24826884 * 24826884) % 25646167 = 13151365)
  have p_524288 : (3 : ZMod 25646167) ^ 524288 = (9961050 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 524288 = (3 : ZMod 25646167) ^ 262144 * (3 : ZMod 25646167) ^ 262144 := by rw [← pow_add]
    rw [hs, p_262144]
    exact zmul_step (by decide : (13151365 * 13151365) % 25646167 = 9961050)
  have p_1048576 : (3 : ZMod 25646167) ^ 1048576 = (10303866 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 1048576 = (3 : ZMod 25646167) ^ 524288 * (3 : ZMod 25646167) ^ 524288 := by rw [← pow_add]
    rw [hs, p_524288]
    exact zmul_step (by decide : (9961050 * 9961050) % 25646167 = 10303866)
  have p_2097152 : (3 : ZMod 25646167) ^ 2097152 = (11445694 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 2097152 = (3 : ZMod 25646167) ^ 1048576 * (3 : ZMod 25646167) ^ 1048576 := by rw [← pow_add]
    rw [hs, p_1048576]
    exact zmul_step (by decide : (10303866 * 10303866) % 25646167 = 11445694)
  have p_4194304 : (3 : ZMod 25646167) ^ 4194304 = (7396260 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 4194304 = (3 : ZMod 25646167) ^ 2097152 * (3 : ZMod 25646167) ^ 2097152 := by rw [← pow_add]
    rw [hs, p_2097152]
    exact zmul_step (by decide : (11445694 * 11445694) % 25646167 = 7396260)
  have p_8388608 : (3 : ZMod 25646167) ^ 8388608 = (2883582 : ZMod 25646167) := by
    have hs : (3 : ZMod 25646167) ^ 8388608 = (3 : ZMod 25646167) ^ 4194304 * (3 : ZMod 25646167) ^ 4194304 := by rw [← pow_add]
    rw [hs, p_4194304]
    exact zmul_step (by decide : (7396260 * 7396260) % 25646167 = 2883582)
  have hval : (3 : ZMod 25646167) ^ ((25646167 - 1) / 2) = (25646166 : ZMod 25646167) := by
    have hexp : (25646167 - 1) / 2 = 1 + 2 + 8 + 32 + 512 + 2048 + 8192 + 32768 + 65536 + 131072 + 4194304 + 8388608 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 25646167) ^ k) hexp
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
    rw [pow_one]
    rw [p_2]
    rw [p_8]
    rw [p_32]
    rw [p_512]
    rw [p_2048]
    rw [p_8192]
    rw [p_32768]
    rw [p_65536]
    rw [p_131072]
    rw [p_4194304]
    rw [p_8388608]
    rw [show (3 : ZMod 25646167) * (9 : ZMod 25646167) = (27 : ZMod 25646167) from zmul_step (by decide : (3 * 9) % 25646167 = 27)]
    rw [show (27 : ZMod 25646167) * (6561 : ZMod 25646167) = (177147 : ZMod 25646167) from zmul_step (by decide : (27 * 6561) % 25646167 = 177147)]
    rw [show (177147 : ZMod 25646167) * (16396908 : ZMod 25646167) = (3833223 : ZMod 25646167) from zmul_step (by decide : (177147 * 16396908) % 25646167 = 3833223)]
    rw [show (3833223 : ZMod 25646167) * (14354202 : ZMod 25646167) = (6155059 : ZMod 25646167) from zmul_step (by decide : (3833223 * 14354202) % 25646167 = 6155059)]
    rw [show (6155059 : ZMod 25646167) * (19431187 : ZMod 25646167) = (23297877 : ZMod 25646167) from zmul_step (by decide : (6155059 * 19431187) % 25646167 = 23297877)]
    rw [show (23297877 : ZMod 25646167) * (15026681 : ZMod 25646167) = (18080816 : ZMod 25646167) from zmul_step (by decide : (23297877 * 15026681) % 25646167 = 18080816)]
    rw [show (18080816 : ZMod 25646167) * (20097921 : ZMod 25646167) = (13695788 : ZMod 25646167) from zmul_step (by decide : (18080816 * 20097921) % 25646167 = 13695788)]
    rw [show (13695788 : ZMod 25646167) * (16364917 : ZMod 25646167) = (14636818 : ZMod 25646167) from zmul_step (by decide : (13695788 * 16364917) % 25646167 = 14636818)]
    rw [show (14636818 : ZMod 25646167) * (24826884 : ZMod 25646167) = (15542867 : ZMod 25646167) from zmul_step (by decide : (14636818 * 24826884) % 25646167 = 15542867)]
    rw [show (15542867 : ZMod 25646167) * (7396260 : ZMod 25646167) = (13669085 : ZMod 25646167) from zmul_step (by decide : (15542867 * 7396260) % 25646167 = 13669085)]
    exact zmul_step (by decide : (13669085 * 2883582) % 25646167 = 25646166)
  intro h; rw [hval] at h
  change ((25646166 : ℕ) : ZMod 25646167) = ((1 : ℕ) : ZMod 25646167) at h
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

private lemma factor_b7_q {b q : ℕ} (hb0 : b ≠ 0) (hq : q.Prime) (hqgt : 83 < q)
    (hpf : b.primeFactors = ({7, 13, 17, 19, 23, 83, q} : Finset ℕ)) :
    b ^ 2 = 7 ^ (2 * b.factorization 7) * 13 ^ (2 * b.factorization 13) *
      17 ^ (2 * b.factorization 17) * 19 ^ (2 * b.factorization 19) *
      23 ^ (2 * b.factorization 23) * 83 ^ (2 * b.factorization 83) *
      q ^ (2 * b.factorization q) ∧
    sigma 1 (b ^ 2) = sigma 1 (7 ^ (2 * b.factorization 7)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17)) *
      sigma 1 (19 ^ (2 * b.factorization 19)) * sigma 1 (23 ^ (2 * b.factorization 23)) *
      sigma 1 (83 ^ (2 * b.factorization 83)) * sigma 1 (q ^ (2 * b.factorization q)) := by
  have hb_prod : b = ∏ p ∈ b.primeFactors, p ^ (b.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hb0).symm
  have h7n : (7 : ℕ) ∉ ({13, 17, 19, 23, 83, q} : Finset ℕ) := by simp; omega
  have h13n : (13 : ℕ) ∉ ({17, 19, 23, 83, q} : Finset ℕ) := by simp; omega
  have h17n : (17 : ℕ) ∉ ({19, 23, 83, q} : Finset ℕ) := by simp; omega
  have h19n : (19 : ℕ) ∉ ({23, 83, q} : Finset ℕ) := by simp; omega
  have h23n : (23 : ℕ) ∉ ({83, q} : Finset ℕ) := by simp; omega
  have h83n : (83 : ℕ) ∉ ({q} : Finset ℕ) := by simp; omega
  rw [hpf, Finset.prod_insert h7n, Finset.prod_insert h13n, Finset.prod_insert h17n,
    Finset.prod_insert h19n, Finset.prod_insert h23n, Finset.prod_insert h83n,
    Finset.prod_singleton] at hb_prod
  have hbsq : b ^ 2 = 7 ^ (2 * b.factorization 7) * 13 ^ (2 * b.factorization 13) *
      17 ^ (2 * b.factorization 17) * 19 ^ (2 * b.factorization 19) *
      23 ^ (2 * b.factorization 23) * 83 ^ (2 * b.factorization 83) *
      q ^ (2 * b.factorization q) := by
    conv_lhs => rw [hb_prod]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2, ← mul_assoc]
  have hcop : ∀ {a c : ℕ}, a.Prime → c.Prime → a < c → ∀ x y, Nat.Coprime (a ^ x) (c ^ y) :=
    fun ha hc hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hc).mp hd; omega)).pow x y)
  have h7q : 7 < q := by omega
  have h13q : 13 < q := by omega
  have h17q : 17 < q := by omega
  have h19q : 19 < q := by omega
  have h23q : 23 < q := by omega
  have hsig : sigma 1 (b ^ 2) = sigma 1 (7 ^ (2 * b.factorization 7)) *
      sigma 1 (13 ^ (2 * b.factorization 13)) * sigma 1 (17 ^ (2 * b.factorization 17)) *
      sigma 1 (19 ^ (2 * b.factorization 19)) * sigma 1 (23 ^ (2 * b.factorization 23)) *
      sigma 1 (83 ^ (2 * b.factorization 83)) * sigma 1 (q ^ (2 * b.factorization q)) := by
    rw [hbsq]
    have c7 : Nat.Coprime (7 ^ (2 * b.factorization 7))
        (13 ^ (2 * b.factorization 13) * 17 ^ (2 * b.factorization 17) * 19 ^ (2 * b.factorization 19) *
         23 ^ (2 * b.factorization 23) * 83 ^ (2 * b.factorization 83) * q ^ (2 * b.factorization q)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (hcop (by norm_num) (by norm_num) (by norm_num) _ _) (hcop (by norm_num) (by norm_num) (by norm_num) _ _))
        (hcop (by norm_num) (by norm_num) (by norm_num) _ _)) (hcop (by norm_num) (by norm_num) (by norm_num) _ _))
        (hcop (by norm_num) (by norm_num) (by norm_num) _ _)) (hcop (by norm_num) hq h7q _ _)
    have c13 : Nat.Coprime (13 ^ (2 * b.factorization 13))
        (17 ^ (2 * b.factorization 17) * 19 ^ (2 * b.factorization 19) *
         23 ^ (2 * b.factorization 23) * 83 ^ (2 * b.factorization 83) * q ^ (2 * b.factorization q)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (hcop (by norm_num) (by norm_num) (by norm_num) _ _) (hcop (by norm_num) (by norm_num) (by norm_num) _ _))
        (hcop (by norm_num) (by norm_num) (by norm_num) _ _)) (hcop (by norm_num) (by norm_num) (by norm_num) _ _))
        (hcop (by norm_num) hq h13q _ _)
    have c17 : Nat.Coprime (17 ^ (2 * b.factorization 17))
        (19 ^ (2 * b.factorization 19) * 23 ^ (2 * b.factorization 23) *
         83 ^ (2 * b.factorization 83) * q ^ (2 * b.factorization q)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (hcop (by norm_num) (by norm_num) (by norm_num) _ _) (hcop (by norm_num) (by norm_num) (by norm_num) _ _))
        (hcop (by norm_num) (by norm_num) (by norm_num) _ _)) (hcop (by norm_num) hq h17q _ _)
    have c19 : Nat.Coprime (19 ^ (2 * b.factorization 19))
        (23 ^ (2 * b.factorization 23) * 83 ^ (2 * b.factorization 83) * q ^ (2 * b.factorization q)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (hcop (by norm_num) (by norm_num) (by norm_num) _ _) (hcop (by norm_num) (by norm_num) (by norm_num) _ _))
        (hcop (by norm_num) hq h19q _ _)
    have c23 : Nat.Coprime (23 ^ (2 * b.factorization 23))
        (83 ^ (2 * b.factorization 83) * q ^ (2 * b.factorization q)) :=
      Nat.Coprime.mul_right (hcop (by norm_num) (by norm_num) (by norm_num) _ _) (hcop (by norm_num) hq h23q _ _)
    have c83 : Nat.Coprime (83 ^ (2 * b.factorization 83)) (q ^ (2 * b.factorization q)) :=
      hcop (by norm_num) hq hqgt _ _
    simp only [mul_assoc]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c7),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c13),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c17),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c19),
      isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c23),
      isMultiplicative_sigma.map_mul_of_coprime c83]
  exact ⟨hbsq, hsig⟩

private lemma gap_134059_134077 {q : ℕ} (hq : q.Prime) : q ≤ 134059 ∨ 134077 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_144709_144719 {q : ℕ} (hq : q.Prime) : q ≤ 144709 ∨ 144719 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_144719_144731 {q : ℕ} (hq : q.Prime) : q ≤ 144719 ∨ 144731 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma le_148021_of_le_148060 {q : ℕ} (hq : q.Prime) (hle : q ≤ 148060) : q ≤ 148021 := by
  by_contra hlt; push Not at hlt
  by_cases hm : q ≤ 148040
  · interval_cases q <;> exact absurd hq (by norm_num)
  · have hm' : 148041 ≤ q := by omega
    interval_cases q <;> exact absurd hq (by norm_num)

private lemma up_exact2 {b p : ℕ} (hp : p.Prime) (hf : b.factorization p = 2) :
    p ^ 4 * sigma 1 (p ^ (2 * b.factorization p)) ≤
      (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * b.factorization p) := by
  rw [hf, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.zero_add, pow_zero, pow_one, show (2 : ℕ) * 2 = 4 by rfl]
  ring_nf; exact le_rfl

private lemma lo_7_6 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 49 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) :
    16148168401 * 7 ^ (2 * b.factorization 7) ≤ 13841287201 * sigma 1 (7 ^ (2 * b.factorization 7)) := by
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
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 7 := by
    by_contra hlt
    have heqk : b.factorization 7 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 1123 ∣ sigma 1 (7 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 1123 (by norm_num) (by norm_num) euler_bad_1123 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 7) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_13_5 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 169 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) :
    149346699503 * 13 ^ (2 * b.factorization 13) ≤ 137858491849 * sigma 1 (13 ^ (2 * b.factorization 13)) := by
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
    exact hs3 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 13) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_19_4 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 361 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) :
    17927094321 * 19 ^ (2 * b.factorization 19) ≤ 16983563041 * sigma 1 (19 ^ (2 * b.factorization 19)) := by
  have he2 : 2 ≤ b.factorization 19 := by rw [show (361 : ℕ) = 19 ^ 2 by norm_num] at hd2; exact ((by norm_num : Nat.Prime 19).pow_dvd_iff_le_factorization hb0).mp hd2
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
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 19) he4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_83_2 {b : ℕ} (hb0 : b ≠ 0) (hd1 : 83 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (b ^ 2)) :
    48037081 * 83 ^ (2 * b.factorization 83) ≤ 47458321 * sigma 1 (83 ^ (2 * b.factorization 83)) := by
  have he1 : 1 ≤ b.factorization 83 := ((by norm_num : Nat.Prime 83).dvd_iff_one_le_factorization hb0).mp hd1
  have he2 : 2 ≤ b.factorization 83 := by
    by_contra hlt
    have heqk : b.factorization 83 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (83 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 83), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 19 (by norm_num) (by norm_num) euler_bad_19 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 83) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_83_3 {b : ℕ} (hb0 : b ≠ 0) (hd1 : 83 ∣ b) (hne : b.factorization 83 ≠ 2)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) :
    330927451093 * 83 ^ (2 * b.factorization 83) ≤ 326940373369 * sigma 1 (83 ^ (2 * b.factorization 83)) := by
  have he1 : 1 ≤ b.factorization 83 := ((by norm_num : Nat.Prime 83).dvd_iff_one_le_factorization hb0).mp hd1
  have he2 : 2 ≤ b.factorization 83 := by
    by_contra hlt
    have heqk : b.factorization 83 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (83 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 83), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 19 (by norm_num) (by norm_num) euler_bad_19 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 83 := by omega
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 83) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_17_2 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 289 ∣ b) :
    88741 * 17 ^ (2 * b.factorization 17) ≤ 83521 * sigma 1 (17 ^ (2 * b.factorization 17)) := by
  have he2 : 2 ≤ b.factorization 17 := by
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 17).pow_dvd_iff_le_factorization hb0).mp hd2
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 17) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_17_5 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 289 ∣ b) (hne : b.factorization 17 ≠ 2)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) :
    2141993519227 * 17 ^ (2 * b.factorization 17) ≤ 2015993900449 * sigma 1 (17 ^ (2 * b.factorization 17)) := by
  have he2 : 2 ≤ b.factorization 17 := by
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 17).pow_dvd_iff_le_factorization hb0).mp hd2
  have he3 : 3 ≤ b.factorization 17 := by omega
  have he4 : 4 ≤ b.factorization 17 := by
    by_contra hlt
    have heqk : b.factorization 17 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 25646167 ∣ sigma 1 (17 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 25646167 (by norm_num) (by norm_num) euler_bad_25646167 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 17 := by
    by_contra hlt
    have heqk : b.factorization 17 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (17 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 19 (by norm_num) (by norm_num) euler_bad_19 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 17) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_23_2 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 529 ∣ b) :
    292561 * 23 ^ (2 * b.factorization 23) ≤ 279841 * sigma 1 (23 ^ (2 * b.factorization 23)) := by
  have he2 : 2 ≤ b.factorization 23 := by
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 23).pow_dvd_iff_le_factorization hb0).mp hd2
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 23) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_23_5 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 529 ∣ b) (hne : b.factorization 23 ≠ 2)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) :
    43309534450633 * 23 ^ (2 * b.factorization 23) ≤ 41426511213649 * sigma 1 (23 ^ (2 * b.factorization 23)) := by
  have he2 : 2 ≤ b.factorization 23 := by
    rw [show (529 : ℕ) = 23 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 23).pow_dvd_iff_le_factorization hb0).mp hd2
  have he3 : 3 ≤ b.factorization 23 := by omega
  have he4 : 4 ≤ b.factorization 23 := by
    by_contra hlt
    have heqk : b.factorization 23 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (23 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) euler_bad_29 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 23 := by
    by_contra hlt
    have heqk : b.factorization 23 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (23 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) euler_bad_7 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 23) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro b q hodd _h3b _h5b _hc7 h49 _h11b h169 h289 h361 h529 hqp hqlo hqhi hqd hpf _hmod4 heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  have hs_e : ∀ r : ℕ, r.Prime → r ≠ 2 → (3 : ZMod r) ^ ((r - 1) / 2) ≠ 1 → ¬ r ∣ sigma 1 (b ^ 2) :=
    fun r hr hr2 hbad => not_dvd_sigma_euler3 r hr hr2 hb0 heq hbad
  have hs3 : ¬ 3 ∣ sigma 1 (b ^ 2) := not_dvd_3_sigma hb0 heq
  have h83d : 83 ∣ b := by
    have hmem : 83 ∈ b.primeFactors := by rw [hpf]; simp
    exact Nat.dvd_of_mem_primeFactors hmem
  have hqgt : 83 < q := by linarith only [hqlo]
  obtain ⟨hbsq, hs0⟩ := factor_b7_q hb0 hqp hqgt hpf
  have hb_ge : ∀ (p : ℕ), p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun _ hp hm =>
    (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he7 := hb_ge 7 (by norm_num) (by rw [hpf]; simp)
  have he13 := hb_ge 13 (by norm_num) (by rw [hpf]; simp)
  have he17 := hb_ge 17 (by norm_num) (by rw [hpf]; simp)
  have he19 := hb_ge 19 (by norm_num) (by rw [hpf]; simp)
  have he23 := hb_ge 23 (by norm_num) (by rw [hpf]; simp)
  have he83 := hb_ge 83 (by norm_num) (by rw [hpf]; simp)
  have heq_f := hb_ge q hqp (by rw [hpf]; simp)
  have close_upper : ∀ {n17 d17 n23 d23 n83 d83 qv : ℕ} (hqv1 : 1 < qv) (hqvq : qv ≤ q),
      (d17 * sigma 1 (17 ^ (2 * b.factorization 17)) ≤ n17 * 17 ^ (2 * b.factorization 17)) →
      (d23 * sigma 1 (23 ^ (2 * b.factorization 23)) ≤ n23 * 23 ^ (2 * b.factorization 23)) →
      (d83 * sigma 1 (83 ^ (2 * b.factorization 83)) ≤ n83 * 83 ^ (2 * b.factorization 83)) →
      d17 ≤ 17 ^ (2 * b.factorization 17) →
      d23 ≤ 23 ^ (2 * b.factorization 23) →
      d83 ≤ 83 ^ (2 * b.factorization 83) →
      2 * ((7 * 13 * n17 * 19 * n23 * n83 * qv)) <
        3 * (((7 - 1) * (13 - 1) * d17 * (19 - 1) * d23 * d83 * (qv - 1))) → False := by
    intro n17 d17 n23 d23 n83 d83 qv hqv1 hqvq hu17 hu23 hu83 hd17 hd23 hd83 hrat
    have hu7 := up_mono (p := 7) (e := b.factorization 7) (M := 7) (by norm_num) (by norm_num) le_rfl
    have hu13 := up_mono (p := 13) (e := b.factorization 13) (M := 13) (by norm_num) (by norm_num) le_rfl
    have hu19 := up_mono (p := 19) (e := b.factorization 19) (M := 19) (by norm_num) (by norm_num) le_rfl
    have huq := up_mono (e := b.factorization q) hqp hqv1 hqvq
    have hU := up_step (up_step (up_step (up_step (up_step (up_step hu7 hu13) hu17) hu19) hu23) hu83) huq
    rw [← hbsq, ← hs0] at hU
    have h7p : 7 - 1 < 7 ^ (2 * b.factorization 7) :=
      lt_of_lt_of_le (Nat.sub_lt (by norm_num) zero_lt_one) (Nat.le_self_pow (by linarith only [he7]) 7)
    have h13p : 13 - 1 ≤ 13 ^ (2 * b.factorization 13) :=
      le_trans (Nat.sub_le 13 1) (Nat.le_self_pow (by linarith only [he13]) 13)
    have h19p : 19 - 1 ≤ 19 ^ (2 * b.factorization 19) :=
      le_trans (Nat.sub_le 19 1) (Nat.le_self_pow (by linarith only [he19]) 19)
    have hqp_p : qv - 1 ≤ q ^ (2 * b.factorization q) :=
      le_trans (Nat.sub_le qv 1) (le_trans hqvq (Nat.le_self_pow (by linarith only [heq_f]) q))
    have hDb : (7 - 1) * (13 - 1) * d17 * (19 - 1) * d23 * d83 * (qv - 1) < b ^ 2 := by
      rw [hbsq]
      exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le h7p h13p (pow_pos (by norm_num) _))
          hd17 (pow_pos (by norm_num) _)) h19p (pow_pos (by norm_num) _))
          hd23 (pow_pos (by norm_num) _)) hd83 (pow_pos (by norm_num) _)) hqp_p (pow_pos hqp.pos _)
    exact elim_upper3 heq hb0 hDb hU hrat
  have close_lower : ∀ {n17 d17 n23 d23 n83 d83 qhi : ℕ} (hqhi : q ≤ qhi),
      0 < d17 → 0 < d23 → 0 < d83 →
      (n17 * 17 ^ (2 * b.factorization 17) ≤ d17 * sigma 1 (17 ^ (2 * b.factorization 17))) →
      (n23 * 23 ^ (2 * b.factorization 23) ≤ d23 * sigma 1 (23 ^ (2 * b.factorization 23))) →
      (n83 * 83 ^ (2 * b.factorization 83) ≤ d83 * sigma 1 (83 ^ (2 * b.factorization 83))) →
      3 * (13841287201 * 137858491849 * d17 * 16983563041 * d23 * d83 * qhi ^ 2) ≤
        2 * (16148168401 * 149346699503 * n17 * 17927094321 * n23 * n83 * (qhi ^ 2 + qhi + 1)) → False := by
    intro n17 d17 n23 d23 n83 d83 qhi hqhi hd17 hd23 hd83 hl17 hl23 hl83 hrat
    have hl7 := lo_7_6 hb0 h49 hs_e hs3
    have hl13 := lo_13_5 hb0 h169 hs_e hs3
    have hl19 := lo_19_4 hb0 h361 hs_e hs3
    have hlq := lo_mono hqp heq_f hqhi
    have hL := lo_step (lo_step (lo_step (lo_step (lo_step (lo_step hl7 hl13) hl17) hl19) hl23) hl83) hlq
    rw [← hbsq, ← hs0] at hL
    have hqhi_pos : 0 < qhi := lt_of_lt_of_le hqp.pos hqhi
    exact elim_lower3 (by positivity) heq hb0 hL hrat
  have hu83_m := up_mono (p := 83) (e := b.factorization 83) (M := 83) (by norm_num) (by norm_num) le_rfl
  have hd83_m : 83 - 1 ≤ 83 ^ (2 * b.factorization 83) :=
    le_trans (Nat.sub_le 83 1) (Nat.le_self_pow (by linarith only [he83]) 83)
  by_cases hf17 : b.factorization 17 = 2
  · by_cases hf23 : b.factorization 23 = 2
    · exact close_upper (n17 := 88741) (d17 := 17 ^ 4) (n23 := 292561) (d23 := 23 ^ 4)
        (n83 := 83) (d83 := 83 - 1) (qv := 131357)
        (by norm_num) hqlo (up_exact2 (by norm_num) hf17) (up_exact2 (by norm_num) hf23) hu83_m
        (by rw [hf17]) (by rw [hf23]) hd83_m (by norm_num)
    · rcases gap_134059_134077 hqp with hle | hge
      · exact close_lower (qhi := 134059) hle (by positivity) (by positivity) (by positivity)
          (lo_17_2 hb0 h289) (lo_23_5 hb0 h529 hf23 hs_e) (lo_83_2 hb0 h83d hs_e hs3) (by norm_num)
      · exact close_upper (n17 := 88741) (d17 := 17 ^ 4) (n23 := 23) (d23 := 23 - 1)
          (n83 := 83) (d83 := 83 - 1) (qv := 134077)
          (by norm_num) hge (up_exact2 (by norm_num) hf17)
          (up_mono (p := 23) (e := b.factorization 23) (M := 23) (by norm_num) (by norm_num) le_rfl) hu83_m
          (by rw [hf17]) (le_trans (Nat.sub_le 23 1) (Nat.le_self_pow (by linarith only [he23]) 23)) hd83_m (by norm_num)
  · by_cases hf23 : b.factorization 23 = 2
    · rcases gap_144709_144719 hqp with hle | hge1
      · exact close_lower (qhi := 144709) hle (by positivity) (by positivity) (by positivity)
          (lo_17_5 hb0 h289 hf17 hs_e) (lo_23_2 hb0 h529) (lo_83_2 hb0 h83d hs_e hs3) (by norm_num)
      · rcases gap_144719_144731 hqp with hle2 | hge2
        · by_cases hf83 : b.factorization 83 = 2
          · exact close_upper (n17 := 17) (d17 := 17 - 1) (n23 := 292561) (d23 := 23 ^ 4)
              (n83 := 48037081) (d83 := 83 ^ 4) (qv := 144719)
              (by norm_num) hge1
              (up_mono (p := 17) (e := b.factorization 17) (M := 17) (by norm_num) (by norm_num) le_rfl)
              (up_exact2 (by norm_num) hf23) (up_exact2 (by norm_num) hf83)
              (le_trans (Nat.sub_le 17 1) (Nat.le_self_pow (by linarith only [he17]) 17)) (by rw [hf23]) (by rw [hf83]) (by norm_num)
          · exact close_lower (qhi := 144719) hle2 (by positivity) (by positivity) (by positivity)
              (lo_17_5 hb0 h289 hf17 hs_e) (lo_23_2 hb0 h529) (lo_83_3 hb0 h83d hf83 hs_e) (by norm_num)
        · exact close_upper (n17 := 17) (d17 := 17 - 1) (n23 := 292561) (d23 := 23 ^ 4)
            (n83 := 83) (d83 := 83 - 1) (qv := 144731)
            (by norm_num) hge2 (up_mono (p := 17) (e := b.factorization 17) (M := 17) (by norm_num) (by norm_num) le_rfl)
            (up_exact2 (by norm_num) hf23) hu83_m
            (le_trans (Nat.sub_le 17 1) (Nat.le_self_pow (by linarith only [he17]) 17)) (by rw [hf23]) hd83_m (by norm_num)
    · exact close_lower (qhi := 148021) (le_148021_of_le_148060 hqp hqhi) (by positivity) (by positivity) (by positivity)
        (lo_17_5 hb0 h289 hf17 hs_e) (lo_23_5 hb0 h529 hf23 hs_e) (lo_83_2 hb0 h83d hs_e hs3) (by norm_num)

