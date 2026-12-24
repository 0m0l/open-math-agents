import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H4`

Eliminates `¬ 17 ∣ b ∧ ¬ 19 ∣ b ∧ ¬ 23 ∣ b ∧ 29 ∣ b ∧ (31 ∣ b ∨ 43 ∣ b ∨ 47 ∣ b)` with `49 ∣ b, 121 ∣ b, 169 ∣ b`.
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

private lemma euler_bad_41 : (3 : ZMod 41) ^ ((41 - 1) / 2) ≠ 1 := by
  have : NeZero 41 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 41) ^ 2 = (9 : ZMod 41) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 41 = 9)
  have p_4 : (3 : ZMod 41) ^ 4 = (40 : ZMod 41) := by
    have hs : (3 : ZMod 41) ^ 4 = (3 : ZMod 41) ^ 2 * (3 : ZMod 41) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 41 = 40)
  have p_8 : (3 : ZMod 41) ^ 8 = (1 : ZMod 41) := by
    have hs : (3 : ZMod 41) ^ 8 = (3 : ZMod 41) ^ 4 * (3 : ZMod 41) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (40 * 40) % 41 = 1)
  have p_16 : (3 : ZMod 41) ^ 16 = (1 : ZMod 41) := by
    have hs : (3 : ZMod 41) ^ 16 = (3 : ZMod 41) ^ 8 * (3 : ZMod 41) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (1 * 1) % 41 = 1)
  have hval : (3 : ZMod 41) ^ ((41 - 1) / 2) = (40 : ZMod 41) := by
    have hexp : (41 - 1) / 2 = 4 + 16 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 41) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [p_4]
    rw [p_16]
    exact zmul_step (by norm_num : (40 * 1) % 41 = 40)
  intro h; rw [hval] at h
  change ((40 : ℕ) : ZMod 41) = ((1 : ℕ) : ZMod 41) at h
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

private lemma euler_bad_79 : (3 : ZMod 79) ^ ((79 - 1) / 2) ≠ 1 := by
  have : NeZero 79 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 79) ^ 2 = (9 : ZMod 79) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 79 = 9)
  have p_4 : (3 : ZMod 79) ^ 4 = (2 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 4 = (3 : ZMod 79) ^ 2 * (3 : ZMod 79) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 79 = 2)
  have p_8 : (3 : ZMod 79) ^ 8 = (4 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 8 = (3 : ZMod 79) ^ 4 * (3 : ZMod 79) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (2 * 2) % 79 = 4)
  have p_16 : (3 : ZMod 79) ^ 16 = (16 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 16 = (3 : ZMod 79) ^ 8 * (3 : ZMod 79) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (4 * 4) % 79 = 16)
  have p_32 : (3 : ZMod 79) ^ 32 = (19 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 32 = (3 : ZMod 79) ^ 16 * (3 : ZMod 79) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (16 * 16) % 79 = 19)
  have hval : (3 : ZMod 79) ^ ((79 - 1) / 2) = (78 : ZMod 79) := by
    have hexp : (79 - 1) / 2 = 1 + 2 + 4 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 79) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_32]
    rw [show (3 : ZMod 79) * (9 : ZMod 79) = (27 : ZMod 79) from zmul_step (by norm_num : (3 * 9) % 79 = 27)]
    rw [show (27 : ZMod 79) * (2 : ZMod 79) = (54 : ZMod 79) from zmul_step (by norm_num : (27 * 2) % 79 = 54)]
    exact zmul_step (by norm_num : (54 * 19) % 79 = 78)
  intro h; rw [hval] at h
  change ((78 : ℕ) : ZMod 79) = ((1 : ℕ) : ZMod 79) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_89 : (3 : ZMod 89) ^ ((89 - 1) / 2) ≠ 1 := by
  have : NeZero 89 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 89) ^ 2 = (9 : ZMod 89) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 89 = 9)
  have p_4 : (3 : ZMod 89) ^ 4 = (81 : ZMod 89) := by
    have hs : (3 : ZMod 89) ^ 4 = (3 : ZMod 89) ^ 2 * (3 : ZMod 89) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 89 = 81)
  have p_8 : (3 : ZMod 89) ^ 8 = (64 : ZMod 89) := by
    have hs : (3 : ZMod 89) ^ 8 = (3 : ZMod 89) ^ 4 * (3 : ZMod 89) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 89 = 64)
  have p_16 : (3 : ZMod 89) ^ 16 = (2 : ZMod 89) := by
    have hs : (3 : ZMod 89) ^ 16 = (3 : ZMod 89) ^ 8 * (3 : ZMod 89) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (64 * 64) % 89 = 2)
  have p_32 : (3 : ZMod 89) ^ 32 = (4 : ZMod 89) := by
    have hs : (3 : ZMod 89) ^ 32 = (3 : ZMod 89) ^ 16 * (3 : ZMod 89) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (2 * 2) % 89 = 4)
  have hval : (3 : ZMod 89) ^ ((89 - 1) / 2) = (88 : ZMod 89) := by
    have hexp : (89 - 1) / 2 = 4 + 8 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 89) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_4]
    rw [p_8]
    rw [p_32]
    rw [show (81 : ZMod 89) * (64 : ZMod 89) = (22 : ZMod 89) from zmul_step (by norm_num : (81 * 64) % 89 = 22)]
    exact zmul_step (by norm_num : (22 * 4) % 89 = 88)
  intro h; rw [hval] at h
  change ((88 : ℕ) : ZMod 89) = ((1 : ℕ) : ZMod 89) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_101 : (3 : ZMod 101) ^ ((101 - 1) / 2) ≠ 1 := by
  have : NeZero 101 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 101) ^ 2 = (9 : ZMod 101) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 101 = 9)
  have p_4 : (3 : ZMod 101) ^ 4 = (81 : ZMod 101) := by
    have hs : (3 : ZMod 101) ^ 4 = (3 : ZMod 101) ^ 2 * (3 : ZMod 101) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 101 = 81)
  have p_8 : (3 : ZMod 101) ^ 8 = (97 : ZMod 101) := by
    have hs : (3 : ZMod 101) ^ 8 = (3 : ZMod 101) ^ 4 * (3 : ZMod 101) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 101 = 97)
  have p_16 : (3 : ZMod 101) ^ 16 = (16 : ZMod 101) := by
    have hs : (3 : ZMod 101) ^ 16 = (3 : ZMod 101) ^ 8 * (3 : ZMod 101) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (97 * 97) % 101 = 16)
  have p_32 : (3 : ZMod 101) ^ 32 = (54 : ZMod 101) := by
    have hs : (3 : ZMod 101) ^ 32 = (3 : ZMod 101) ^ 16 * (3 : ZMod 101) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (16 * 16) % 101 = 54)
  have hval : (3 : ZMod 101) ^ ((101 - 1) / 2) = (100 : ZMod 101) := by
    have hexp : (101 - 1) / 2 = 2 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 101) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_16]
    rw [p_32]
    rw [show (9 : ZMod 101) * (16 : ZMod 101) = (43 : ZMod 101) from zmul_step (by norm_num : (9 * 16) % 101 = 43)]
    exact zmul_step (by norm_num : (43 * 54) % 101 = 100)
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
    have hs : (3 : ZMod 113) ^ 4 = (3 : ZMod 113) ^ 2 * (3 : ZMod 113) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 113 = 81)
  have p_8 : (3 : ZMod 113) ^ 8 = (7 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 8 = (3 : ZMod 113) ^ 4 * (3 : ZMod 113) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 113 = 7)
  have p_16 : (3 : ZMod 113) ^ 16 = (49 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 16 = (3 : ZMod 113) ^ 8 * (3 : ZMod 113) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (7 * 7) % 113 = 49)
  have p_32 : (3 : ZMod 113) ^ 32 = (28 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 32 = (3 : ZMod 113) ^ 16 * (3 : ZMod 113) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (49 * 49) % 113 = 28)
  have hval : (3 : ZMod 113) ^ ((113 - 1) / 2) = (112 : ZMod 113) := by
    have hexp : (113 - 1) / 2 = 8 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 113) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [show (7 : ZMod 113) * (49 : ZMod 113) = (4 : ZMod 113) from zmul_step (by norm_num : (7 * 49) % 113 = 4)]
    exact zmul_step (by norm_num : (4 * 28) % 113 = 112)
  intro h; rw [hval] at h
  change ((112 : ℕ) : ZMod 113) = ((1 : ℕ) : ZMod 113) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_127 : (3 : ZMod 127) ^ ((127 - 1) / 2) ≠ 1 := by
  have : NeZero 127 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 127) ^ 2 = (9 : ZMod 127) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 127 = 9)
  have p_4 : (3 : ZMod 127) ^ 4 = (81 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 4 = (3 : ZMod 127) ^ 2 * (3 : ZMod 127) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 127 = 81)
  have p_8 : (3 : ZMod 127) ^ 8 = (84 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 8 = (3 : ZMod 127) ^ 4 * (3 : ZMod 127) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 127 = 84)
  have p_16 : (3 : ZMod 127) ^ 16 = (71 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 16 = (3 : ZMod 127) ^ 8 * (3 : ZMod 127) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (84 * 84) % 127 = 71)
  have p_32 : (3 : ZMod 127) ^ 32 = (88 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 32 = (3 : ZMod 127) ^ 16 * (3 : ZMod 127) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (71 * 71) % 127 = 88)
  have hval : (3 : ZMod 127) ^ ((127 - 1) / 2) = (126 : ZMod 127) := by
    have hexp : (127 - 1) / 2 = 1 + 2 + 4 + 8 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 127) ^ k) hexp
    rw [hp]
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
    rw [p_32]
    rw [show (3 : ZMod 127) * (9 : ZMod 127) = (27 : ZMod 127) from zmul_step (by norm_num : (3 * 9) % 127 = 27)]
    rw [show (27 : ZMod 127) * (81 : ZMod 127) = (28 : ZMod 127) from zmul_step (by norm_num : (27 * 81) % 127 = 28)]
    rw [show (28 : ZMod 127) * (84 : ZMod 127) = (66 : ZMod 127) from zmul_step (by norm_num : (28 * 84) % 127 = 66)]
    rw [show (66 : ZMod 127) * (71 : ZMod 127) = (114 : ZMod 127) from zmul_step (by norm_num : (66 * 71) % 127 = 114)]
    exact zmul_step (by norm_num : (114 * 88) % 127 = 126)
  intro h; rw [hval] at h
  change ((126 : ℕ) : ZMod 127) = ((1 : ℕ) : ZMod 127) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_197 : (3 : ZMod 197) ^ ((197 - 1) / 2) ≠ 1 := by
  have : NeZero 197 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 197) ^ 2 = (9 : ZMod 197) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 197 = 9)
  have p_4 : (3 : ZMod 197) ^ 4 = (81 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 4 = (3 : ZMod 197) ^ 2 * (3 : ZMod 197) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 197 = 81)
  have p_8 : (3 : ZMod 197) ^ 8 = (60 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 8 = (3 : ZMod 197) ^ 4 * (3 : ZMod 197) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 197 = 60)
  have p_16 : (3 : ZMod 197) ^ 16 = (54 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 16 = (3 : ZMod 197) ^ 8 * (3 : ZMod 197) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (60 * 60) % 197 = 54)
  have p_32 : (3 : ZMod 197) ^ 32 = (158 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 32 = (3 : ZMod 197) ^ 16 * (3 : ZMod 197) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (54 * 54) % 197 = 158)
  have p_64 : (3 : ZMod 197) ^ 64 = (142 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 64 = (3 : ZMod 197) ^ 32 * (3 : ZMod 197) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (158 * 158) % 197 = 142)
  have hval : (3 : ZMod 197) ^ ((197 - 1) / 2) = (196 : ZMod 197) := by
    have hexp : (197 - 1) / 2 = 2 + 32 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 197) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_32]
    rw [p_64]
    rw [show (9 : ZMod 197) * (158 : ZMod 197) = (43 : ZMod 197) from zmul_step (by norm_num : (9 * 158) % 197 = 43)]
    exact zmul_step (by norm_num : (43 * 142) % 197 = 196)
  intro h; rw [hval] at h
  change ((196 : ℕ) : ZMod 197) = ((1 : ℕ) : ZMod 197) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_199 : (3 : ZMod 199) ^ ((199 - 1) / 2) ≠ 1 := by
  have : NeZero 199 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 199) ^ 2 = (9 : ZMod 199) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 199 = 9)
  have p_4 : (3 : ZMod 199) ^ 4 = (81 : ZMod 199) := by
    have hs : (3 : ZMod 199) ^ 4 = (3 : ZMod 199) ^ 2 * (3 : ZMod 199) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 199 = 81)
  have p_8 : (3 : ZMod 199) ^ 8 = (193 : ZMod 199) := by
    have hs : (3 : ZMod 199) ^ 8 = (3 : ZMod 199) ^ 4 * (3 : ZMod 199) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 199 = 193)
  have p_16 : (3 : ZMod 199) ^ 16 = (36 : ZMod 199) := by
    have hs : (3 : ZMod 199) ^ 16 = (3 : ZMod 199) ^ 8 * (3 : ZMod 199) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (193 * 193) % 199 = 36)
  have p_32 : (3 : ZMod 199) ^ 32 = (102 : ZMod 199) := by
    have hs : (3 : ZMod 199) ^ 32 = (3 : ZMod 199) ^ 16 * (3 : ZMod 199) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (36 * 36) % 199 = 102)
  have p_64 : (3 : ZMod 199) ^ 64 = (56 : ZMod 199) := by
    have hs : (3 : ZMod 199) ^ 64 = (3 : ZMod 199) ^ 32 * (3 : ZMod 199) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (102 * 102) % 199 = 56)
  have hval : (3 : ZMod 199) ^ ((199 - 1) / 2) = (198 : ZMod 199) := by
    have hexp : (199 - 1) / 2 = 1 + 2 + 32 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 199) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_32]
    rw [p_64]
    rw [show (3 : ZMod 199) * (9 : ZMod 199) = (27 : ZMod 199) from zmul_step (by norm_num : (3 * 9) % 199 = 27)]
    rw [show (27 : ZMod 199) * (102 : ZMod 199) = (167 : ZMod 199) from zmul_step (by norm_num : (27 * 102) % 199 = 167)]
    exact zmul_step (by norm_num : (167 * 56) % 199 = 198)
  intro h; rw [hval] at h
  change ((198 : ℕ) : ZMod 199) = ((1 : ℕ) : ZMod 199) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_211 : (3 : ZMod 211) ^ ((211 - 1) / 2) ≠ 1 := by
  have : NeZero 211 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 211) ^ 2 = (9 : ZMod 211) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 211 = 9)
  have p_4 : (3 : ZMod 211) ^ 4 = (81 : ZMod 211) := by
    have hs : (3 : ZMod 211) ^ 4 = (3 : ZMod 211) ^ 2 * (3 : ZMod 211) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 211 = 81)
  have p_8 : (3 : ZMod 211) ^ 8 = (20 : ZMod 211) := by
    have hs : (3 : ZMod 211) ^ 8 = (3 : ZMod 211) ^ 4 * (3 : ZMod 211) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 211 = 20)
  have p_16 : (3 : ZMod 211) ^ 16 = (189 : ZMod 211) := by
    have hs : (3 : ZMod 211) ^ 16 = (3 : ZMod 211) ^ 8 * (3 : ZMod 211) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (20 * 20) % 211 = 189)
  have p_32 : (3 : ZMod 211) ^ 32 = (62 : ZMod 211) := by
    have hs : (3 : ZMod 211) ^ 32 = (3 : ZMod 211) ^ 16 * (3 : ZMod 211) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (189 * 189) % 211 = 62)
  have p_64 : (3 : ZMod 211) ^ 64 = (46 : ZMod 211) := by
    have hs : (3 : ZMod 211) ^ 64 = (3 : ZMod 211) ^ 32 * (3 : ZMod 211) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (62 * 62) % 211 = 46)
  have hval : (3 : ZMod 211) ^ ((211 - 1) / 2) = (210 : ZMod 211) := by
    have hexp : (211 - 1) / 2 = 1 + 8 + 32 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 211) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_8]
    rw [p_32]
    rw [p_64]
    rw [show (3 : ZMod 211) * (20 : ZMod 211) = (60 : ZMod 211) from zmul_step (by norm_num : (3 * 20) % 211 = 60)]
    rw [show (60 : ZMod 211) * (62 : ZMod 211) = (133 : ZMod 211) from zmul_step (by norm_num : (60 * 62) % 211 = 133)]
    exact zmul_step (by norm_num : (133 * 46) % 211 = 210)
  intro h; rw [hval] at h
  change ((210 : ℕ) : ZMod 211) = ((1 : ℕ) : ZMod 211) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_487 : (3 : ZMod 487) ^ ((487 - 1) / 2) ≠ 1 := by
  have : NeZero 487 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 487) ^ 2 = (9 : ZMod 487) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 487 = 9)
  have p_4 : (3 : ZMod 487) ^ 4 = (81 : ZMod 487) := by
    have hs : (3 : ZMod 487) ^ 4 = (3 : ZMod 487) ^ 2 * (3 : ZMod 487) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 487 = 81)
  have p_8 : (3 : ZMod 487) ^ 8 = (230 : ZMod 487) := by
    have hs : (3 : ZMod 487) ^ 8 = (3 : ZMod 487) ^ 4 * (3 : ZMod 487) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 487 = 230)
  have p_16 : (3 : ZMod 487) ^ 16 = (304 : ZMod 487) := by
    have hs : (3 : ZMod 487) ^ 16 = (3 : ZMod 487) ^ 8 * (3 : ZMod 487) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (230 * 230) % 487 = 304)
  have p_32 : (3 : ZMod 487) ^ 32 = (373 : ZMod 487) := by
    have hs : (3 : ZMod 487) ^ 32 = (3 : ZMod 487) ^ 16 * (3 : ZMod 487) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (304 * 304) % 487 = 373)
  have p_64 : (3 : ZMod 487) ^ 64 = (334 : ZMod 487) := by
    have hs : (3 : ZMod 487) ^ 64 = (3 : ZMod 487) ^ 32 * (3 : ZMod 487) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (373 * 373) % 487 = 334)
  have p_128 : (3 : ZMod 487) ^ 128 = (33 : ZMod 487) := by
    have hs : (3 : ZMod 487) ^ 128 = (3 : ZMod 487) ^ 64 * (3 : ZMod 487) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (334 * 334) % 487 = 33)
  have hval : (3 : ZMod 487) ^ ((487 - 1) / 2) = (486 : ZMod 487) := by
    have hexp : (487 - 1) / 2 = 1 + 2 + 16 + 32 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 487) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_16]
    rw [p_32]
    rw [p_64]
    rw [p_128]
    rw [show (3 : ZMod 487) * (9 : ZMod 487) = (27 : ZMod 487) from zmul_step (by norm_num : (3 * 9) % 487 = 27)]
    rw [show (27 : ZMod 487) * (304 : ZMod 487) = (416 : ZMod 487) from zmul_step (by norm_num : (27 * 304) % 487 = 416)]
    rw [show (416 : ZMod 487) * (373 : ZMod 487) = (302 : ZMod 487) from zmul_step (by norm_num : (416 * 373) % 487 = 302)]
    rw [show (302 : ZMod 487) * (334 : ZMod 487) = (59 : ZMod 487) from zmul_step (by norm_num : (302 * 334) % 487 = 59)]
    exact zmul_step (by norm_num : (59 * 33) % 487 = 486)
  intro h; rw [hval] at h
  change ((486 : ℕ) : ZMod 487) = ((1 : ℕ) : ZMod 487) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_691 : (3 : ZMod 691) ^ ((691 - 1) / 2) ≠ 1 := by
  have : NeZero 691 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 691) ^ 2 = (9 : ZMod 691) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 691 = 9)
  have p_4 : (3 : ZMod 691) ^ 4 = (81 : ZMod 691) := by
    have hs : (3 : ZMod 691) ^ 4 = (3 : ZMod 691) ^ 2 * (3 : ZMod 691) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 691 = 81)
  have p_8 : (3 : ZMod 691) ^ 8 = (342 : ZMod 691) := by
    have hs : (3 : ZMod 691) ^ 8 = (3 : ZMod 691) ^ 4 * (3 : ZMod 691) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 691 = 342)
  have p_16 : (3 : ZMod 691) ^ 16 = (185 : ZMod 691) := by
    have hs : (3 : ZMod 691) ^ 16 = (3 : ZMod 691) ^ 8 * (3 : ZMod 691) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (342 * 342) % 691 = 185)
  have p_32 : (3 : ZMod 691) ^ 32 = (366 : ZMod 691) := by
    have hs : (3 : ZMod 691) ^ 32 = (3 : ZMod 691) ^ 16 * (3 : ZMod 691) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (185 * 185) % 691 = 366)
  have p_64 : (3 : ZMod 691) ^ 64 = (593 : ZMod 691) := by
    have hs : (3 : ZMod 691) ^ 64 = (3 : ZMod 691) ^ 32 * (3 : ZMod 691) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (366 * 366) % 691 = 593)
  have p_128 : (3 : ZMod 691) ^ 128 = (621 : ZMod 691) := by
    have hs : (3 : ZMod 691) ^ 128 = (3 : ZMod 691) ^ 64 * (3 : ZMod 691) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (593 * 593) % 691 = 621)
  have p_256 : (3 : ZMod 691) ^ 256 = (63 : ZMod 691) := by
    have hs : (3 : ZMod 691) ^ 256 = (3 : ZMod 691) ^ 128 * (3 : ZMod 691) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (621 * 621) % 691 = 63)
  have hval : (3 : ZMod 691) ^ ((691 - 1) / 2) = (690 : ZMod 691) := by
    have hexp : (691 - 1) / 2 = 1 + 8 + 16 + 64 + 256 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 691) ^ k) hexp
    rw [hp]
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
    exact zmul_step (by norm_num : (340 * 63) % 691 = 690)
  intro h; rw [hval] at h
  change ((690 : ℕ) : ZMod 691) = ((1 : ℕ) : ZMod 691) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_727 : (3 : ZMod 727) ^ ((727 - 1) / 2) ≠ 1 := by
  have : NeZero 727 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 727) ^ 2 = (9 : ZMod 727) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 727 = 9)
  have p_4 : (3 : ZMod 727) ^ 4 = (81 : ZMod 727) := by
    have hs : (3 : ZMod 727) ^ 4 = (3 : ZMod 727) ^ 2 * (3 : ZMod 727) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 727 = 81)
  have p_8 : (3 : ZMod 727) ^ 8 = (18 : ZMod 727) := by
    have hs : (3 : ZMod 727) ^ 8 = (3 : ZMod 727) ^ 4 * (3 : ZMod 727) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 727 = 18)
  have p_16 : (3 : ZMod 727) ^ 16 = (324 : ZMod 727) := by
    have hs : (3 : ZMod 727) ^ 16 = (3 : ZMod 727) ^ 8 * (3 : ZMod 727) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (18 * 18) % 727 = 324)
  have p_32 : (3 : ZMod 727) ^ 32 = (288 : ZMod 727) := by
    have hs : (3 : ZMod 727) ^ 32 = (3 : ZMod 727) ^ 16 * (3 : ZMod 727) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (324 * 324) % 727 = 288)
  have p_64 : (3 : ZMod 727) ^ 64 = (66 : ZMod 727) := by
    have hs : (3 : ZMod 727) ^ 64 = (3 : ZMod 727) ^ 32 * (3 : ZMod 727) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (288 * 288) % 727 = 66)
  have p_128 : (3 : ZMod 727) ^ 128 = (721 : ZMod 727) := by
    have hs : (3 : ZMod 727) ^ 128 = (3 : ZMod 727) ^ 64 * (3 : ZMod 727) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (66 * 66) % 727 = 721)
  have p_256 : (3 : ZMod 727) ^ 256 = (36 : ZMod 727) := by
    have hs : (3 : ZMod 727) ^ 256 = (3 : ZMod 727) ^ 128 * (3 : ZMod 727) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (721 * 721) % 727 = 36)
  have hval : (3 : ZMod 727) ^ ((727 - 1) / 2) = (726 : ZMod 727) := by
    have hexp : (727 - 1) / 2 = 1 + 2 + 8 + 32 + 64 + 256 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 727) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_8]
    rw [p_32]
    rw [p_64]
    rw [p_256]
    rw [show (3 : ZMod 727) * (9 : ZMod 727) = (27 : ZMod 727) from zmul_step (by norm_num : (3 * 9) % 727 = 27)]
    rw [show (27 : ZMod 727) * (18 : ZMod 727) = (486 : ZMod 727) from zmul_step (by norm_num : (27 * 18) % 727 = 486)]
    rw [show (486 : ZMod 727) * (288 : ZMod 727) = (384 : ZMod 727) from zmul_step (by norm_num : (486 * 288) % 727 = 384)]
    rw [show (384 : ZMod 727) * (66 : ZMod 727) = (626 : ZMod 727) from zmul_step (by norm_num : (384 * 66) % 727 = 626)]
    exact zmul_step (by norm_num : (626 * 36) % 727 = 726)
  intro h; rw [hval] at h
  change ((726 : ℕ) : ZMod 727) = ((1 : ℕ) : ZMod 727) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_761 : (3 : ZMod 761) ^ ((761 - 1) / 2) ≠ 1 := by
  have : NeZero 761 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 761) ^ 2 = (9 : ZMod 761) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 761 = 9)
  have p_4 : (3 : ZMod 761) ^ 4 = (81 : ZMod 761) := by
    have hs : (3 : ZMod 761) ^ 4 = (3 : ZMod 761) ^ 2 * (3 : ZMod 761) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 761 = 81)
  have p_8 : (3 : ZMod 761) ^ 8 = (473 : ZMod 761) := by
    have hs : (3 : ZMod 761) ^ 8 = (3 : ZMod 761) ^ 4 * (3 : ZMod 761) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 761 = 473)
  have p_16 : (3 : ZMod 761) ^ 16 = (756 : ZMod 761) := by
    have hs : (3 : ZMod 761) ^ 16 = (3 : ZMod 761) ^ 8 * (3 : ZMod 761) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (473 * 473) % 761 = 756)
  have p_32 : (3 : ZMod 761) ^ 32 = (25 : ZMod 761) := by
    have hs : (3 : ZMod 761) ^ 32 = (3 : ZMod 761) ^ 16 * (3 : ZMod 761) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (756 * 756) % 761 = 25)
  have p_64 : (3 : ZMod 761) ^ 64 = (625 : ZMod 761) := by
    have hs : (3 : ZMod 761) ^ 64 = (3 : ZMod 761) ^ 32 * (3 : ZMod 761) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (25 * 25) % 761 = 625)
  have p_128 : (3 : ZMod 761) ^ 128 = (232 : ZMod 761) := by
    have hs : (3 : ZMod 761) ^ 128 = (3 : ZMod 761) ^ 64 * (3 : ZMod 761) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (625 * 625) % 761 = 232)
  have p_256 : (3 : ZMod 761) ^ 256 = (554 : ZMod 761) := by
    have hs : (3 : ZMod 761) ^ 256 = (3 : ZMod 761) ^ 128 * (3 : ZMod 761) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (232 * 232) % 761 = 554)
  have hval : (3 : ZMod 761) ^ ((761 - 1) / 2) = (760 : ZMod 761) := by
    have hexp : (761 - 1) / 2 = 4 + 8 + 16 + 32 + 64 + 256 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 761) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_4]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [p_64]
    rw [p_256]
    rw [show (81 : ZMod 761) * (473 : ZMod 761) = (263 : ZMod 761) from zmul_step (by norm_num : (81 * 473) % 761 = 263)]
    rw [show (263 : ZMod 761) * (756 : ZMod 761) = (207 : ZMod 761) from zmul_step (by norm_num : (263 * 756) % 761 = 207)]
    rw [show (207 : ZMod 761) * (25 : ZMod 761) = (609 : ZMod 761) from zmul_step (by norm_num : (207 * 25) % 761 = 609)]
    rw [show (609 : ZMod 761) * (625 : ZMod 761) = (125 : ZMod 761) from zmul_step (by norm_num : (609 * 625) % 761 = 125)]
    exact zmul_step (by norm_num : (125 * 554) % 761 = 760)
  intro h; rw [hval] at h
  change ((760 : ℕ) : ZMod 761) = ((1 : ℕ) : ZMod 761) at h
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

private lemma euler_bad_991 : (3 : ZMod 991) ^ ((991 - 1) / 2) ≠ 1 := by
  have : NeZero 991 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 991) ^ 2 = (9 : ZMod 991) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 991 = 9)
  have p_4 : (3 : ZMod 991) ^ 4 = (81 : ZMod 991) := by
    have hs : (3 : ZMod 991) ^ 4 = (3 : ZMod 991) ^ 2 * (3 : ZMod 991) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 991 = 81)
  have p_8 : (3 : ZMod 991) ^ 8 = (615 : ZMod 991) := by
    have hs : (3 : ZMod 991) ^ 8 = (3 : ZMod 991) ^ 4 * (3 : ZMod 991) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 991 = 615)
  have p_16 : (3 : ZMod 991) ^ 16 = (654 : ZMod 991) := by
    have hs : (3 : ZMod 991) ^ 16 = (3 : ZMod 991) ^ 8 * (3 : ZMod 991) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (615 * 615) % 991 = 654)
  have p_32 : (3 : ZMod 991) ^ 32 = (595 : ZMod 991) := by
    have hs : (3 : ZMod 991) ^ 32 = (3 : ZMod 991) ^ 16 * (3 : ZMod 991) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (654 * 654) % 991 = 595)
  have p_64 : (3 : ZMod 991) ^ 64 = (238 : ZMod 991) := by
    have hs : (3 : ZMod 991) ^ 64 = (3 : ZMod 991) ^ 32 * (3 : ZMod 991) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (595 * 595) % 991 = 238)
  have p_128 : (3 : ZMod 991) ^ 128 = (157 : ZMod 991) := by
    have hs : (3 : ZMod 991) ^ 128 = (3 : ZMod 991) ^ 64 * (3 : ZMod 991) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (238 * 238) % 991 = 157)
  have p_256 : (3 : ZMod 991) ^ 256 = (865 : ZMod 991) := by
    have hs : (3 : ZMod 991) ^ 256 = (3 : ZMod 991) ^ 128 * (3 : ZMod 991) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (157 * 157) % 991 = 865)
  have hval : (3 : ZMod 991) ^ ((991 - 1) / 2) = (990 : ZMod 991) := by
    have hexp : (991 - 1) / 2 = 1 + 2 + 4 + 8 + 32 + 64 + 128 + 256 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 991) ^ k) hexp
    rw [hp]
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
    exact zmul_step (by norm_num : (700 * 865) % 991 = 990)
  intro h; rw [hval] at h
  change ((990 : ℕ) : ZMod 991) = ((1 : ℕ) : ZMod 991) at h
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

private lemma euler_bad_2069 : (3 : ZMod 2069) ^ ((2069 - 1) / 2) ≠ 1 := by
  have : NeZero 2069 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 2069) ^ 2 = (9 : ZMod 2069) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 2069 = 9)
  have p_4 : (3 : ZMod 2069) ^ 4 = (81 : ZMod 2069) := by
    have hs : (3 : ZMod 2069) ^ 4 = (3 : ZMod 2069) ^ 2 * (3 : ZMod 2069) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 2069 = 81)
  have p_8 : (3 : ZMod 2069) ^ 8 = (354 : ZMod 2069) := by
    have hs : (3 : ZMod 2069) ^ 8 = (3 : ZMod 2069) ^ 4 * (3 : ZMod 2069) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 2069 = 354)
  have p_16 : (3 : ZMod 2069) ^ 16 = (1176 : ZMod 2069) := by
    have hs : (3 : ZMod 2069) ^ 16 = (3 : ZMod 2069) ^ 8 * (3 : ZMod 2069) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (354 * 354) % 2069 = 1176)
  have p_32 : (3 : ZMod 2069) ^ 32 = (884 : ZMod 2069) := by
    have hs : (3 : ZMod 2069) ^ 32 = (3 : ZMod 2069) ^ 16 * (3 : ZMod 2069) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (1176 * 1176) % 2069 = 884)
  have p_64 : (3 : ZMod 2069) ^ 64 = (1443 : ZMod 2069) := by
    have hs : (3 : ZMod 2069) ^ 64 = (3 : ZMod 2069) ^ 32 * (3 : ZMod 2069) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (884 * 884) % 2069 = 1443)
  have p_128 : (3 : ZMod 2069) ^ 128 = (835 : ZMod 2069) := by
    have hs : (3 : ZMod 2069) ^ 128 = (3 : ZMod 2069) ^ 64 * (3 : ZMod 2069) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (1443 * 1443) % 2069 = 835)
  have p_256 : (3 : ZMod 2069) ^ 256 = (2041 : ZMod 2069) := by
    have hs : (3 : ZMod 2069) ^ 256 = (3 : ZMod 2069) ^ 128 * (3 : ZMod 2069) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (835 * 835) % 2069 = 2041)
  have p_512 : (3 : ZMod 2069) ^ 512 = (784 : ZMod 2069) := by
    have hs : (3 : ZMod 2069) ^ 512 = (3 : ZMod 2069) ^ 256 * (3 : ZMod 2069) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (2041 * 2041) % 2069 = 784)
  have p_1024 : (3 : ZMod 2069) ^ 1024 = (163 : ZMod 2069) := by
    have hs : (3 : ZMod 2069) ^ 1024 = (3 : ZMod 2069) ^ 512 * (3 : ZMod 2069) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (784 * 784) % 2069 = 163)
  have hval : (3 : ZMod 2069) ^ ((2069 - 1) / 2) = (2068 : ZMod 2069) := by
    have hexp : (2069 - 1) / 2 = 2 + 8 + 1024 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 2069) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_8]
    rw [p_1024]
    rw [show (9 : ZMod 2069) * (354 : ZMod 2069) = (1117 : ZMod 2069) from zmul_step (by norm_num : (9 * 354) % 2069 = 1117)]
    exact zmul_step (by norm_num : (1117 * 163) % 2069 = 2068)
  intro h; rw [hval] at h
  change ((2068 : ℕ) : ZMod 2069) = ((1 : ℕ) : ZMod 2069) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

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

private lemma euler_bad_6449 : (3 : ZMod 6449) ^ ((6449 - 1) / 2) ≠ 1 := by
  have : NeZero 6449 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 6449) ^ 2 = (9 : ZMod 6449) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 6449 = 9)
  have p_4 : (3 : ZMod 6449) ^ 4 = (81 : ZMod 6449) := by
    have hs : (3 : ZMod 6449) ^ 4 = (3 : ZMod 6449) ^ 2 * (3 : ZMod 6449) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 6449 = 81)
  have p_8 : (3 : ZMod 6449) ^ 8 = (112 : ZMod 6449) := by
    have hs : (3 : ZMod 6449) ^ 8 = (3 : ZMod 6449) ^ 4 * (3 : ZMod 6449) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 6449 = 112)
  have p_16 : (3 : ZMod 6449) ^ 16 = (6095 : ZMod 6449) := by
    have hs : (3 : ZMod 6449) ^ 16 = (3 : ZMod 6449) ^ 8 * (3 : ZMod 6449) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (112 * 112) % 6449 = 6095)
  have p_32 : (3 : ZMod 6449) ^ 32 = (2785 : ZMod 6449) := by
    have hs : (3 : ZMod 6449) ^ 32 = (3 : ZMod 6449) ^ 16 * (3 : ZMod 6449) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (6095 * 6095) % 6449 = 2785)
  have p_64 : (3 : ZMod 6449) ^ 64 = (4527 : ZMod 6449) := by
    have hs : (3 : ZMod 6449) ^ 64 = (3 : ZMod 6449) ^ 32 * (3 : ZMod 6449) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (2785 * 2785) % 6449 = 4527)
  have p_128 : (3 : ZMod 6449) ^ 128 = (5256 : ZMod 6449) := by
    have hs : (3 : ZMod 6449) ^ 128 = (3 : ZMod 6449) ^ 64 * (3 : ZMod 6449) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (4527 * 4527) % 6449 = 5256)
  have p_256 : (3 : ZMod 6449) ^ 256 = (4469 : ZMod 6449) := by
    have hs : (3 : ZMod 6449) ^ 256 = (3 : ZMod 6449) ^ 128 * (3 : ZMod 6449) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (5256 * 5256) % 6449 = 4469)
  have p_512 : (3 : ZMod 6449) ^ 512 = (5857 : ZMod 6449) := by
    have hs : (3 : ZMod 6449) ^ 512 = (3 : ZMod 6449) ^ 256 * (3 : ZMod 6449) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (4469 * 4469) % 6449 = 5857)
  have p_1024 : (3 : ZMod 6449) ^ 1024 = (2218 : ZMod 6449) := by
    have hs : (3 : ZMod 6449) ^ 1024 = (3 : ZMod 6449) ^ 512 * (3 : ZMod 6449) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (5857 * 5857) % 6449 = 2218)
  have p_2048 : (3 : ZMod 6449) ^ 2048 = (5386 : ZMod 6449) := by
    have hs : (3 : ZMod 6449) ^ 2048 = (3 : ZMod 6449) ^ 1024 * (3 : ZMod 6449) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (2218 * 2218) % 6449 = 5386)
  have hval : (3 : ZMod 6449) ^ ((6449 - 1) / 2) = (6448 : ZMod 6449) := by
    have hexp : (6449 - 1) / 2 = 8 + 16 + 128 + 1024 + 2048 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 6449) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_8]
    rw [p_16]
    rw [p_128]
    rw [p_1024]
    rw [p_2048]
    rw [show (112 : ZMod 6449) * (6095 : ZMod 6449) = (5495 : ZMod 6449) from zmul_step (by norm_num : (112 * 6095) % 6449 = 5495)]
    rw [show (5495 : ZMod 6449) * (5256 : ZMod 6449) = (3098 : ZMod 6449) from zmul_step (by norm_num : (5495 * 5256) % 6449 = 3098)]
    rw [show (3098 : ZMod 6449) * (2218 : ZMod 6449) = (3179 : ZMod 6449) from zmul_step (by norm_num : (3098 * 2218) % 6449 = 3179)]
    exact zmul_step (by norm_num : (3179 * 5386) % 6449 = 6448)
  intro h; rw [hval] at h
  change ((6448 : ℕ) : ZMod 6449) = ((1 : ℕ) : ZMod 6449) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_8011 : (3 : ZMod 8011) ^ ((8011 - 1) / 2) ≠ 1 := by
  have : NeZero 8011 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 8011) ^ 2 = (9 : ZMod 8011) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 8011 = 9)
  have p_4 : (3 : ZMod 8011) ^ 4 = (81 : ZMod 8011) := by
    have hs : (3 : ZMod 8011) ^ 4 = (3 : ZMod 8011) ^ 2 * (3 : ZMod 8011) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 8011 = 81)
  have p_8 : (3 : ZMod 8011) ^ 8 = (6561 : ZMod 8011) := by
    have hs : (3 : ZMod 8011) ^ 8 = (3 : ZMod 8011) ^ 4 * (3 : ZMod 8011) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 8011 = 6561)
  have p_16 : (3 : ZMod 8011) ^ 16 = (3618 : ZMod 8011) := by
    have hs : (3 : ZMod 8011) ^ 16 = (3 : ZMod 8011) ^ 8 * (3 : ZMod 8011) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 8011 = 3618)
  have p_32 : (3 : ZMod 8011) ^ 32 = (7961 : ZMod 8011) := by
    have hs : (3 : ZMod 8011) ^ 32 = (3 : ZMod 8011) ^ 16 * (3 : ZMod 8011) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (3618 * 3618) % 8011 = 7961)
  have p_64 : (3 : ZMod 8011) ^ 64 = (2500 : ZMod 8011) := by
    have hs : (3 : ZMod 8011) ^ 64 = (3 : ZMod 8011) ^ 32 * (3 : ZMod 8011) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (7961 * 7961) % 8011 = 2500)
  have p_128 : (3 : ZMod 8011) ^ 128 = (1420 : ZMod 8011) := by
    have hs : (3 : ZMod 8011) ^ 128 = (3 : ZMod 8011) ^ 64 * (3 : ZMod 8011) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (2500 * 2500) % 8011 = 1420)
  have p_256 : (3 : ZMod 8011) ^ 256 = (5639 : ZMod 8011) := by
    have hs : (3 : ZMod 8011) ^ 256 = (3 : ZMod 8011) ^ 128 * (3 : ZMod 8011) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (1420 * 1420) % 8011 = 5639)
  have p_512 : (3 : ZMod 8011) ^ 512 = (2662 : ZMod 8011) := by
    have hs : (3 : ZMod 8011) ^ 512 = (3 : ZMod 8011) ^ 256 * (3 : ZMod 8011) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (5639 * 5639) % 8011 = 2662)
  have p_1024 : (3 : ZMod 8011) ^ 1024 = (4520 : ZMod 8011) := by
    have hs : (3 : ZMod 8011) ^ 1024 = (3 : ZMod 8011) ^ 512 * (3 : ZMod 8011) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (2662 * 2662) % 8011 = 4520)
  have p_2048 : (3 : ZMod 8011) ^ 2048 = (2350 : ZMod 8011) := by
    have hs : (3 : ZMod 8011) ^ 2048 = (3 : ZMod 8011) ^ 1024 * (3 : ZMod 8011) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (4520 * 4520) % 8011 = 2350)
  have hval : (3 : ZMod 8011) ^ ((8011 - 1) / 2) = (8010 : ZMod 8011) := by
    have hexp : (8011 - 1) / 2 = 1 + 4 + 32 + 128 + 256 + 512 + 1024 + 2048 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 8011) ^ k) hexp
    rw [hp]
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
    exact zmul_step (by norm_num : (992 * 2350) % 8011 = 8010)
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
    have hs : (3 : ZMod 8933) ^ 4 = (3 : ZMod 8933) ^ 2 * (3 : ZMod 8933) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 8933 = 81)
  have p_8 : (3 : ZMod 8933) ^ 8 = (6561 : ZMod 8933) := by
    have hs : (3 : ZMod 8933) ^ 8 = (3 : ZMod 8933) ^ 4 * (3 : ZMod 8933) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 8933 = 6561)
  have p_16 : (3 : ZMod 8933) ^ 16 = (7527 : ZMod 8933) := by
    have hs : (3 : ZMod 8933) ^ 16 = (3 : ZMod 8933) ^ 8 * (3 : ZMod 8933) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 8933 = 7527)
  have p_32 : (3 : ZMod 8933) ^ 32 = (2643 : ZMod 8933) := by
    have hs : (3 : ZMod 8933) ^ 32 = (3 : ZMod 8933) ^ 16 * (3 : ZMod 8933) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (7527 * 7527) % 8933 = 2643)
  have p_64 : (3 : ZMod 8933) ^ 64 = (8776 : ZMod 8933) := by
    have hs : (3 : ZMod 8933) ^ 64 = (3 : ZMod 8933) ^ 32 * (3 : ZMod 8933) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (2643 * 2643) % 8933 = 8776)
  have p_128 : (3 : ZMod 8933) ^ 128 = (6783 : ZMod 8933) := by
    have hs : (3 : ZMod 8933) ^ 128 = (3 : ZMod 8933) ^ 64 * (3 : ZMod 8933) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (8776 * 8776) % 8933 = 6783)
  have p_256 : (3 : ZMod 8933) ^ 256 = (4139 : ZMod 8933) := by
    have hs : (3 : ZMod 8933) ^ 256 = (3 : ZMod 8933) ^ 128 * (3 : ZMod 8933) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (6783 * 6783) % 8933 = 4139)
  have p_512 : (3 : ZMod 8933) ^ 512 = (6760 : ZMod 8933) := by
    have hs : (3 : ZMod 8933) ^ 512 = (3 : ZMod 8933) ^ 256 * (3 : ZMod 8933) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (4139 * 4139) % 8933 = 6760)
  have p_1024 : (3 : ZMod 8933) ^ 1024 = (5305 : ZMod 8933) := by
    have hs : (3 : ZMod 8933) ^ 1024 = (3 : ZMod 8933) ^ 512 * (3 : ZMod 8933) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (6760 * 6760) % 8933 = 5305)
  have p_2048 : (3 : ZMod 8933) ^ 2048 = (4075 : ZMod 8933) := by
    have hs : (3 : ZMod 8933) ^ 2048 = (3 : ZMod 8933) ^ 1024 * (3 : ZMod 8933) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (5305 * 5305) % 8933 = 4075)
  have p_4096 : (3 : ZMod 8933) ^ 4096 = (8111 : ZMod 8933) := by
    have hs : (3 : ZMod 8933) ^ 4096 = (3 : ZMod 8933) ^ 2048 * (3 : ZMod 8933) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (4075 * 4075) % 8933 = 8111)
  have hval : (3 : ZMod 8933) ^ ((8933 - 1) / 2) = (8932 : ZMod 8933) := by
    have hexp : (8933 - 1) / 2 = 2 + 16 + 32 + 64 + 256 + 4096 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 8933) ^ k) hexp
    rw [hp]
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
    exact zmul_step (by norm_num : (1967 * 8111) % 8933 = 8932)
  intro h; rw [hval] at h
  change ((8932 : ℕ) : ZMod 8933) = ((1 : ℕ) : ZMod 8933) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_9967 : (3 : ZMod 9967) ^ ((9967 - 1) / 2) ≠ 1 := by
  have : NeZero 9967 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 9967) ^ 2 = (9 : ZMod 9967) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 9967 = 9)
  have p_4 : (3 : ZMod 9967) ^ 4 = (81 : ZMod 9967) := by
    have hs : (3 : ZMod 9967) ^ 4 = (3 : ZMod 9967) ^ 2 * (3 : ZMod 9967) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 9967 = 81)
  have p_8 : (3 : ZMod 9967) ^ 8 = (6561 : ZMod 9967) := by
    have hs : (3 : ZMod 9967) ^ 8 = (3 : ZMod 9967) ^ 4 * (3 : ZMod 9967) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 9967 = 6561)
  have p_16 : (3 : ZMod 9967) ^ 16 = (9215 : ZMod 9967) := by
    have hs : (3 : ZMod 9967) ^ 16 = (3 : ZMod 9967) ^ 8 * (3 : ZMod 9967) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 9967 = 9215)
  have p_32 : (3 : ZMod 9967) ^ 32 = (7352 : ZMod 9967) := by
    have hs : (3 : ZMod 9967) ^ 32 = (3 : ZMod 9967) ^ 16 * (3 : ZMod 9967) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (9215 * 9215) % 9967 = 7352)
  have p_64 : (3 : ZMod 9967) ^ 64 = (863 : ZMod 9967) := by
    have hs : (3 : ZMod 9967) ^ 64 = (3 : ZMod 9967) ^ 32 * (3 : ZMod 9967) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (7352 * 7352) % 9967 = 863)
  have p_128 : (3 : ZMod 9967) ^ 128 = (7211 : ZMod 9967) := by
    have hs : (3 : ZMod 9967) ^ 128 = (3 : ZMod 9967) ^ 64 * (3 : ZMod 9967) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (863 * 863) % 9967 = 7211)
  have p_256 : (3 : ZMod 9967) ^ 256 = (682 : ZMod 9967) := by
    have hs : (3 : ZMod 9967) ^ 256 = (3 : ZMod 9967) ^ 128 * (3 : ZMod 9967) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (7211 * 7211) % 9967 = 682)
  have p_512 : (3 : ZMod 9967) ^ 512 = (6642 : ZMod 9967) := by
    have hs : (3 : ZMod 9967) ^ 512 = (3 : ZMod 9967) ^ 256 * (3 : ZMod 9967) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (682 * 682) % 9967 = 6642)
  have p_1024 : (3 : ZMod 9967) ^ 1024 = (2222 : ZMod 9967) := by
    have hs : (3 : ZMod 9967) ^ 1024 = (3 : ZMod 9967) ^ 512 * (3 : ZMod 9967) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (6642 * 6642) % 9967 = 2222)
  have p_2048 : (3 : ZMod 9967) ^ 2048 = (3619 : ZMod 9967) := by
    have hs : (3 : ZMod 9967) ^ 2048 = (3 : ZMod 9967) ^ 1024 * (3 : ZMod 9967) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (2222 * 2222) % 9967 = 3619)
  have p_4096 : (3 : ZMod 9967) ^ 4096 = (523 : ZMod 9967) := by
    have hs : (3 : ZMod 9967) ^ 4096 = (3 : ZMod 9967) ^ 2048 * (3 : ZMod 9967) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (3619 * 3619) % 9967 = 523)
  have hval : (3 : ZMod 9967) ^ ((9967 - 1) / 2) = (9966 : ZMod 9967) := by
    have hexp : (9967 - 1) / 2 = 1 + 2 + 4 + 16 + 32 + 64 + 256 + 512 + 4096 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 9967) ^ k) hexp
    rw [hp]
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
    rw [p_4]
    rw [p_16]
    rw [p_32]
    rw [p_64]
    rw [p_256]
    rw [p_512]
    rw [p_4096]
    rw [show (3 : ZMod 9967) * (9 : ZMod 9967) = (27 : ZMod 9967) from zmul_step (by norm_num : (3 * 9) % 9967 = 27)]
    rw [show (27 : ZMod 9967) * (81 : ZMod 9967) = (2187 : ZMod 9967) from zmul_step (by norm_num : (27 * 81) % 9967 = 2187)]
    rw [show (2187 : ZMod 9967) * (9215 : ZMod 9967) = (9898 : ZMod 9967) from zmul_step (by norm_num : (2187 * 9215) % 9967 = 9898)]
    rw [show (9898 : ZMod 9967) * (7352 : ZMod 9967) = (1029 : ZMod 9967) from zmul_step (by norm_num : (9898 * 7352) % 9967 = 1029)]
    rw [show (1029 : ZMod 9967) * (863 : ZMod 9967) = (964 : ZMod 9967) from zmul_step (by norm_num : (1029 * 863) % 9967 = 964)]
    rw [show (964 : ZMod 9967) * (682 : ZMod 9967) = (9593 : ZMod 9967) from zmul_step (by norm_num : (964 * 682) % 9967 = 9593)]
    rw [show (9593 : ZMod 9967) * (6642 : ZMod 9967) = (7642 : ZMod 9967) from zmul_step (by norm_num : (9593 * 6642) % 9967 = 7642)]
    exact zmul_step (by norm_num : (7642 * 523) % 9967 = 9966)
  intro h; rw [hval] at h
  change ((9966 : ℕ) : ZMod 9967) = ((1 : ℕ) : ZMod 9967) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_10303 : (3 : ZMod 10303) ^ ((10303 - 1) / 2) ≠ 1 := by
  have : NeZero 10303 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 10303) ^ 2 = (9 : ZMod 10303) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 10303 = 9)
  have p_4 : (3 : ZMod 10303) ^ 4 = (81 : ZMod 10303) := by
    have hs : (3 : ZMod 10303) ^ 4 = (3 : ZMod 10303) ^ 2 * (3 : ZMod 10303) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 10303 = 81)
  have p_8 : (3 : ZMod 10303) ^ 8 = (6561 : ZMod 10303) := by
    have hs : (3 : ZMod 10303) ^ 8 = (3 : ZMod 10303) ^ 4 * (3 : ZMod 10303) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 10303 = 6561)
  have p_16 : (3 : ZMod 10303) ^ 16 = (787 : ZMod 10303) := by
    have hs : (3 : ZMod 10303) ^ 16 = (3 : ZMod 10303) ^ 8 * (3 : ZMod 10303) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 10303 = 787)
  have p_32 : (3 : ZMod 10303) ^ 32 = (1189 : ZMod 10303) := by
    have hs : (3 : ZMod 10303) ^ 32 = (3 : ZMod 10303) ^ 16 * (3 : ZMod 10303) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (787 * 787) % 10303 = 1189)
  have p_64 : (3 : ZMod 10303) ^ 64 = (2210 : ZMod 10303) := by
    have hs : (3 : ZMod 10303) ^ 64 = (3 : ZMod 10303) ^ 32 * (3 : ZMod 10303) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (1189 * 1189) % 10303 = 2210)
  have p_128 : (3 : ZMod 10303) ^ 128 = (478 : ZMod 10303) := by
    have hs : (3 : ZMod 10303) ^ 128 = (3 : ZMod 10303) ^ 64 * (3 : ZMod 10303) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (2210 * 2210) % 10303 = 478)
  have p_256 : (3 : ZMod 10303) ^ 256 = (1818 : ZMod 10303) := by
    have hs : (3 : ZMod 10303) ^ 256 = (3 : ZMod 10303) ^ 128 * (3 : ZMod 10303) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (478 * 478) % 10303 = 1818)
  have p_512 : (3 : ZMod 10303) ^ 512 = (8164 : ZMod 10303) := by
    have hs : (3 : ZMod 10303) ^ 512 = (3 : ZMod 10303) ^ 256 * (3 : ZMod 10303) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (1818 * 1818) % 10303 = 8164)
  have p_1024 : (3 : ZMod 10303) ^ 1024 = (789 : ZMod 10303) := by
    have hs : (3 : ZMod 10303) ^ 1024 = (3 : ZMod 10303) ^ 512 * (3 : ZMod 10303) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (8164 * 8164) % 10303 = 789)
  have p_2048 : (3 : ZMod 10303) ^ 2048 = (4341 : ZMod 10303) := by
    have hs : (3 : ZMod 10303) ^ 2048 = (3 : ZMod 10303) ^ 1024 * (3 : ZMod 10303) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (789 * 789) % 10303 = 4341)
  have p_4096 : (3 : ZMod 10303) ^ 4096 = (94 : ZMod 10303) := by
    have hs : (3 : ZMod 10303) ^ 4096 = (3 : ZMod 10303) ^ 2048 * (3 : ZMod 10303) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (4341 * 4341) % 10303 = 94)
  have hval : (3 : ZMod 10303) ^ ((10303 - 1) / 2) = (10302 : ZMod 10303) := by
    have hexp : (10303 - 1) / 2 = 1 + 2 + 4 + 8 + 16 + 1024 + 4096 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 10303) ^ k) hexp
    rw [hp]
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
    exact zmul_step (by norm_num : (3617 * 94) % 10303 = 10302)
  intro h; rw [hval] at h
  change ((10302 : ℕ) : ZMod 10303) = ((1 : ℕ) : ZMod 10303) at h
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

private lemma euler_bad_17117 : (3 : ZMod 17117) ^ ((17117 - 1) / 2) ≠ 1 := by
  have : NeZero 17117 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 17117) ^ 2 = (9 : ZMod 17117) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 17117 = 9)
  have p_4 : (3 : ZMod 17117) ^ 4 = (81 : ZMod 17117) := by
    have hs : (3 : ZMod 17117) ^ 4 = (3 : ZMod 17117) ^ 2 * (3 : ZMod 17117) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 17117 = 81)
  have p_8 : (3 : ZMod 17117) ^ 8 = (6561 : ZMod 17117) := by
    have hs : (3 : ZMod 17117) ^ 8 = (3 : ZMod 17117) ^ 4 * (3 : ZMod 17117) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 17117 = 6561)
  have p_16 : (3 : ZMod 17117) ^ 16 = (14583 : ZMod 17117) := by
    have hs : (3 : ZMod 17117) ^ 16 = (3 : ZMod 17117) ^ 8 * (3 : ZMod 17117) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 17117 = 14583)
  have p_32 : (3 : ZMod 17117) ^ 32 = (2281 : ZMod 17117) := by
    have hs : (3 : ZMod 17117) ^ 32 = (3 : ZMod 17117) ^ 16 * (3 : ZMod 17117) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (14583 * 14583) % 17117 = 2281)
  have p_64 : (3 : ZMod 17117) ^ 64 = (16510 : ZMod 17117) := by
    have hs : (3 : ZMod 17117) ^ 64 = (3 : ZMod 17117) ^ 32 * (3 : ZMod 17117) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (2281 * 2281) % 17117 = 16510)
  have p_128 : (3 : ZMod 17117) ^ 128 = (8992 : ZMod 17117) := by
    have hs : (3 : ZMod 17117) ^ 128 = (3 : ZMod 17117) ^ 64 * (3 : ZMod 17117) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (16510 * 16510) % 17117 = 8992)
  have p_256 : (3 : ZMod 17117) ^ 256 = (12473 : ZMod 17117) := by
    have hs : (3 : ZMod 17117) ^ 256 = (3 : ZMod 17117) ^ 128 * (3 : ZMod 17117) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (8992 * 8992) % 17117 = 12473)
  have p_512 : (3 : ZMod 17117) ^ 512 = (16433 : ZMod 17117) := by
    have hs : (3 : ZMod 17117) ^ 512 = (3 : ZMod 17117) ^ 256 * (3 : ZMod 17117) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (12473 * 12473) % 17117 = 16433)
  have p_1024 : (3 : ZMod 17117) ^ 1024 = (5697 : ZMod 17117) := by
    have hs : (3 : ZMod 17117) ^ 1024 = (3 : ZMod 17117) ^ 512 * (3 : ZMod 17117) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (16433 * 16433) % 17117 = 5697)
  have p_2048 : (3 : ZMod 17117) ^ 2048 = (1977 : ZMod 17117) := by
    have hs : (3 : ZMod 17117) ^ 2048 = (3 : ZMod 17117) ^ 1024 * (3 : ZMod 17117) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (5697 * 5697) % 17117 = 1977)
  have p_4096 : (3 : ZMod 17117) ^ 4096 = (5853 : ZMod 17117) := by
    have hs : (3 : ZMod 17117) ^ 4096 = (3 : ZMod 17117) ^ 2048 * (3 : ZMod 17117) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (1977 * 1977) % 17117 = 5853)
  have p_8192 : (3 : ZMod 17117) ^ 8192 = (6492 : ZMod 17117) := by
    have hs : (3 : ZMod 17117) ^ 8192 = (3 : ZMod 17117) ^ 4096 * (3 : ZMod 17117) ^ 4096 := by rw [← pow_add]
    rw [hs, p_4096]
    exact zmul_step (by decide : (5853 * 5853) % 17117 = 6492)
  have hval : (3 : ZMod 17117) ^ ((17117 - 1) / 2) = (17116 : ZMod 17117) := by
    have hexp : (17117 - 1) / 2 = 2 + 4 + 8 + 32 + 64 + 256 + 8192 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 17117) ^ k) hexp
    rw [hp]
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
    rw [p_256]
    rw [p_8192]
    rw [show (9 : ZMod 17117) * (81 : ZMod 17117) = (729 : ZMod 17117) from zmul_step (by norm_num : (9 * 81) % 17117 = 729)]
    rw [show (729 : ZMod 17117) * (6561 : ZMod 17117) = (7326 : ZMod 17117) from zmul_step (by norm_num : (729 * 6561) % 17117 = 7326)]
    rw [show (7326 : ZMod 17117) * (2281 : ZMod 17117) = (4414 : ZMod 17117) from zmul_step (by norm_num : (7326 * 2281) % 17117 = 4414)]
    rw [show (4414 : ZMod 17117) * (16510 : ZMod 17117) = (8071 : ZMod 17117) from zmul_step (by norm_num : (4414 * 16510) % 17117 = 8071)]
    rw [show (8071 : ZMod 17117) * (12473 : ZMod 17117) = (4506 : ZMod 17117) from zmul_step (by norm_num : (8071 * 12473) % 17117 = 4506)]
    exact zmul_step (by norm_num : (4506 * 6492) % 17117 = 17116)
  intro h; rw [hval] at h
  change ((17116 : ℕ) : ZMod 17117) = ((1 : ℕ) : ZMod 17117) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_30103 : (3 : ZMod 30103) ^ ((30103 - 1) / 2) ≠ 1 := by
  have : NeZero 30103 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 30103) ^ 2 = (9 : ZMod 30103) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 30103 = 9)
  have p_4 : (3 : ZMod 30103) ^ 4 = (81 : ZMod 30103) := by
    have hs : (3 : ZMod 30103) ^ 4 = (3 : ZMod 30103) ^ 2 * (3 : ZMod 30103) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 30103 = 81)
  have p_8 : (3 : ZMod 30103) ^ 8 = (6561 : ZMod 30103) := by
    have hs : (3 : ZMod 30103) ^ 8 = (3 : ZMod 30103) ^ 4 * (3 : ZMod 30103) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 30103 = 6561)
  have p_16 : (3 : ZMod 30103) ^ 16 = (29534 : ZMod 30103) := by
    have hs : (3 : ZMod 30103) ^ 16 = (3 : ZMod 30103) ^ 8 * (3 : ZMod 30103) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 30103 = 29534)
  have p_32 : (3 : ZMod 30103) ^ 32 = (22731 : ZMod 30103) := by
    have hs : (3 : ZMod 30103) ^ 32 = (3 : ZMod 30103) ^ 16 * (3 : ZMod 30103) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (29534 * 29534) % 30103 = 22731)
  have p_64 : (3 : ZMod 30103) ^ 64 = (10469 : ZMod 30103) := by
    have hs : (3 : ZMod 30103) ^ 64 = (3 : ZMod 30103) ^ 32 * (3 : ZMod 30103) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (22731 * 22731) % 30103 = 10469)
  have p_128 : (3 : ZMod 30103) ^ 128 = (25041 : ZMod 30103) := by
    have hs : (3 : ZMod 30103) ^ 128 = (3 : ZMod 30103) ^ 64 * (3 : ZMod 30103) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (10469 * 10469) % 30103 = 25041)
  have p_256 : (3 : ZMod 30103) ^ 256 = (6191 : ZMod 30103) := by
    have hs : (3 : ZMod 30103) ^ 256 = (3 : ZMod 30103) ^ 128 * (3 : ZMod 30103) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (25041 * 25041) % 30103 = 6191)
  have p_512 : (3 : ZMod 30103) ^ 512 = (7362 : ZMod 30103) := by
    have hs : (3 : ZMod 30103) ^ 512 = (3 : ZMod 30103) ^ 256 * (3 : ZMod 30103) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (6191 * 6191) % 30103 = 7362)
  have p_1024 : (3 : ZMod 30103) ^ 1024 = (13644 : ZMod 30103) := by
    have hs : (3 : ZMod 30103) ^ 1024 = (3 : ZMod 30103) ^ 512 * (3 : ZMod 30103) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (7362 * 7362) % 30103 = 13644)
  have p_2048 : (3 : ZMod 30103) ^ 2048 = (1784 : ZMod 30103) := by
    have hs : (3 : ZMod 30103) ^ 2048 = (3 : ZMod 30103) ^ 1024 * (3 : ZMod 30103) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (13644 * 13644) % 30103 = 1784)
  have p_4096 : (3 : ZMod 30103) ^ 4096 = (21841 : ZMod 30103) := by
    have hs : (3 : ZMod 30103) ^ 4096 = (3 : ZMod 30103) ^ 2048 * (3 : ZMod 30103) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (1784 * 1784) % 30103 = 21841)
  have p_8192 : (3 : ZMod 30103) ^ 8192 = (17143 : ZMod 30103) := by
    have hs : (3 : ZMod 30103) ^ 8192 = (3 : ZMod 30103) ^ 4096 * (3 : ZMod 30103) ^ 4096 := by rw [← pow_add]
    rw [hs, p_4096]
    exact zmul_step (by decide : (21841 * 21841) % 30103 = 17143)
  have hval : (3 : ZMod 30103) ^ ((30103 - 1) / 2) = (30102 : ZMod 30103) := by
    have hexp : (30103 - 1) / 2 = 1 + 2 + 8 + 64 + 128 + 512 + 2048 + 4096 + 8192 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 30103) ^ k) hexp
    rw [hp]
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
    exact zmul_step (by norm_num : (11133 * 17143) % 30103 = 30102)
  intro h; rw [hval] at h
  change ((30102 : ℕ) : ZMod 30103) = ((1 : ℕ) : ZMod 30103) at h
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

private lemma euler_bad_37181 : (3 : ZMod 37181) ^ ((37181 - 1) / 2) ≠ 1 := by
  have : NeZero 37181 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 37181) ^ 2 = (9 : ZMod 37181) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 37181 = 9)
  have p_4 : (3 : ZMod 37181) ^ 4 = (81 : ZMod 37181) := by
    have hs : (3 : ZMod 37181) ^ 4 = (3 : ZMod 37181) ^ 2 * (3 : ZMod 37181) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 37181 = 81)
  have p_8 : (3 : ZMod 37181) ^ 8 = (6561 : ZMod 37181) := by
    have hs : (3 : ZMod 37181) ^ 8 = (3 : ZMod 37181) ^ 4 * (3 : ZMod 37181) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 37181 = 6561)
  have p_16 : (3 : ZMod 37181) ^ 16 = (28304 : ZMod 37181) := by
    have hs : (3 : ZMod 37181) ^ 16 = (3 : ZMod 37181) ^ 8 * (3 : ZMod 37181) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 37181 = 28304)
  have p_32 : (3 : ZMod 37181) ^ 32 = (14590 : ZMod 37181) := by
    have hs : (3 : ZMod 37181) ^ 32 = (3 : ZMod 37181) ^ 16 * (3 : ZMod 37181) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (28304 * 28304) % 37181 = 14590)
  have p_64 : (3 : ZMod 37181) ^ 64 = (6875 : ZMod 37181) := by
    have hs : (3 : ZMod 37181) ^ 64 = (3 : ZMod 37181) ^ 32 * (3 : ZMod 37181) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (14590 * 14590) % 37181 = 6875)
  have p_128 : (3 : ZMod 37181) ^ 128 = (8574 : ZMod 37181) := by
    have hs : (3 : ZMod 37181) ^ 128 = (3 : ZMod 37181) ^ 64 * (3 : ZMod 37181) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (6875 * 6875) % 37181 = 8574)
  have p_256 : (3 : ZMod 37181) ^ 256 = (6639 : ZMod 37181) := by
    have hs : (3 : ZMod 37181) ^ 256 = (3 : ZMod 37181) ^ 128 * (3 : ZMod 37181) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (8574 * 8574) % 37181 = 6639)
  have p_512 : (3 : ZMod 37181) ^ 512 = (16836 : ZMod 37181) := by
    have hs : (3 : ZMod 37181) ^ 512 = (3 : ZMod 37181) ^ 256 * (3 : ZMod 37181) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (6639 * 6639) % 37181 = 16836)
  have p_1024 : (3 : ZMod 37181) ^ 1024 = (20133 : ZMod 37181) := by
    have hs : (3 : ZMod 37181) ^ 1024 = (3 : ZMod 37181) ^ 512 * (3 : ZMod 37181) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (16836 * 16836) % 37181 = 20133)
  have p_2048 : (3 : ZMod 37181) ^ 2048 = (27608 : ZMod 37181) := by
    have hs : (3 : ZMod 37181) ^ 2048 = (3 : ZMod 37181) ^ 1024 * (3 : ZMod 37181) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (20133 * 20133) % 37181 = 27608)
  have p_4096 : (3 : ZMod 37181) ^ 4096 = (28345 : ZMod 37181) := by
    have hs : (3 : ZMod 37181) ^ 4096 = (3 : ZMod 37181) ^ 2048 * (3 : ZMod 37181) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (27608 * 27608) % 37181 = 28345)
  have p_8192 : (3 : ZMod 37181) ^ 8192 = (31977 : ZMod 37181) := by
    have hs : (3 : ZMod 37181) ^ 8192 = (3 : ZMod 37181) ^ 4096 * (3 : ZMod 37181) ^ 4096 := by rw [← pow_add]
    rw [hs, p_4096]
    exact zmul_step (by decide : (28345 * 28345) % 37181 = 31977)
  have p_16384 : (3 : ZMod 37181) ^ 16384 = (13848 : ZMod 37181) := by
    have hs : (3 : ZMod 37181) ^ 16384 = (3 : ZMod 37181) ^ 8192 * (3 : ZMod 37181) ^ 8192 := by rw [← pow_add]
    rw [hs, p_8192]
    exact zmul_step (by decide : (31977 * 31977) % 37181 = 13848)
  have hval : (3 : ZMod 37181) ^ ((37181 - 1) / 2) = (37180 : ZMod 37181) := by
    have hexp : (37181 - 1) / 2 = 2 + 4 + 8 + 16 + 128 + 2048 + 16384 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 37181) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_4]
    rw [p_8]
    rw [p_16]
    rw [p_128]
    rw [p_2048]
    rw [p_16384]
    rw [show (9 : ZMod 37181) * (81 : ZMod 37181) = (729 : ZMod 37181) from zmul_step (by norm_num : (9 * 81) % 37181 = 729)]
    rw [show (729 : ZMod 37181) * (6561 : ZMod 37181) = (23801 : ZMod 37181) from zmul_step (by norm_num : (729 * 6561) % 37181 = 23801)]
    rw [show (23801 : ZMod 37181) * (28304 : ZMod 37181) = (18146 : ZMod 37181) from zmul_step (by norm_num : (23801 * 28304) % 37181 = 18146)]
    rw [show (18146 : ZMod 37181) * (8574 : ZMod 37181) = (18500 : ZMod 37181) from zmul_step (by norm_num : (18146 * 8574) % 37181 = 18500)]
    rw [show (18500 : ZMod 37181) * (27608 : ZMod 37181) = (29784 : ZMod 37181) from zmul_step (by norm_num : (18500 * 27608) % 37181 = 29784)]
    exact zmul_step (by norm_num : (29784 * 13848) % 37181 = 37180)
  intro h; rw [hval] at h
  change ((37180 : ℕ) : ZMod 37181) = ((1 : ℕ) : ZMod 37181) at h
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

private lemma up_exact1_b {b p : ℕ} (hp : p.Prime) (hf : b.factorization p = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * b.factorization p)) ≤ (p ^ 2 + p + 1) * p ^ (2 * b.factorization p) := by
  rw [hf, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.zero_add, pow_zero, pow_one, mul_one]; ring_nf; exact le_rfl

private lemma up_exact2_b {b p : ℕ} (hp : p.Prime) (hf : b.factorization p = 2) :
    p ^ 4 * sigma 1 (p ^ (2 * b.factorization p)) ≤
      (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * b.factorization p) := by
  rw [hf, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.zero_add, pow_zero, pow_one, show (2 : ℕ) * 2 = 4 by rfl]; ring_nf; exact le_rfl

private lemma fac_ge_of_ne1 {b p : ℕ} (hb0 : b ≠ 0) (hp : p.Prime) (hd : p ∣ b) (hne : b.factorization p ≠ 1) :
    2 ≤ b.factorization p := by
  have he1 : 1 ≤ b.factorization p := (hp.dvd_iff_one_le_factorization hb0).mp hd
  omega

private lemma fac_ge_of_ne2 {b p : ℕ} (hb0 : b ≠ 0) (hp : p.Prime) (hd : p ^ 2 ∣ b) (hne : b.factorization p ≠ 2) :
    3 ≤ b.factorization p := by
  have he2 : 2 ≤ b.factorization p := (hp.pow_dvd_iff_le_factorization hb0).mp hd
  omega

private lemma lo_exact2_b {b p : ℕ} (hb0 : b ≠ 0) (hp : p.Prime) (hd : p ∣ b) (hne : b.factorization p ≠ 1) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * b.factorization p) ≤
      p ^ 4 * sigma 1 (p ^ (2 * b.factorization p)) := by
  have he2 := fac_ge_of_ne1 hb0 hp hd hne
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [Nat.zero_add, pow_zero, pow_one, show (2 : ℕ) * 2 = 4 by rfl] at h; ring_nf at h ⊢; exact h

private lemma lo_exact3_b {b p : ℕ} (hb0 : b ≠ 0) (hp : p.Prime) (hd : p ^ 2 ∣ b) (hne : b.factorization p ≠ 2) :
    (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * b.factorization p) ≤
      p ^ 6 * sigma 1 (p ^ (2 * b.factorization p)) := by
  have he3 := fac_ge_of_ne2 hb0 hp hd hne
  have h := sigma_p2e_lower hp he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [Nat.zero_add, pow_zero, pow_one, show (2 : ℕ) * 3 = 6 by rfl] at h; ring_nf at h ⊢; exact h

private lemma close_lo7_N {b p0 p1 p2 p3 p4 p5 p6 n0 d0 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 : ℕ}
    (Nlo : ℕ)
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
    (hlo : p6 ≤ Nlo)
    (hr_lo : 3 * (d0 * d1 * d2 * d3 * d4 * d5 * Nlo ^ 2) ≤
      2 * (n0 * n1 * n2 * n3 * n4 * n5 * (Nlo ^ 2 + Nlo + 1))) : False := by
  obtain ⟨hbsq, hs0⟩ := factor_b7 hb0 hpf h01 h12 h23 h34 h45 h56 hp0 hp1 hp2 hp3 hp4 hp5 hp6
  have hb_ge : ∀ (p : ℕ), p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun _ hp hm =>
    (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he6 : 1 ≤ b.factorization p6 := hb_ge p6 hp6 (by rw [hpf]; simp)
  have hl6 := lo_mono hp6 he6 hlo
  have hL := lo_step (lo_step (lo_step (lo_step (lo_step (lo_step hl0 hl1) hl2) hl3) hl4) hl5) hl6
  rw [← hbsq, ← hs0] at hL
  have hNlo : 0 < Nlo := lt_of_lt_of_le hp6.pos hlo
  exact elim_lower3 (by positivity) heq hb0 hL hr_lo

private lemma gap_101_103 {q : ℕ} (hq : q.Prime) : q ≤ 101 ∨ 103 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_103_107 {q : ℕ} (hq : q.Prime) : q ≤ 103 ∨ 107 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_109_113 {q : ℕ} (hq : q.Prime) : q ≤ 109 ∨ 113 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_113_127 {q : ℕ} (hq : q.Prime) : q ≤ 113 ∨ 127 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_127_131 {q : ℕ} (hq : q.Prime) : q ≤ 127 ∨ 131 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_131_137 {q : ℕ} (hq : q.Prime) : q ≤ 131 ∨ 137 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_137_139 {q : ℕ} (hq : q.Prime) : q ≤ 137 ∨ 139 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_139_149 {q : ℕ} (hq : q.Prime) : q ≤ 139 ∨ 149 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_149_151 {q : ℕ} (hq : q.Prime) : q ≤ 149 ∨ 151 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_151_157 {q : ℕ} (hq : q.Prime) : q ≤ 151 ∨ 157 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_157_163 {q : ℕ} (hq : q.Prime) : q ≤ 157 ∨ 163 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_163_167 {q : ℕ} (hq : q.Prime) : q ≤ 163 ∨ 167 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_167_173 {q : ℕ} (hq : q.Prime) : q ≤ 167 ∨ 173 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_179_181 {q : ℕ} (hq : q.Prime) : q ≤ 179 ∨ 181 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_191_193 {q : ℕ} (hq : q.Prime) : q ≤ 191 ∨ 193 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_193_197 {q : ℕ} (hq : q.Prime) : q ≤ 193 ∨ 197 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_199_211 {q : ℕ} (hq : q.Prime) : q ≤ 199 ∨ 211 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_211_223 {q : ℕ} (hq : q.Prime) : q ≤ 211 ∨ 223 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_229_233 {q : ℕ} (hq : q.Prime) : q ≤ 229 ∨ 233 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_233_239 {q : ℕ} (hq : q.Prime) : q ≤ 233 ∨ 239 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_241_251 {q : ℕ} (hq : q.Prime) : q ≤ 241 ∨ 251 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_251_257 {q : ℕ} (hq : q.Prime) : q ≤ 251 ∨ 257 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_257_263 {q : ℕ} (hq : q.Prime) : q ≤ 257 ∨ 263 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_263_269 {q : ℕ} (hq : q.Prime) : q ≤ 263 ∨ 269 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_269_271 {q : ℕ} (hq : q.Prime) : q ≤ 269 ∨ 271 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_271_277 {q : ℕ} (hq : q.Prime) : q ≤ 271 ∨ 277 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_277_281 {q : ℕ} (hq : q.Prime) : q ≤ 277 ∨ 281 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_281_283 {q : ℕ} (hq : q.Prime) : q ≤ 281 ∨ 283 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_283_293 {q : ℕ} (hq : q.Prime) : q ≤ 283 ∨ 293 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_293_307 {q : ℕ} (hq : q.Prime) : q ≤ 293 ∨ 307 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_317_331 {q : ℕ} (hq : q.Prime) : q ≤ 317 ∨ 331 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_331_337 {q : ℕ} (hq : q.Prime) : q ≤ 331 ∨ 337 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_347_349 {q : ℕ} (hq : q.Prime) : q ≤ 347 ∨ 349 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_349_353 {q : ℕ} (hq : q.Prime) : q ≤ 349 ∨ 353 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_353_359 {q : ℕ} (hq : q.Prime) : q ≤ 353 ∨ 359 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_389_397 {q : ℕ} (hq : q.Prime) : q ≤ 389 ∨ 397 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_401_409 {q : ℕ} (hq : q.Prime) : q ≤ 401 ∨ 409 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_419_421 {q : ℕ} (hq : q.Prime) : q ≤ 419 ∨ 421 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_433_439 {q : ℕ} (hq : q.Prime) : q ≤ 433 ∨ 439 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_439_443 {q : ℕ} (hq : q.Prime) : q ≤ 439 ∨ 443 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_457_461 {q : ℕ} (hq : q.Prime) : q ≤ 457 ∨ 461 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_479_487 {q : ℕ} (hq : q.Prime) : q ≤ 479 ∨ 487 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_499_503 {q : ℕ} (hq : q.Prime) : q ≤ 499 ∨ 503 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_509_521 {q : ℕ} (hq : q.Prime) : q ≤ 509 ∨ 521 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_587_593 {q : ℕ} (hq : q.Prime) : q ≤ 587 ∨ 593 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_691_701 {q : ℕ} (hq : q.Prime) : q ≤ 691 ∨ 701 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_739_743 {q : ℕ} (hq : q.Prime) : q ≤ 739 ∨ 743 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_743_751 {q : ℕ} (hq : q.Prime) : q ≤ 743 ∨ 751 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_877_881 {q : ℕ} (hq : q.Prime) : q ≤ 877 ∨ 881 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1163_1171 {q : ℕ} (hq : q.Prime) : q ≤ 1163 ∨ 1171 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1231_1237 {q : ℕ} (hq : q.Prime) : q ≤ 1231 ∨ 1237 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1321_1327 {q : ℕ} (hq : q.Prime) : q ≤ 1321 ∨ 1327 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1361_1367 {q : ℕ} (hq : q.Prime) : q ≤ 1361 ∨ 1367 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2389_2393 {q : ℕ} (hq : q.Prime) : q ≤ 2389 ∨ 2393 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2393_2399 {q : ℕ} (hq : q.Prime) : q ≤ 2393 ∨ 2399 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3067_3079 {q : ℕ} (hq : q.Prime) : q ≤ 3067 ∨ 3079 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3163_3167 {q : ℕ} (hq : q.Prime) : q ≤ 3163 ∨ 3167 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3989_4001 {q : ℕ} (hq : q.Prime) : q ≤ 3989 ∨ 4001 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4073_4079 {q : ℕ} (hq : q.Prime) : q ≤ 4073 ∨ 4079 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_5701_5711 {q : ℕ} (hq : q.Prime) : q ≤ 5701 ∨ 5711 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma primes_31_47 {q : ℕ} (h1 : 31 ≤ q) (h2 : q ≤ 47) (hq : q.Prime) :
    q ∈ ({31, 37, 41, 43, 47} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_33_59 {q : ℕ} (h1 : 33 ≤ q) (h2 : q ≤ 59) (hq : q.Prime) :
    q ∈ ({37, 41, 43, 47, 53, 59} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_60_85 {q : ℕ} (h1 : 60 ≤ q) (h2 : q ≤ 85) (hq : q.Prime) :
    q ∈ ({61, 67, 71, 73, 79, 83} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_33_85 {q : ℕ} (h1 : 33 ≤ q) (h2 : q ≤ 85) (hq : q.Prime) :
    q ∈ ({37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83} : Finset ℕ) := by
  by_cases hm : q ≤ 59
  · have h := primes_33_59 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_60_85 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_86_111 {q : ℕ} (h1 : 86 ≤ q) (h2 : q ≤ 111) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_112_137 {q : ℕ} (h1 : 112 ≤ q) (h2 : q ≤ 137) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_86_137 {q : ℕ} (h1 : 86 ≤ q) (h2 : q ≤ 137) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109, 113, 127, 131, 137} : Finset ℕ) := by
  by_cases hm : q ≤ 111
  · have h := primes_86_111 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_112_137 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_33_137 {q : ℕ} (h1 : 33 ≤ q) (h2 : q ≤ 137) (hq : q.Prime) :
    q ∈ ({37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137} : Finset ℕ) := by
  by_cases hm : q ≤ 85
  · have h := primes_33_85 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_86_137 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_138_163 {q : ℕ} (h1 : 138 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_164_189 {q : ℕ} (h1 : 164 ≤ q) (h2 : q ≤ 189) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_138_189 {q : ℕ} (h1 : 138 ≤ q) (h2 : q ≤ 189) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 163
  · have h := primes_138_163 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_164_189 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_190_215 {q : ℕ} (h1 : 190 ≤ q) (h2 : q ≤ 215) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_216_241 {q : ℕ} (h1 : 216 ≤ q) (h2 : q ≤ 241) (hq : q.Prime) :
    q ∈ ({223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_190_241 {q : ℕ} (h1 : 190 ≤ q) (h2 : q ≤ 241) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  by_cases hm : q ≤ 215
  · have h := primes_190_215 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_216_241 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_138_241 {q : ℕ} (h1 : 138 ≤ q) (h2 : q ≤ 241) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  by_cases hm : q ≤ 189
  · have h := primes_138_189 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_190_241 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_33_241 {q : ℕ} (h1 : 33 ≤ q) (h2 : q ≤ 241) (hq : q.Prime) :
    q ∈ ({37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  by_cases hm : q ≤ 137
  · have h := primes_33_137 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_138_241 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_39_64 {q : ℕ} (h1 : 39 ≤ q) (h2 : q ≤ 64) (hq : q.Prime) :
    q ∈ ({41, 43, 47, 53, 59, 61} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_65_89 {q : ℕ} (h1 : 65 ≤ q) (h2 : q ≤ 89) (hq : q.Prime) :
    q ∈ ({67, 71, 73, 79, 83, 89} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_39_89 {q : ℕ} (h1 : 39 ≤ q) (h2 : q ≤ 89) (hq : q.Prime) :
    q ∈ ({41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89} : Finset ℕ) := by
  by_cases hm : q ≤ 64
  · have h := primes_39_64 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_65_89 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_90_114 {q : ℕ} (h1 : 90 ≤ q) (h2 : q ≤ 114) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_115_139 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_90_139 {q : ℕ} (h1 : 90 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  by_cases hm : q ≤ 114
  · have h := primes_90_114 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_115_139 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_39_139 {q : ℕ} (h1 : 39 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  by_cases hm : q ≤ 89
  · have h := primes_39_89 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_90_139 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_43_78 {q : ℕ} (h1 : 43 ≤ q) (h2 : q ≤ 78) (hq : q.Prime) :
    q ∈ ({43, 47, 53, 59, 61, 67, 71, 73} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_79_113 {q : ℕ} (h1 : 79 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({79, 83, 89, 97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_43_113 {q : ℕ} (h1 : 43 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  by_cases hm : q ≤ 78
  · have h := primes_43_78 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_79_113 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_45_77 {q : ℕ} (h1 : 45 ≤ q) (h2 : q ≤ 77) (hq : q.Prime) :
    q ∈ ({47, 53, 59, 61, 67, 71, 73} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_78_109 {q : ℕ} (h1 : 78 ≤ q) (h2 : q ≤ 109) (hq : q.Prime) :
    q ∈ ({79, 83, 89, 97, 101, 103, 107, 109} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_45_109 {q : ℕ} (h1 : 45 ≤ q) (h2 : q ≤ 109) (hq : q.Prime) :
    q ∈ ({47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109} : Finset ℕ) := by
  by_cases hm : q ≤ 77
  · have h := primes_45_77 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_78_109 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_49_75 {q : ℕ} (h1 : 49 ≤ q) (h2 : q ≤ 75) (hq : q.Prime) :
    q ∈ ({53, 59, 61, 67, 71, 73} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_76_101 {q : ℕ} (h1 : 76 ≤ q) (h2 : q ≤ 101) (hq : q.Prime) :
    q ∈ ({79, 83, 89, 97, 101} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_49_101 {q : ℕ} (h1 : 49 ≤ q) (h2 : q ≤ 101) (hq : q.Prime) :
    q ∈ ({53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101} : Finset ℕ) := by
  by_cases hm : q ≤ 75
  · have h := primes_49_75 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_76_101 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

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

private lemma lo_29_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 29 ∣ b) (hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (_hbads : BadSigHyps b) : 732541 * 29 ^ (2 * b.factorization 29) ≤ 707281 * sigma 1 (29 ^ (2 * b.factorization 29)) := by
  have hsqp : 841 ∣ b := hsq.2.2.2.1 hd
  have he2 : 2 ≤ b.factorization 29 := by rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at hsqp; exact ((by norm_num : Nat.Prime 29).pow_dvd_iff_le_factorization hb0).mp hsqp
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 29) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_31_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 31 ∣ b) (hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 917087137 * 31 ^ (2 * b.factorization 31) ≤ 887503681 * sigma 1 (31 ^ (2 * b.factorization 31)) := by
  have hsqp : 961 ∣ b := hsq.2.2.2.2.1 hd
  have he2 : 2 ≤ b.factorization 31 := by rw [show (961 : ℕ) = 31 ^ 2 by norm_num] at hsqp; exact ((by norm_num : Nat.Prime 31).pow_dvd_iff_le_factorization hb0).mp hsqp
  have he3 : 3 ≤ b.factorization 31 := by
    by_contra hlt
    have heqk : b.factorization 31 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (31 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 31), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 31) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_37_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 37 ∣ b) (hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (_hbads : BadSigHyps b) : 2636996587 * 37 ^ (2 * b.factorization 37) ≤ 2565726409 * sigma 1 (37 ^ (2 * b.factorization 37)) := by
  have hsqp : 1369 ∣ b := hsq.2.2.2.2.2.1 hd
  have he2 : 2 ≤ b.factorization 37 := by rw [show (1369 : ℕ) = 37 ^ 2 by norm_num] at hsqp; exact ((by norm_num : Nat.Prime 37).pow_dvd_iff_le_factorization hb0).mp hsqp
  have he3 : 3 ≤ b.factorization 37 := by
    by_contra hlt
    have heqk : b.factorization 37 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (37 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 37), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 41 (by norm_num) (by norm_num) euler_bad_41 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 37) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_41_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 41 ∣ b) (hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 13758225792906211 * 41 ^ (2 * b.factorization 41) ≤ 13422659310152401 * sigma 1 (41 ^ (2 * b.factorization 41)) := by
  have hsqp : 1681 ∣ b := hsq.2.2.2.2.2.2.1 hd
  have he2 : 2 ≤ b.factorization 41 := by rw [show (1681 : ℕ) = 41 ^ 2 by norm_num] at hsqp; exact ((by norm_num : Nat.Prime 41).pow_dvd_iff_le_factorization hb0).mp hsqp
  have he3 : 3 ≤ b.factorization 41 := by
    by_contra hlt
    have heqk : b.factorization 41 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (41 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 41), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 41 := by
    by_contra hlt
    have heqk : b.factorization 41 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (41 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 41), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 43 (by norm_num) (by norm_num) euler_bad_43 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 41 := by
    by_contra hlt
    have heqk : b.factorization 41 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 487 ∣ sigma 1 (41 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 41), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 487 (by norm_num) (by norm_num) euler_bad_487 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 41) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_43_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 43 ∣ b) (hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (_hbads : BadSigHyps b) : 3500201 * 43 ^ (2 * b.factorization 43) ≤ 3418801 * sigma 1 (43 ^ (2 * b.factorization 43)) := by
  have hsqp : 1849 ∣ b := hsq.2.2.2.2.2.2.2.1 hd
  have he2 : 2 ≤ b.factorization 43 := by rw [show (1849 : ℕ) = 43 ^ 2 by norm_num] at hsqp; exact ((by norm_num : Nat.Prime 43).pow_dvd_iff_le_factorization hb0).mp hsqp
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 43) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_47_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 47 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (_hbads : BadSigHyps b) : 2257 * 47 ^ (2 * b.factorization 47) ≤ 2209 * sigma 1 (47 ^ (2 * b.factorization 47)) := by
  have he1 : 1 ≤ b.factorization 47 := ((by norm_num : Nat.Prime 47).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 47) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_53_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 53 ∣ b) (hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (_hbads : BadSigHyps b) : 8042221 * 53 ^ (2 * b.factorization 53) ≤ 7890481 * sigma 1 (53 ^ (2 * b.factorization 53)) := by
  have hsqp : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 hd
  have he2 : 2 ≤ b.factorization 53 := by rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsqp; exact ((by norm_num : Nat.Prime 53).pow_dvd_iff_le_factorization hb0).mp hsqp
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 53) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_59_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 59 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (_hbads : BadSigHyps b) : 3541 * 59 ^ (2 * b.factorization 59) ≤ 3481 * sigma 1 (59 ^ (2 * b.factorization 59)) := by
  have he1 : 1 ≤ b.factorization 59 := ((by norm_num : Nat.Prime 59).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 59) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_61_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 61 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 52379047267 * 61 ^ (2 * b.factorization 61) ≤ 51520374361 * sigma 1 (61 ^ (2 * b.factorization 61)) := by
  have he1 : 1 ≤ b.factorization 61 := ((by norm_num : Nat.Prime 61).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 61 := by
    by_contra hlt
    have heqk : b.factorization 61 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (61 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 61 := by
    by_contra hlt
    have heqk : b.factorization 61 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (61 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 61), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 61) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_67_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 67 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 91828963717 * 67 ^ (2 * b.factorization 67) ≤ 90458382169 * sigma 1 (67 ^ (2 * b.factorization 67)) := by
  have he1 : 1 ≤ b.factorization 67 := ((by norm_num : Nat.Prime 67).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 67 := by
    by_contra hlt
    have heqk : b.factorization 67 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (67 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 67 := by
    by_contra hlt
    have heqk : b.factorization 67 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 761 ∣ sigma 1 (67 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 761 (by norm_num) (by norm_num) euler_bad_761 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 67) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_71_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 71 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (_hbads : BadSigHyps b) : 5113 * 71 ^ (2 * b.factorization 71) ≤ 5041 * sigma 1 (71 ^ (2 * b.factorization 71)) := by
  have he1 : 1 ≤ b.factorization 71 := ((by norm_num : Nat.Prime 71).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 71) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_73_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 73 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 28792661 * 73 ^ (2 * b.factorization 73) ≤ 28398241 * sigma 1 (73 ^ (2 * b.factorization 73)) := by
  have he1 : 1 ≤ b.factorization 73 := ((by norm_num : Nat.Prime 73).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 73 := by
    by_contra hlt
    have heqk : b.factorization 73 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (73 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 73), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 73) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_79_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 79 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 39449441 * 79 ^ (2 * b.factorization 79) ≤ 38950081 * sigma 1 (79 ^ (2 * b.factorization 79)) := by
  have he1 : 1 ≤ b.factorization 79 := ((by norm_num : Nat.Prime 79).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 79 := by
    by_contra hlt
    have heqk : b.factorization 79 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (79 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 79), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 79) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_83_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 83 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 48037081 * 83 ^ (2 * b.factorization 83) ≤ 47458321 * sigma 1 (83 ^ (2 * b.factorization 83)) := by
  have he1 : 1 ≤ b.factorization 83 := ((by norm_num : Nat.Prime 83).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 83 := by
    by_contra hlt
    have heqk : b.factorization 83 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (83 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 83), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 83) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_89_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 89 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (_hbads : BadSigHyps b) : 502628805631 * 89 ^ (2 * b.factorization 89) ≤ 496981290961 * sigma 1 (89 ^ (2 * b.factorization 89)) := by
  have he1 : 1 ≤ b.factorization 89 := ((by norm_num : Nat.Prime 89).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 89 := by
    by_contra hlt
    have heqk : b.factorization 89 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 8011 ∣ sigma 1 (89 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 89), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 8011 (by norm_num) (by norm_num) euler_bad_8011 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 89 := by
    by_contra hlt
    have heqk : b.factorization 89 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 691 ∣ sigma 1 (89 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 89), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 691 (by norm_num) (by norm_num) euler_bad_691 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 89) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_97_7 {b : ℕ} (hb0 : b ≠ 0) (hd : 97 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 6596366553508222771284124527 * 97 ^ (2 * b.factorization 97) ≤ 6528362774606076144776040769 * sigma 1 (97 ^ (2 * b.factorization 97)) := by
  have he1 : 1 ≤ b.factorization 97 := ((by norm_num : Nat.Prime 97).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 97 := by
    by_contra hlt
    have heqk : b.factorization 97 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (97 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 97 := by
    by_contra hlt
    have heqk : b.factorization 97 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (97 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 97 := by
    by_contra hlt
    have heqk : b.factorization 97 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (97 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 43 (by norm_num) (by norm_num) euler_bad_43 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 97 := by
    by_contra hlt
    have heqk : b.factorization 97 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (97 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 97 := by
    by_contra hlt
    have heqk : b.factorization 97 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 89 ∣ sigma 1 (97 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 89 (by norm_num) (by norm_num) euler_bad_89 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ b.factorization 97 := by
    by_contra hlt
    have heqk : b.factorization 97 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 53 ∣ sigma 1 (97 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 53 (by norm_num) (by norm_num) euler_bad_53 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 97) he7
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_101_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 101 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 1072135352107 * 101 ^ (2 * b.factorization 101) ≤ 1061520150601 * sigma 1 (101 ^ (2 * b.factorization 101)) := by
  have he1 : 1 ≤ b.factorization 101 := ((by norm_num : Nat.Prime 101).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 101 := by
    by_contra hlt
    have heqk : b.factorization 101 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 10303 ∣ sigma 1 (101 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 101), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 10303 (by norm_num) (by norm_num) euler_bad_10303 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 101 := by
    by_contra hlt
    have heqk : b.factorization 101 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (101 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 101), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 101) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_103_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 103 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 113654321 * 103 ^ (2 * b.factorization 103) ≤ 112550881 * sigma 1 (103 ^ (2 * b.factorization 103)) := by
  have he1 : 1 ≤ b.factorization 103 := ((by norm_num : Nat.Prime 103).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 103 := by
    by_contra hlt
    have heqk : b.factorization 103 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (103 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 103), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 103) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_107_6 {b : ℕ} (hb0 : b ≠ 0) (hd : 107 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 2273438679422717897508601 * 107 ^ (2 * b.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * b.factorization 107)) := by
  have he1 : 1 ≤ b.factorization 107 := ((by norm_num : Nat.Prime 107).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 107 := by
    by_contra hlt
    have heqk : b.factorization 107 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (107 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 107 := by
    by_contra hlt
    have heqk : b.factorization 107 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 211 ∣ sigma 1 (107 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 211 (by norm_num) (by norm_num) euler_bad_211 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 107 := by
    by_contra hlt
    have heqk : b.factorization 107 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (107 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) euler_bad_29 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 107 := by
    by_contra hlt
    have heqk : b.factorization 107 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (107 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 107 := by
    by_contra hlt
    have heqk : b.factorization 107 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (107 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 107) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_109_6 {b : ℕ} (hb0 : b ≠ 0) (hd : 109 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 2838707974206810175409941 * 109 ^ (2 * b.factorization 109) ≤ 2812664781782894485727281 * sigma 1 (109 ^ (2 * b.factorization 109)) := by
  have he1 : 1 ≤ b.factorization 109 := ((by norm_num : Nat.Prime 109).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 109 := by
    by_contra hlt
    have heqk : b.factorization 109 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (109 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 109 := by
    by_contra hlt
    have heqk : b.factorization 109 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (109 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 109 := by
    by_contra hlt
    have heqk : b.factorization 109 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 113 ∣ sigma 1 (109 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 113 (by norm_num) (by norm_num) euler_bad_113 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 109 := by
    by_contra hlt
    have heqk : b.factorization 109 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (109 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 109 := by
    by_contra hlt
    have heqk : b.factorization 109 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 9967 ∣ sigma 1 (109 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 9967 (by norm_num) (by norm_num) euler_bad_9967 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 109) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_113_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 113 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (_hbads : BadSigHyps b) : 164503141 * 113 ^ (2 * b.factorization 113) ≤ 163047361 * sigma 1 (113 ^ (2 * b.factorization 113)) := by
  have he1 : 1 ≤ b.factorization 113 := ((by norm_num : Nat.Prime 113).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 113 := by
    by_contra hlt
    have heqk : b.factorization 113 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 991 ∣ sigma 1 (113 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 113), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 991 (by norm_num) (by norm_num) euler_bad_991 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 113) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_127_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 127 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 262209281 * 127 ^ (2 * b.factorization 127) ≤ 260144641 * sigma 1 (127 ^ (2 * b.factorization 127)) := by
  have he1 : 1 ≤ b.factorization 127 := ((by norm_num : Nat.Prime 127).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 127 := by
    by_contra hlt
    have heqk : b.factorization 127 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (127 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 127), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 127) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_131_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 131 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (_hbads : BadSigHyps b) : 17293 * 131 ^ (2 * b.factorization 131) ≤ 17161 * sigma 1 (131 ^ (2 * b.factorization 131)) := by
  have he1 : 1 ≤ b.factorization 131 := ((by norm_num : Nat.Prime 131).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 131) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_137_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 137 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 2346320474383711003267 * 137 ^ (2 * b.factorization 137) ≤ 2329194047563391944849 * sigma 1 (137 ^ (2 * b.factorization 137)) := by
  have he1 : 1 ≤ b.factorization 137 := ((by norm_num : Nat.Prime 137).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 137 := by
    by_contra hlt
    have heqk : b.factorization 137 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (137 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 137), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 137 := by
    by_contra hlt
    have heqk : b.factorization 137 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 101 ∣ sigma 1 (137 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 137), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 101 (by norm_num) (by norm_num) euler_bad_101 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 137 := by
    by_contra hlt
    have heqk : b.factorization 137 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 8933 ∣ sigma 1 (137 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 137), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 8933 (by norm_num) (by norm_num) euler_bad_8933 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 137 := by
    by_contra hlt
    have heqk : b.factorization 137 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (137 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 137), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 137) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_139_7 {b : ℕ} (hb0 : b ≠ 0) (hd : 139 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 1012378509297502003316986487421 * 139 ^ (2 * b.factorization 139) ≤ 1005095210669462420559310325641 * sigma 1 (139 ^ (2 * b.factorization 139)) := by
  have he1 : 1 ≤ b.factorization 139 := ((by norm_num : Nat.Prime 139).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 139 := by
    by_contra hlt
    have heqk : b.factorization 139 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (139 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 139 := by
    by_contra hlt
    have heqk : b.factorization 139 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (139 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 41 (by norm_num) (by norm_num) euler_bad_41 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 139 := by
    by_contra hlt
    have heqk : b.factorization 139 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (139 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) euler_bad_29 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 139 := by
    by_contra hlt
    have heqk : b.factorization 139 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (139 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 139 := by
    by_contra hlt
    have heqk : b.factorization 139 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 199 ∣ sigma 1 (139 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 199 (by norm_num) (by norm_num) euler_bad_199 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ b.factorization 139 := by
    by_contra hlt
    have heqk : b.factorization 139 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 6449 ∣ sigma 1 (139 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 6449 (by norm_num) (by norm_num) euler_bad_6449 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 139) he7
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_149_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 149 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 11016462577051 * 149 ^ (2 * b.factorization 149) ≤ 10942526586601 * sigma 1 (149 ^ (2 * b.factorization 149)) := by
  have he1 : 1 ≤ b.factorization 149 := ((by norm_num : Nat.Prime 149).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 149 := by
    by_contra hlt
    have heqk : b.factorization 149 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (149 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 149), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 149 := by
    by_contra hlt
    have heqk : b.factorization 149 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 691 ∣ sigma 1 (149 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 149), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 691 (by norm_num) (by norm_num) euler_bad_691 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 149) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_151_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 151 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 11932937665657 * 151 ^ (2 * b.factorization 151) ≤ 11853911588401 * sigma 1 (151 ^ (2 * b.factorization 151)) := by
  have he1 : 1 ≤ b.factorization 151 := ((by norm_num : Nat.Prime 151).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 151 := by
    by_contra hlt
    have heqk : b.factorization 151 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (151 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 151 := by
    by_contra hlt
    have heqk : b.factorization 151 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (151 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 151) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_157_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 157 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 15072072291907 * 157 ^ (2 * b.factorization 157) ≤ 14976071831449 * sigma 1 (157 ^ (2 * b.factorization 157)) := by
  have he1 : 1 ≤ b.factorization 157 := ((by norm_num : Nat.Prime 157).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 157 := by
    by_contra hlt
    have heqk : b.factorization 157 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (157 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 157), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 157 := by
    by_contra hlt
    have heqk : b.factorization 157 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (157 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 157), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 157) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_163_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 163 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 18871143464293 * 163 ^ (2 * b.factorization 163) ≤ 18755369578009 * sigma 1 (163 ^ (2 * b.factorization 163)) := by
  have he1 : 1 ≤ b.factorization 163 := ((by norm_num : Nat.Prime 163).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 163 := by
    by_contra hlt
    have heqk : b.factorization 163 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (163 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 163), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 163 := by
    by_contra hlt
    have heqk : b.factorization 163 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (163 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 163), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 163) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_167_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 167 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (_hbads : BadSigHyps b) : 28057 * 167 ^ (2 * b.factorization 167) ≤ 27889 * sigma 1 (167 ^ (2 * b.factorization 167)) := by
  have he1 : 1 ≤ b.factorization 167 := ((by norm_num : Nat.Prime 167).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 167) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_173_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 173 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (_hbads : BadSigHyps b) : 900952861 * 173 ^ (2 * b.factorization 173) ≤ 895745041 * sigma 1 (173 ^ (2 * b.factorization 173)) := by
  have he1 : 1 ≤ b.factorization 173 := ((by norm_num : Nat.Prime 173).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 173 := by
    by_contra hlt
    have heqk : b.factorization 173 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 30103 ∣ sigma 1 (173 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 173), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 30103 (by norm_num) (by norm_num) euler_bad_30103 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 173) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_179_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 179 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 1032393241 * 179 ^ (2 * b.factorization 179) ≤ 1026625681 * sigma 1 (179 ^ (2 * b.factorization 179)) := by
  have he1 : 1 ≤ b.factorization 179 := ((by norm_num : Nat.Prime 179).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 179 := by
    by_contra hlt
    have heqk : b.factorization 179 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (179 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 179), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 179) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_181_6 {b : ℕ} (hb0 : b ≠ 0) (hd : 181 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 1243222805588133145313080453 * 181 ^ (2 * b.factorization 181) ≤ 1236354171303115835117980561 * sigma 1 (181 ^ (2 * b.factorization 181)) := by
  have he1 : 1 ≤ b.factorization 181 := ((by norm_num : Nat.Prime 181).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 181 := by
    by_contra hlt
    have heqk : b.factorization 181 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (181 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 181 := by
    by_contra hlt
    have heqk : b.factorization 181 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (181 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 181 := by
    by_contra hlt
    have heqk : b.factorization 181 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (181 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) euler_bad_29 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 181 := by
    by_contra hlt
    have heqk : b.factorization 181 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (181 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 181 := by
    by_contra hlt
    have heqk : b.factorization 181 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 727 ∣ sigma 1 (181 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 727 (by norm_num) (by norm_num) euler_bad_727 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 181) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_191_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 191 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 64955127378814706256961 * 191 ^ (2 * b.factorization 191) ≤ 64615048177878503606401 * sigma 1 (191 ^ (2 * b.factorization 191)) := by
  have he1 : 1 ≤ b.factorization 191 := ((by norm_num : Nat.Prime 191).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 191 := by
    by_contra hlt
    have heqk : b.factorization 191 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (191 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 191 := by
    by_contra hlt
    have heqk : b.factorization 191 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (191 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 191 := by
    by_contra hlt
    have heqk : b.factorization 191 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 127 ∣ sigma 1 (191 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 127 (by norm_num) (by norm_num) euler_bad_127 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 191 := by
    by_contra hlt
    have heqk : b.factorization 191 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (191 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 191) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_193_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 193 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 1394714501 * 193 ^ (2 * b.factorization 193) ≤ 1387488001 * sigma 1 (193 ^ (2 * b.factorization 193)) := by
  have he1 : 1 ≤ b.factorization 193 := ((by norm_num : Nat.Prime 193).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 193 := by
    by_contra hlt
    have heqk : b.factorization 193 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (193 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 193), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 193) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_197_6 {b : ℕ} (hb0 : b ≠ 0) (hd : 197 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 3434036198152417405310170981 * 197 ^ (2 * b.factorization 197) ≤ 3416604542324232545384738641 * sigma 1 (197 ^ (2 * b.factorization 197)) := by
  have he1 : 1 ≤ b.factorization 197 := ((by norm_num : Nat.Prime 197).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 197 := by
    by_contra hlt
    have heqk : b.factorization 197 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (197 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 197 := by
    by_contra hlt
    have heqk : b.factorization 197 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 991 ∣ sigma 1 (197 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 991 (by norm_num) (by norm_num) euler_bad_991 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 197 := by
    by_contra hlt
    have heqk : b.factorization 197 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (197 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 197 := by
    by_contra hlt
    have heqk : b.factorization 197 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (197 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 197 := by
    by_contra hlt
    have heqk : b.factorization 197 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 17117 ∣ sigma 1 (197 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 17117 (by norm_num) (by norm_num) euler_bad_17117 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 197) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_199_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 199 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 1576159601 * 199 ^ (2 * b.factorization 199) ≤ 1568239201 * sigma 1 (199 ^ (2 * b.factorization 199)) := by
  have he1 : 1 ≤ b.factorization 199 := ((by norm_num : Nat.Prime 199).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 199 := by
    by_contra hlt
    have heqk : b.factorization 199 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (199 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 199), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 199) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_211_7 {b : ℕ} (hb0 : b ≠ 0) (hd : 211 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 348351379512634183049620961282565 * 211 ^ (2 * b.factorization 211) ≤ 346700425107361035262655933030041 * sigma 1 (211 ^ (2 * b.factorization 211)) := by
  have he1 : 1 ≤ b.factorization 211 := ((by norm_num : Nat.Prime 211).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 211 := by
    by_contra hlt
    have heqk : b.factorization 211 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (211 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 211 := by
    by_contra hlt
    have heqk : b.factorization 211 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (211 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 211 := by
    by_contra hlt
    have heqk : b.factorization 211 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (211 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 211 := by
    by_contra hlt
    have heqk : b.factorization 211 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (211 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 211 := by
    by_contra hlt
    have heqk : b.factorization 211 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 2069 ∣ sigma 1 (211 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 2069 (by norm_num) (by norm_num) euler_bad_2069 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ b.factorization 211 := by
    by_contra hlt
    have heqk : b.factorization 211 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 37181 ∣ sigma 1 (211 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 37181 (by norm_num) (by norm_num) euler_bad_37181 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 211) he7
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_223_7 {b : ℕ} (hb0 : b ≠ 0) (hd : 223 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 755474780694158749482954144546273 * 223 ^ (2 * b.factorization 223) ≤ 752087001408534719216214439862209 * sigma 1 (223 ^ (2 * b.factorization 223)) := by
  have he1 : 1 ≤ b.factorization 223 := ((by norm_num : Nat.Prime 223).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 223 := by
    by_contra hlt
    have heqk : b.factorization 223 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (223 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 223 := by
    by_contra hlt
    have heqk : b.factorization 223 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (223 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 41 (by norm_num) (by norm_num) euler_bad_41 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 223 := by
    by_contra hlt
    have heqk : b.factorization 223 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (223 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) euler_bad_29 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 223 := by
    by_contra hlt
    have heqk : b.factorization 223 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (223 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 223 := by
    by_contra hlt
    have heqk : b.factorization 223 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (223 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ b.factorization 223 := by
    by_contra hlt
    have heqk : b.factorization 223 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 79 ∣ sigma 1 (223 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 223) he7
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_227_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 227 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (_hbads : BadSigHyps b) : 51757 * 227 ^ (2 * b.factorization 227) ≤ 51529 * sigma 1 (227 ^ (2 * b.factorization 227)) := by
  have he1 : 1 ≤ b.factorization 227 := ((by norm_num : Nat.Prime 227).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 227) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_229_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 229 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 2762120141 * 229 ^ (2 * b.factorization 229) ≤ 2750058481 * sigma 1 (229 ^ (2 * b.factorization 229)) := by
  have he1 : 1 ≤ b.factorization 229 := ((by norm_num : Nat.Prime 229).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 229 := by
    by_contra hlt
    have heqk : b.factorization 229 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (229 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 229), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 229) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_233_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 233 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 473616851514269191862563 * 233 ^ (2 * b.factorization 233) ≤ 471584161164422542970449 * sigma 1 (233 ^ (2 * b.factorization 233)) := by
  have he1 : 1 ≤ b.factorization 233 := ((by norm_num : Nat.Prime 233).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 233 := by
    by_contra hlt
    have heqk : b.factorization 233 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (233 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 233), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 233 := by
    by_contra hlt
    have heqk : b.factorization 233 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (233 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 233), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 233 := by
    by_contra hlt
    have heqk : b.factorization 233 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 197 ∣ sigma 1 (233 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 233), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 197 (by norm_num) (by norm_num) euler_bad_197 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 233 := by
    by_contra hlt
    have heqk : b.factorization 233 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (233 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 233), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 233) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_239_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 239 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 3276517921 * 239 ^ (2 * b.factorization 239) ≤ 3262808641 * sigma 1 (239 ^ (2 * b.factorization 239)) := by
  have he1 : 1 ≤ b.factorization 239 := ((by norm_num : Nat.Prime 239).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 239 := by
    by_contra hlt
    have heqk : b.factorization 239 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (239 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 239), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 239) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_241_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 241 ∣ b) (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 196746971621047 * 241 ^ (2 * b.factorization 241) ≤ 195930594145441 * sigma 1 (241 ^ (2 * b.factorization 241)) := by
  have he1 : 1 ≤ b.factorization 241 := ((by norm_num : Nat.Prime 241).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 241 := by
    by_contra hlt
    have heqk : b.factorization 241 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (241 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 241), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 241 := by
    by_contra hlt
    have heqk : b.factorization 241 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (241 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 241), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 241) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma elim_p4_31 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 29 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 31 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 31 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 29, 31, p5, p6}) : False := by
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gap_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 33 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 241 := (gap_241_251 hp5).resolve_right h5_cut
    have hlist := primes_33_241 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_37_3 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_41_5 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_43_2 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_47_1 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_53_2 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_59_1 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_61_3 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_67_3 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_71_1 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_73_2 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_79_2 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_83_2 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_89_3 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_97_7 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_101_3 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_103_2 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_107_6 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_109_6 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_113_2 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_127_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 5701 5711 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_5701_5711 hp6) (by norm_num) (by norm_num)
    ·
      rcases gap_2393_2399 hp6 with hle_top | hup_top
      · rcases gap_2389_2393 hp6 with hlo_p | hge_top
        ·
          have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
          have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
          have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
          have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
          have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
          have hl5 := lo_131_1 hb0 h5d hsq heq hs_e hbads
          exact close_lo7_N 2389 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
            (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
            hl0 hl1 hl2 hl3 hl4 hl5 hlo_p (by norm_num)
        · have hp6_eq : p6 = 2393 := le_antisymm hle_top hge_top
          by_cases hf_3 : b.factorization 29 = 2
          · by_cases hf_5 : b.factorization 131 = 1
            ·
              obtain ⟨hbsq, hs0⟩ := factor_b7 hb0 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
              have hb_ge : ∀ (p : ℕ), p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun _ hp hm => (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hm)
              have he0 := hb_ge 7 (by norm_num) (by rw [hpf]; simp)
              have he1 := hb_ge 11 (by norm_num) (by rw [hpf]; simp)
              have he2 := hb_ge 13 (by norm_num) (by rw [hpf]; simp)
              have he3 := hb_ge 29 (by norm_num) (by rw [hpf]; simp)
              have he4 := hb_ge 31 (by norm_num) (by rw [hpf]; simp)
              have he5 := hb_ge 131 (by norm_num) (by rw [hpf]; simp)
              have he6 := hb_ge p6 hp6 (by rw [hpf]; simp)
              have hu0 := up_mono (p := 7) (e := b.factorization 7) (M := 7) (by norm_num) (by norm_num) le_rfl
              have hu1 := up_mono (p := 11) (e := b.factorization 11) (M := 11) (by norm_num) (by norm_num) le_rfl
              have hu2 := up_mono (p := 13) (e := b.factorization 13) (M := 13) (by norm_num) (by norm_num) le_rfl
              have hu3 := up_exact2_b (by norm_num : Nat.Prime 29) hf_3
              have hu4 := up_mono (p := 31) (e := b.factorization 31) (M := 31) (by norm_num) (by norm_num) le_rfl
              have hu5 := up_exact1_b (by norm_num : Nat.Prime 131) hf_5
              have hu6 := up_mono (e := b.factorization p6) hp6 (by norm_num) hge_top
              have hU := up_step (up_step (up_step (up_step (up_step (up_step hu0 hu1) hu2) hu3) hu4) hu5) hu6
              rw [← hbsq, ← hs0] at hU
              have h0p : 7 - 1 < 7 ^ (2 * b.factorization 7) := lt_of_lt_of_le (Nat.sub_lt (by norm_num) zero_lt_one) (Nat.le_self_pow (by linarith only [he0]) 7)
              have h1p : 11 - 1 ≤ 11 ^ (2 * b.factorization 11) := le_trans (Nat.sub_le 11 1) (Nat.le_self_pow (by linarith only [he1]) 11)
              have h2p : 13 - 1 ≤ 13 ^ (2 * b.factorization 13) := le_trans (Nat.sub_le 13 1) (Nat.le_self_pow (by linarith only [he2]) 13)
              have h3p : 29 ^ 4 ≤ 29 ^ (2 * b.factorization 29) := by rw [hf_3]
              have h4p : 31 - 1 ≤ 31 ^ (2 * b.factorization 31) := le_trans (Nat.sub_le 31 1) (Nat.le_self_pow (by linarith only [he4]) 31)
              have h5p : 131 ^ 2 ≤ 131 ^ (2 * b.factorization 131) := by rw [hf_5]
              have h6p : 2393 - 1 ≤ p6 ^ (2 * b.factorization p6) := le_trans (Nat.sub_le 2393 1) (le_trans hge_top (Nat.le_self_pow (by linarith only [he6]) p6))
              have hDb : (7 - 1) * (11 - 1) * (13 - 1) * (29 ^ 4) * (31 - 1) * (131 ^ 2) * (2393 - 1) < b ^ 2 := by
                rw [hbsq]
                exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h0p h1p (pow_pos (by norm_num) _)) h2p (pow_pos (by norm_num) _)) h3p (pow_pos (by norm_num) _)) h4p (pow_pos (by norm_num) _)) h5p (pow_pos (by norm_num) _)) h6p (pow_pos hp6.pos _)
              exact elim_upper3 heq hb0 hDb hU (by norm_num)
            ·
              have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
              have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
              have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
              have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
              have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
              have hl5 := lo_exact2_b hb0 (by norm_num : Nat.Prime 131) h5d hf_5
              exact close_mono_b7 2393 2399 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
                (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl0 hl1 hl2 hl3 hl4 hl5 (Or.inl hle_top) (by norm_num) (by norm_num)
          ·
            have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
            have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
            have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
            have hl3 := lo_exact3_b hb0 (by norm_num : Nat.Prime 29) (by rw [show (29 ^ 2 : ℕ) = 841 by norm_num]; exact hsq.2.2.2.1 h3d) hf_3
            have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
            have hl5 := lo_131_1 hb0 h5d hsq heq hs_e hbads
            exact close_mono_b7 2393 2399 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
              (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl0 hl1 hl2 hl3 hl4 hl5 (Or.inl hle_top) (by norm_num) (by norm_num)
      · exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hup_top (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_137_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 1321 1327 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1321_1327 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_139_7 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 1163 1171 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1163_1171 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_149_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 743 751 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_743_751 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_151_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 691 701 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_691_701 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_157_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 587 593 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_587_593 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_163_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 509 521 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_509_521 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_167_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 479 487 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_479_487 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_173_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 433 439 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_433_439 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_179_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 401 409 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_401_409 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_181_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 389 397 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_389_397 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_191_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 353 359 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_353_359 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_193_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 347 349 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_347_349 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_197_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 331 337 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_331_337 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_199_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 317 331 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_317_331 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_211_7 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 293 307 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_293_307 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_223_7 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 277 281 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_277_281 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_227_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 271 277 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_271_277 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_229_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 269 271 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_269_271 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_233_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 263 269 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_263_269 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_239_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 257 263 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_257_263 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_31_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_241_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 251 257 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_251_257 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_37 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 29 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 37 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 37 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 29, 37, p5, p6}) : False := by
  by_cases h5_cut : 149 ≤ p5
  · have h6_cut : 151 ≤ p6 := (gap_149_151 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 39 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 139 := (gap_139_149 hp5).resolve_right h5_cut
    have hlist := primes_39_139 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_41_5 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_43_2 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_47_1 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_53_2 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_59_1 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_61_3 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_67_3 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_71_1 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_73_2 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_79_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 1361 1367 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1361_1367 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_83_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 739 743 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_739_743 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_89_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 457 461 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_457_461 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_97_7 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 317 331 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_317_331 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_101_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 283 293 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_283_293 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_103_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 269 271 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_269_271 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_107_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 241 251 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_241_251 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_109_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 233 239 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_113_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 211 223 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_127_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 179 181 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_179_181 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_131_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 167 173 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_167_173 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_137_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 163 167 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_163_167 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_37_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_139_7 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 157 163 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_157_163 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_41 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 29 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 41 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 41 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 29, 41, p5, p6}) : False := by
  by_cases h5_cut : 127 ≤ p5
  · have h6_cut : 131 ≤ p6 := (gap_127_131 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 43 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 113 := (gap_113_127 hp5).resolve_right h5_cut
    have hlist := primes_43_113 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_43_2 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_47_1 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_53_2 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_59_1 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_61_3 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_67_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 877 881 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_877_881 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_71_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 499 503 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_499_503 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_73_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 419 421 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_419_421 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_79_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 283 293 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_283_293 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_83_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 241 251 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_241_251 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_89_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 199 211 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_97_7 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 167 173 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_167_173 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_101_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 157 163 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_157_163 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_103_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 151 157 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_151_157 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_107_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 139 149 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_139_149 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_109_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 139 149 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_139_149 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_41_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_113_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 137 139 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_137_139 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_43 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 29 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 43 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 43 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 29, 43, p5, p6}) : False := by
  by_cases h5_cut : 113 ≤ p5
  · have h6_cut : 127 ≤ p6 := (gap_113_127 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 45 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 109 := (gap_109_113 hp5).resolve_right h5_cut
    have hlist := primes_45_109 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_47_1 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_53_2 hb0 h5d hsq heq hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      by_cases hf_5 : b.factorization 59 = 1
      · rcases gap_3989_4001 hp6 with hlo_s | hup_s
        ·
          have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
          have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
          have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
          have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
          have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
          have hl5 := lo_59_1 hb0 h5d hsq heq hs_e hbads
          exact close_lo7_N 3989 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
            (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
            hl0 hl1 hl2 hl3 hl4 hl5 hlo_s (by norm_num)
        ·
          obtain ⟨hbsq, hs0⟩ := factor_b7 hb0 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
          have hb_ge : ∀ (p : ℕ), p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun _ hp hm => (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hm)
          have he0 := hb_ge 7 (by norm_num) (by rw [hpf]; simp)
          have he1 := hb_ge 11 (by norm_num) (by rw [hpf]; simp)
          have he2 := hb_ge 13 (by norm_num) (by rw [hpf]; simp)
          have he3 := hb_ge 29 (by norm_num) (by rw [hpf]; simp)
          have he4 := hb_ge 43 (by norm_num) (by rw [hpf]; simp)
          have he5 := hb_ge 59 (by norm_num) (by rw [hpf]; simp)
          have he6 := hb_ge p6 hp6 (by rw [hpf]; simp)
          have hu0 := up_mono (p := 7) (e := b.factorization 7) (M := 7) (by norm_num) (by norm_num) le_rfl
          have hu1 := up_mono (p := 11) (e := b.factorization 11) (M := 11) (by norm_num) (by norm_num) le_rfl
          have hu2 := up_mono (p := 13) (e := b.factorization 13) (M := 13) (by norm_num) (by norm_num) le_rfl
          have hu3 := up_mono (p := 29) (e := b.factorization 29) (M := 29) (by norm_num) (by norm_num) le_rfl
          have hu4 := up_mono (p := 43) (e := b.factorization 43) (M := 43) (by norm_num) (by norm_num) le_rfl
          have hu5 := up_exact1_b (by norm_num : Nat.Prime 59) hf_5
          have hu6 := up_mono (e := b.factorization p6) hp6 (by norm_num) hup_s
          have hU := up_step (up_step (up_step (up_step (up_step (up_step hu0 hu1) hu2) hu3) hu4) hu5) hu6
          rw [← hbsq, ← hs0] at hU
          have h0p : 7 - 1 < 7 ^ (2 * b.factorization 7) := lt_of_lt_of_le (Nat.sub_lt (by norm_num) zero_lt_one) (Nat.le_self_pow (by linarith only [he0]) 7)
          have h1p : 11 - 1 ≤ 11 ^ (2 * b.factorization 11) := le_trans (Nat.sub_le 11 1) (Nat.le_self_pow (by linarith only [he1]) 11)
          have h2p : 13 - 1 ≤ 13 ^ (2 * b.factorization 13) := le_trans (Nat.sub_le 13 1) (Nat.le_self_pow (by linarith only [he2]) 13)
          have h3p : 29 - 1 ≤ 29 ^ (2 * b.factorization 29) := le_trans (Nat.sub_le 29 1) (Nat.le_self_pow (by linarith only [he3]) 29)
          have h4p : 43 - 1 ≤ 43 ^ (2 * b.factorization 43) := le_trans (Nat.sub_le 43 1) (Nat.le_self_pow (by linarith only [he4]) 43)
          have h5p : 59 ^ 2 ≤ 59 ^ (2 * b.factorization 59) := by rw [hf_5]
          have h6p : 4001 - 1 ≤ p6 ^ (2 * b.factorization p6) := le_trans (Nat.sub_le 4001 1) (le_trans hup_s (Nat.le_self_pow (by linarith only [he6]) p6))
          have hDb : (7 - 1) * (11 - 1) * (13 - 1) * (29 - 1) * (43 - 1) * (59 ^ 2) * (4001 - 1) < b ^ 2 := by
            rw [hbsq]
            exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h0p h1p (pow_pos (by norm_num) _)) h2p (pow_pos (by norm_num) _)) h3p (pow_pos (by norm_num) _)) h4p (pow_pos (by norm_num) _)) h5p (pow_pos (by norm_num) _)) h6p (pow_pos hp6.pos _)
          exact elim_upper3 heq hb0 hDb hU (by norm_num)
      ·
        have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
        have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
        have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
        have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
        have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
        have hl5 := lo_exact2_b hb0 (by norm_num : Nat.Prime 59) h5d hf_5
        exact close_mono_b7 4073 4079 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
          (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl0 hl1 hl2 hl3 hl4 hl5 (gap_4073_4079 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_61_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 1231 1237 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1231_1237 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_67_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 433 439 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_433_439 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_71_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 317 331 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_317_331 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_73_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 281 283 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_281_283 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_79_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 211 223 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_83_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 191 193 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_191_193 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_89_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 163 167 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_163_167 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_97_7 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 139 149 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_139_149 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_101_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 131 137 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_131_137 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_103_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 131 137 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_131_137 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_107_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 113 127 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_113_127 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_43_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_109_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 113 127 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_113_127 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_47 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 29 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 47 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 47 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 29, 47, p5, p6}) : False := by
  by_cases h5_cut : 103 ≤ p5
  · have h6_cut : 107 ≤ p6 := (gap_103_107 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 49 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 101 := (gap_101_103 hp5).resolve_right h5_cut
    have hlist := primes_49_101 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      by_cases hf_4 : b.factorization 47 = 1
      · rcases gap_3067_3079 hp6 with hlo_s | hup_s
        ·
          have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
          have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
          have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
          have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
          have hl4 := lo_47_1 hb0 h4d hsq heq hs_e hbads
          have hl5 := lo_53_2 hb0 h5d hsq heq hs_e hbads
          exact close_lo7_N 3067 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
            (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
            hl0 hl1 hl2 hl3 hl4 hl5 hlo_s (by norm_num)
        ·
          obtain ⟨hbsq, hs0⟩ := factor_b7 hb0 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
          have hb_ge : ∀ (p : ℕ), p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun _ hp hm => (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hm)
          have he0 := hb_ge 7 (by norm_num) (by rw [hpf]; simp)
          have he1 := hb_ge 11 (by norm_num) (by rw [hpf]; simp)
          have he2 := hb_ge 13 (by norm_num) (by rw [hpf]; simp)
          have he3 := hb_ge 29 (by norm_num) (by rw [hpf]; simp)
          have he4 := hb_ge 47 (by norm_num) (by rw [hpf]; simp)
          have he5 := hb_ge 53 (by norm_num) (by rw [hpf]; simp)
          have he6 := hb_ge p6 hp6 (by rw [hpf]; simp)
          have hu0 := up_mono (p := 7) (e := b.factorization 7) (M := 7) (by norm_num) (by norm_num) le_rfl
          have hu1 := up_mono (p := 11) (e := b.factorization 11) (M := 11) (by norm_num) (by norm_num) le_rfl
          have hu2 := up_mono (p := 13) (e := b.factorization 13) (M := 13) (by norm_num) (by norm_num) le_rfl
          have hu3 := up_mono (p := 29) (e := b.factorization 29) (M := 29) (by norm_num) (by norm_num) le_rfl
          have hu4 := up_exact1_b (by norm_num : Nat.Prime 47) hf_4
          have hu5 := up_mono (p := 53) (e := b.factorization 53) (M := 53) (by norm_num) (by norm_num) le_rfl
          have hu6 := up_mono (e := b.factorization p6) hp6 (by norm_num) hup_s
          have hU := up_step (up_step (up_step (up_step (up_step (up_step hu0 hu1) hu2) hu3) hu4) hu5) hu6
          rw [← hbsq, ← hs0] at hU
          have h0p : 7 - 1 < 7 ^ (2 * b.factorization 7) := lt_of_lt_of_le (Nat.sub_lt (by norm_num) zero_lt_one) (Nat.le_self_pow (by linarith only [he0]) 7)
          have h1p : 11 - 1 ≤ 11 ^ (2 * b.factorization 11) := le_trans (Nat.sub_le 11 1) (Nat.le_self_pow (by linarith only [he1]) 11)
          have h2p : 13 - 1 ≤ 13 ^ (2 * b.factorization 13) := le_trans (Nat.sub_le 13 1) (Nat.le_self_pow (by linarith only [he2]) 13)
          have h3p : 29 - 1 ≤ 29 ^ (2 * b.factorization 29) := le_trans (Nat.sub_le 29 1) (Nat.le_self_pow (by linarith only [he3]) 29)
          have h4p : 47 ^ 2 ≤ 47 ^ (2 * b.factorization 47) := by rw [hf_4]
          have h5p : 53 - 1 ≤ 53 ^ (2 * b.factorization 53) := le_trans (Nat.sub_le 53 1) (Nat.le_self_pow (by linarith only [he5]) 53)
          have h6p : 3079 - 1 ≤ p6 ^ (2 * b.factorization p6) := le_trans (Nat.sub_le 3079 1) (le_trans hup_s (Nat.le_self_pow (by linarith only [he6]) p6))
          have hDb : (7 - 1) * (11 - 1) * (13 - 1) * (29 - 1) * (47 ^ 2) * (53 - 1) * (3079 - 1) < b ^ 2 := by
            rw [hbsq]
            exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h0p h1p (pow_pos (by norm_num) _)) h2p (pow_pos (by norm_num) _)) h3p (pow_pos (by norm_num) _)) h4p (pow_pos (by norm_num) _)) h5p (pow_pos (by norm_num) _)) h6p (pow_pos hp6.pos _)
          exact elim_upper3 heq hb0 hDb hU (by norm_num)
      ·
        have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
        have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
        have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
        have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
        have hl4 := lo_exact2_b hb0 (by norm_num : Nat.Prime 47) h4d hf_4
        have hl5 := lo_53_2 hb0 h5d hsq heq hs_e hbads
        exact close_mono_b7 3163 3167 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
          (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl0 hl1 hl2 hl3 hl4 hl5 (gap_3163_3167 hp6) (by norm_num) (by norm_num)
    ·
      rcases gap_439_443 hp6 with hle_top | hup_top
      · rcases gap_433_439 hp6 with hlo_p | hge_top
        ·
          have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
          have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
          have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
          have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
          have hl4 := lo_47_1 hb0 h4d hsq heq hs_e hbads
          have hl5 := lo_59_1 hb0 h5d hsq heq hs_e hbads
          exact close_lo7_N 433 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
            (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
            hl0 hl1 hl2 hl3 hl4 hl5 hlo_p (by norm_num)
        · have hp6_eq : p6 = 439 := le_antisymm hle_top hge_top
          by_cases hf_4 : b.factorization 47 = 1
          · by_cases hf_5 : b.factorization 59 = 1
            ·
              obtain ⟨hbsq, hs0⟩ := factor_b7 hb0 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
              have hb_ge : ∀ (p : ℕ), p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun _ hp hm => (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hm)
              have he0 := hb_ge 7 (by norm_num) (by rw [hpf]; simp)
              have he1 := hb_ge 11 (by norm_num) (by rw [hpf]; simp)
              have he2 := hb_ge 13 (by norm_num) (by rw [hpf]; simp)
              have he3 := hb_ge 29 (by norm_num) (by rw [hpf]; simp)
              have he4 := hb_ge 47 (by norm_num) (by rw [hpf]; simp)
              have he5 := hb_ge 59 (by norm_num) (by rw [hpf]; simp)
              have he6 := hb_ge p6 hp6 (by rw [hpf]; simp)
              have hu0 := up_mono (p := 7) (e := b.factorization 7) (M := 7) (by norm_num) (by norm_num) le_rfl
              have hu1 := up_mono (p := 11) (e := b.factorization 11) (M := 11) (by norm_num) (by norm_num) le_rfl
              have hu2 := up_mono (p := 13) (e := b.factorization 13) (M := 13) (by norm_num) (by norm_num) le_rfl
              have hu3 := up_mono (p := 29) (e := b.factorization 29) (M := 29) (by norm_num) (by norm_num) le_rfl
              have hu4 := up_exact1_b (by norm_num : Nat.Prime 47) hf_4
              have hu5 := up_exact1_b (by norm_num : Nat.Prime 59) hf_5
              have hu6 := up_mono (e := b.factorization p6) hp6 (by norm_num) hge_top
              have hU := up_step (up_step (up_step (up_step (up_step (up_step hu0 hu1) hu2) hu3) hu4) hu5) hu6
              rw [← hbsq, ← hs0] at hU
              have h0p : 7 - 1 < 7 ^ (2 * b.factorization 7) := lt_of_lt_of_le (Nat.sub_lt (by norm_num) zero_lt_one) (Nat.le_self_pow (by linarith only [he0]) 7)
              have h1p : 11 - 1 ≤ 11 ^ (2 * b.factorization 11) := le_trans (Nat.sub_le 11 1) (Nat.le_self_pow (by linarith only [he1]) 11)
              have h2p : 13 - 1 ≤ 13 ^ (2 * b.factorization 13) := le_trans (Nat.sub_le 13 1) (Nat.le_self_pow (by linarith only [he2]) 13)
              have h3p : 29 - 1 ≤ 29 ^ (2 * b.factorization 29) := le_trans (Nat.sub_le 29 1) (Nat.le_self_pow (by linarith only [he3]) 29)
              have h4p : 47 ^ 2 ≤ 47 ^ (2 * b.factorization 47) := by rw [hf_4]
              have h5p : 59 ^ 2 ≤ 59 ^ (2 * b.factorization 59) := by rw [hf_5]
              have h6p : 439 - 1 ≤ p6 ^ (2 * b.factorization p6) := le_trans (Nat.sub_le 439 1) (le_trans hge_top (Nat.le_self_pow (by linarith only [he6]) p6))
              have hDb : (7 - 1) * (11 - 1) * (13 - 1) * (29 - 1) * (47 ^ 2) * (59 ^ 2) * (439 - 1) < b ^ 2 := by
                rw [hbsq]
                exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h0p h1p (pow_pos (by norm_num) _)) h2p (pow_pos (by norm_num) _)) h3p (pow_pos (by norm_num) _)) h4p (pow_pos (by norm_num) _)) h5p (pow_pos (by norm_num) _)) h6p (pow_pos hp6.pos _)
              exact elim_upper3 heq hb0 hDb hU (by norm_num)
            ·
              have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
              have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
              have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
              have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
              have hl4 := lo_47_1 hb0 h4d hsq heq hs_e hbads
              have hl5 := lo_exact2_b hb0 (by norm_num : Nat.Prime 59) h5d hf_5
              exact close_mono_b7 439 443 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
                (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl0 hl1 hl2 hl3 hl4 hl5 (Or.inl hle_top) (by norm_num) (by norm_num)
          ·
            have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
            have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
            have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
            have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
            have hl4 := lo_exact2_b hb0 (by norm_num : Nat.Prime 47) h4d hf_4
            have hl5 := lo_59_1 hb0 h5d hsq heq hs_e hbads
            exact close_mono_b7 439 443 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
              (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl0 hl1 hl2 hl3 hl4 hl5 (Or.inl hle_top) (by norm_num) (by norm_num)
      · exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hup_top (by norm_num)
    ·
      by_cases hf_4 : b.factorization 47 = 1
      · rcases gap_349_353 hp6 with hlo_s | hup_s
        ·
          have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
          have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
          have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
          have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
          have hl4 := lo_47_1 hb0 h4d hsq heq hs_e hbads
          have hl5 := lo_61_3 hb0 h5d hsq heq hs_e hbads
          exact close_lo7_N 349 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
            (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
            hl0 hl1 hl2 hl3 hl4 hl5 hlo_s (by norm_num)
        ·
          obtain ⟨hbsq, hs0⟩ := factor_b7 hb0 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
          have hb_ge : ∀ (p : ℕ), p.Prime → p ∈ b.primeFactors → 1 ≤ b.factorization p := fun _ hp hm => (hp.dvd_iff_one_le_factorization hb0).mp (Nat.dvd_of_mem_primeFactors hm)
          have he0 := hb_ge 7 (by norm_num) (by rw [hpf]; simp)
          have he1 := hb_ge 11 (by norm_num) (by rw [hpf]; simp)
          have he2 := hb_ge 13 (by norm_num) (by rw [hpf]; simp)
          have he3 := hb_ge 29 (by norm_num) (by rw [hpf]; simp)
          have he4 := hb_ge 47 (by norm_num) (by rw [hpf]; simp)
          have he5 := hb_ge 61 (by norm_num) (by rw [hpf]; simp)
          have he6 := hb_ge p6 hp6 (by rw [hpf]; simp)
          have hu0 := up_mono (p := 7) (e := b.factorization 7) (M := 7) (by norm_num) (by norm_num) le_rfl
          have hu1 := up_mono (p := 11) (e := b.factorization 11) (M := 11) (by norm_num) (by norm_num) le_rfl
          have hu2 := up_mono (p := 13) (e := b.factorization 13) (M := 13) (by norm_num) (by norm_num) le_rfl
          have hu3 := up_mono (p := 29) (e := b.factorization 29) (M := 29) (by norm_num) (by norm_num) le_rfl
          have hu4 := up_exact1_b (by norm_num : Nat.Prime 47) hf_4
          have hu5 := up_mono (p := 61) (e := b.factorization 61) (M := 61) (by norm_num) (by norm_num) le_rfl
          have hu6 := up_mono (e := b.factorization p6) hp6 (by norm_num) hup_s
          have hU := up_step (up_step (up_step (up_step (up_step (up_step hu0 hu1) hu2) hu3) hu4) hu5) hu6
          rw [← hbsq, ← hs0] at hU
          have h0p : 7 - 1 < 7 ^ (2 * b.factorization 7) := lt_of_lt_of_le (Nat.sub_lt (by norm_num) zero_lt_one) (Nat.le_self_pow (by linarith only [he0]) 7)
          have h1p : 11 - 1 ≤ 11 ^ (2 * b.factorization 11) := le_trans (Nat.sub_le 11 1) (Nat.le_self_pow (by linarith only [he1]) 11)
          have h2p : 13 - 1 ≤ 13 ^ (2 * b.factorization 13) := le_trans (Nat.sub_le 13 1) (Nat.le_self_pow (by linarith only [he2]) 13)
          have h3p : 29 - 1 ≤ 29 ^ (2 * b.factorization 29) := le_trans (Nat.sub_le 29 1) (Nat.le_self_pow (by linarith only [he3]) 29)
          have h4p : 47 ^ 2 ≤ 47 ^ (2 * b.factorization 47) := by rw [hf_4]
          have h5p : 61 - 1 ≤ 61 ^ (2 * b.factorization 61) := le_trans (Nat.sub_le 61 1) (Nat.le_self_pow (by linarith only [he5]) 61)
          have h6p : 353 - 1 ≤ p6 ^ (2 * b.factorization p6) := le_trans (Nat.sub_le 353 1) (le_trans hup_s (Nat.le_self_pow (by linarith only [he6]) p6))
          have hDb : (7 - 1) * (11 - 1) * (13 - 1) * (29 - 1) * (47 ^ 2) * (61 - 1) * (353 - 1) < b ^ 2 := by
            rw [hbsq]
            exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h0p h1p (pow_pos (by norm_num) _)) h2p (pow_pos (by norm_num) _)) h3p (pow_pos (by norm_num) _)) h4p (pow_pos (by norm_num) _)) h5p (pow_pos (by norm_num) _)) h6p (pow_pos hp6.pos _)
          exact elim_upper3 heq hb0 hDb hU (by norm_num)
      ·
        have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
        have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
        have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
        have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
        have hl4 := lo_exact2_b hb0 (by norm_num : Nat.Prime 47) h4d hf_4
        have hl5 := lo_61_3 hb0 h5d hsq heq hs_e hbads
        exact close_mono_b7 353 359 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
          (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl0 hl1 hl2 hl3 hl4 hl5 (gap_353_359 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_47_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_67_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 229 233 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_229_233 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_47_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_71_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 193 197 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_193_197 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_47_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_73_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 179 181 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_179_181 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_47_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_79_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 151 157 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_151_157 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_47_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_83_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 137 139 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_137_139 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_47_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_89_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 113 127 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_113_127 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_47_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_97_7 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 109 113 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_109_113 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
      have hl3 := lo_29_2 hb0 h3d hsq heq hs_e hbads
      have hl4 := lo_47_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_101_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 103 107 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_103_107 hp6) (by norm_num) (by norm_num)

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro b hodd h3b h5b hc7 h49 h11d h13d h121 h169 h17n h19n h23n h29d hor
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
  have hp3_eq : p3 = 29 := by
    have hm : 29 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h29d, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : p3 ≤ 29 := by rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h34, h45, h56]
    have hp3_o := hodd_p hp3 h3d
    have hge29 : 29 ≤ p3 := by
      by_contra hlt; push Not at hlt
      interval_cases p3 <;> first | exact h17n h3d | exact h19n h3d | exact h23n h3d | exact absurd hp3_o (by decide) | exact absurd hp3 (by norm_num) | omega
    exact le_antisymm hle hge29
  subst hp3_eq
  have hge31 : ∀ q : ℕ, q.Prime → 29 < q → q ∣ b → 31 ≤ q := by
    intro q hqp hq29 hqd
    have hqo := hodd_p hqp hqd
    omega
  have hp4_le : p4 ≤ 47 := by
    rcases hor with h31 | h43 | h47
    · have hm : 31 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h31, hb0⟩
      rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h45, h56]
    · have hm : 43 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h43, hb0⟩
      rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h45, h56]
    · have hm : 47 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h47, hb0⟩
      rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h45, h56]
  have hp4_ge : 31 ≤ p4 := hge31 p4 hp4 h34 h4d
  have hp4_list := primes_31_47 hp4_ge hp4_le hp4
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
  rcases hp4_list with rfl | rfl | rfl | rfl | rfl
  · exact elim_p4_31 hb0 h49 h121 h169 h29d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
  · exact elim_p4_37 hb0 h49 h121 h169 h29d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
  · exact elim_p4_41 hb0 h49 h121 h169 h29d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
  · exact elim_p4_43 hb0 h49 h121 h169 h29d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
  · exact elim_p4_47 hb0 h49 h121 h169 h29d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf

