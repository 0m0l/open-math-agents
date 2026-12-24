import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Eliminating `137 ≤ p₄` in `49 ∣ b, 121 ∣ b, 169 ∣ b, 17 ∣ b` and splitting `19 ≤ p₄ ≤ 131`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1`:
1. Completely eliminates `p₄ ≥ 137` (`p₄ ∈ {137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191}` and `p₄ ≥ 193`).
2. Splits `19 ≤ p₄ ≤ 131` into `H1` (`19 ≤ p₄ ≤ 53`), `H2` (`59 ≤ p₄ ≤ 89`), and `H3` (`97 ≤ p₄ ≤ 131`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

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

private lemma gap_193_197 {q : ℕ} (hq : q.Prime) : q ≤ 193 ∨ 197 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_197_199 {q : ℕ} (hq : q.Prime) : q ≤ 197 ∨ 199 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_199_211 {q : ℕ} (hq : q.Prime) : q ≤ 199 ∨ 211 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_211_223 {q : ℕ} (hq : q.Prime) : q ≤ 211 ∨ 223 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_223_227 {q : ℕ} (hq : q.Prime) : q ≤ 223 ∨ 227 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_227_229 {q : ℕ} (hq : q.Prime) : q ≤ 227 ∨ 229 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_229_233 {q : ℕ} (hq : q.Prime) : q ≤ 229 ∨ 233 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_233_239 {q : ℕ} (hq : q.Prime) : q ≤ 233 ∨ 239 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_239_241 {q : ℕ} (hq : q.Prime) : q ≤ 239 ∨ 241 ≤ q := by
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

private lemma gap_349_353 {q : ℕ} (hq : q.Prime) : q ≤ 349 ∨ 353 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_353_359 {q : ℕ} (hq : q.Prime) : q ≤ 353 ∨ 359 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_359_367 {q : ℕ} (hq : q.Prime) : q ≤ 359 ∨ 367 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_367_373 {q : ℕ} (hq : q.Prime) : q ≤ 367 ∨ 373 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_383_389 {q : ℕ} (hq : q.Prime) : q ≤ 383 ∨ 389 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_389_397 {q : ℕ} (hq : q.Prime) : q ≤ 389 ∨ 397 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_397_401 {q : ℕ} (hq : q.Prime) : q ≤ 397 ∨ 401 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_401_409 {q : ℕ} (hq : q.Prime) : q ≤ 401 ∨ 409 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_409_419 {q : ℕ} (hq : q.Prime) : q ≤ 409 ∨ 419 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_431_433 {q : ℕ} (hq : q.Prime) : q ≤ 431 ∨ 433 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_433_439 {q : ℕ} (hq : q.Prime) : q ≤ 433 ∨ 439 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_449_457 {q : ℕ} (hq : q.Prime) : q ≤ 449 ∨ 457 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_467_479 {q : ℕ} (hq : q.Prime) : q ≤ 467 ∨ 479 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_499_503 {q : ℕ} (hq : q.Prime) : q ≤ 499 ∨ 503 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_509_521 {q : ℕ} (hq : q.Prime) : q ≤ 509 ∨ 521 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_523_541 {q : ℕ} (hq : q.Prime) : q ≤ 523 ∨ 541 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_577_587 {q : ℕ} (hq : q.Prime) : q ≤ 577 ∨ 587 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_617_619 {q : ℕ} (hq : q.Prime) : q ≤ 617 ∨ 619 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_677_683 {q : ℕ} (hq : q.Prime) : q ≤ 677 ∨ 683 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_719_727 {q : ℕ} (hq : q.Prime) : q ≤ 719 ∨ 727 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_727_733 {q : ℕ} (hq : q.Prime) : q ≤ 727 ∨ 733 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_773_787 {q : ℕ} (hq : q.Prime) : q ≤ 773 ∨ 787 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1259_1277 {q : ℕ} (hq : q.Prime) : q ≤ 1259 ∨ 1277 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma primes_139_164 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 164) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_165_190 {q : ℕ} (h1 : 165 ≤ q) (h2 : q ≤ 190) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_139_190 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 190) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 164
  · have h := primes_139_164 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_165_190 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_191_216 {q : ℕ} (h1 : 191 ≤ q) (h2 : q ≤ 216) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_217_241 {q : ℕ} (h1 : 217 ≤ q) (h2 : q ≤ 241) (hq : q.Prime) :
    q ∈ ({223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_191_241 {q : ℕ} (h1 : 191 ≤ q) (h2 : q ≤ 241) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  by_cases hm : q ≤ 216
  · have h := primes_191_216 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_217_241 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_139_241 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 241) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  by_cases hm : q ≤ 190
  · have h := primes_139_190 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_191_241 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_141_166 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 166) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_167_191 {q : ℕ} (h1 : 167 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181, 191} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_191 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173, 179, 181, 191} : Finset ℕ) := by
  by_cases hm : q ≤ 166
  · have h := primes_141_166 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_167_191 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_192_216 {q : ℕ} (h1 : 192 ≤ q) (h2 : q ≤ 216) (hq : q.Prime) :
    q ∈ ({193, 197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_192_241 {q : ℕ} (h1 : 192 ≤ q) (h2 : q ≤ 241) (hq : q.Prime) :
    q ∈ ({193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  by_cases hm : q ≤ 216
  · have h := primes_192_216 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_217_241 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_141_241 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 241) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  by_cases hm : q ≤ 191
  · have h := primes_141_191 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_192_241 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_151_170 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 170) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_171_190 {q : ℕ} (h1 : 171 ≤ q) (h2 : q ≤ 190) (hq : q.Prime) :
    q ∈ ({173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_151_190 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 190) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 170
  · have h := primes_151_170 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_171_190 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_191_210 {q : ℕ} (h1 : 191 ≤ q) (h2 : q ≤ 210) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_211_229 {q : ℕ} (h1 : 211 ≤ q) (h2 : q ≤ 229) (hq : q.Prime) :
    q ∈ ({211, 223, 227, 229} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_191_229 {q : ℕ} (h1 : 191 ≤ q) (h2 : q ≤ 229) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211, 223, 227, 229} : Finset ℕ) := by
  by_cases hm : q ≤ 210
  · have h := primes_191_210 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_211_229 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_151_229 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 229) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229} : Finset ℕ) := by
  by_cases hm : q ≤ 190
  · have h := primes_151_190 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_191_229 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_153_171 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 171) (hq : q.Prime) :
    q ∈ ({157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_172_190 {q : ℕ} (h1 : 172 ≤ q) (h2 : q ≤ 190) (hq : q.Prime) :
    q ∈ ({173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_153_190 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 190) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 171
  · have h := primes_153_171 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_172_190 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_191_209 {q : ℕ} (h1 : 191 ≤ q) (h2 : q ≤ 209) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_210_227 {q : ℕ} (h1 : 210 ≤ q) (h2 : q ≤ 227) (hq : q.Prime) :
    q ∈ ({211, 223, 227} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_191_227 {q : ℕ} (h1 : 191 ≤ q) (h2 : q ≤ 227) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211, 223, 227} : Finset ℕ) := by
  by_cases hm : q ≤ 209
  · have h := primes_191_209 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_210_227 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_153_227 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 227) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227} : Finset ℕ) := by
  by_cases hm : q ≤ 190
  · have h := primes_153_190 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_191_227 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_159_185 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 185) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_186_211 {q : ℕ} (h1 : 186 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_159_211 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  by_cases hm : q ≤ 185
  · have h := primes_159_185 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_186_211 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_165_188 {q : ℕ} (h1 : 165 ≤ q) (h2 : q ≤ 188) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_189_211 {q : ℕ} (h1 : 189 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_165_211 {q : ℕ} (h1 : 165 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  by_cases hm : q ≤ 188
  · have h := primes_165_188 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_189_211 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_169_199 {q : ℕ} (h1 : 169 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_175_199 {q : ℕ} (h1 : 175 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_181_199 {q : ℕ} (h1 : 181 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_183_197 {q : ℕ} (h1 : 183 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({191, 193, 197} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_193_197 {q : ℕ} (h1 : 193 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({193, 197} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma lo_7_5 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 49 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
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
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 7) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_11_3 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 121 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    1948717 * 11 ^ (2 * b.factorization 11) ≤ 1771561 * sigma 1 (11 ^ (2 * b.factorization 11)) := by
  have he2 : 2 ≤ b.factorization 11 := by
    rw [show (121 : ℕ) = 11 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 11).pow_dvd_iff_le_factorization hb0).mp hd2
  have he3 : 3 ≤ b.factorization 11 := by
    by_contra hlt
    have heqk : b.factorization 11 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (11 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 11) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_13_5 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 169 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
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
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 13) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_17_2 {b : ℕ} (hb0 : b ≠ 0) (hd2 : 289 ∣ b)
    (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hbads : BadSigHyps b) :
    88741 * 17 ^ (2 * b.factorization 17) ≤ 83521 * sigma 1 (17 ^ (2 * b.factorization 17)) := by
  have he2 : 2 ≤ b.factorization 17 := by
    rw [show (289 : ℕ) = 17 ^ 2 by norm_num] at hd2
    exact ((by norm_num : Nat.Prime 17).pow_dvd_iff_le_factorization hb0).mp hd2
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 17) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_137_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 137 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    6660472840687 * 137 ^ (2 * b.factorization 137) ≤ 6611856250609 * sigma 1 (137 ^ (2 * b.factorization 137)) := by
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
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 137) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_139_6 {b : ℕ} (hb0 : b ≠ 0) (hd : 139 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    52397831856399875954504761 * 139 ^ (2 * b.factorization 139) ≤ 52020869037289085480011921 * sigma 1 (139 ^ (2 * b.factorization 139)) := by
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
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 139) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_149_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 149 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    11016462577051 * 149 ^ (2 * b.factorization 149) ≤ 10942526586601 * sigma 1 (149 ^ (2 * b.factorization 149)) := by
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

private lemma lo_151_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 151 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    11932937665657 * 151 ^ (2 * b.factorization 151) ≤ 11853911588401 * sigma 1 (151 ^ (2 * b.factorization 151)) := by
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

private lemma lo_157_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 157 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    15072072291907 * 157 ^ (2 * b.factorization 157) ≤ 14976071831449 * sigma 1 (157 ^ (2 * b.factorization 157)) := by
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

private lemma lo_163_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 163 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    18871143464293 * 163 ^ (2 * b.factorization 163) ≤ 18755369578009 * sigma 1 (163 ^ (2 * b.factorization 163)) := by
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

private lemma lo_167_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 167 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hbads : BadSigHyps b) :
    28057 * 167 ^ (2 * b.factorization 167) ≤ 27889 * sigma 1 (167 ^ (2 * b.factorization 167)) := by
  have he1 : 1 ≤ b.factorization 167 := ((by norm_num : Nat.Prime 167).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 167) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_173_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 173 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hbads : BadSigHyps b) :
    30103 * 173 ^ (2 * b.factorization 173) ≤ 29929 * sigma 1 (173 ^ (2 * b.factorization 173)) := by
  have he1 : 1 ≤ b.factorization 173 := ((by norm_num : Nat.Prime 173).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 173) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_179_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 179 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    1032393241 * 179 ^ (2 * b.factorization 179) ≤ 1026625681 * sigma 1 (179 ^ (2 * b.factorization 179)) := by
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

private lemma lo_181_6 {b : ℕ} (hb0 : b ≠ 0) (hd : 181 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    1243222805588133145313080453 * 181 ^ (2 * b.factorization 181) ≤ 1236354171303115835117980561 * sigma 1 (181 ^ (2 * b.factorization 181)) := by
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

private lemma lo_191_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 191 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    64955127378814706256961 * 191 ^ (2 * b.factorization 191) ≤ 64615048177878503606401 * sigma 1 (191 ^ (2 * b.factorization 191)) := by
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

private lemma lo_193_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 193 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    1394714501 * 193 ^ (2 * b.factorization 193) ≤ 1387488001 * sigma 1 (193 ^ (2 * b.factorization 193)) := by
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

private lemma lo_197_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 197 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    88485562579618578301687 * 197 ^ (2 * b.factorization 197) ≤ 88036397287336250493049 * sigma 1 (197 ^ (2 * b.factorization 197)) := by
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
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 197) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_199_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 199 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    1576159601 * 199 ^ (2 * b.factorization 199) ≤ 1568239201 * sigma 1 (199 ^ (2 * b.factorization 199)) := by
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

private lemma lo_211_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 211 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    175746916309386111838061 * 211 ^ (2 * b.factorization 211) ≤ 174913992535407978606601 * sigma 1 (211 ^ (2 * b.factorization 211)) := by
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
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 211) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_223_7 {b : ℕ} (hb0 : b ≠ 0) (hd : 223 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    755474780694158749482954144546273 * 223 ^ (2 * b.factorization 223) ≤ 752087001408534719216214439862209 * sigma 1 (223 ^ (2 * b.factorization 223)) := by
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

private lemma lo_227_1 {b : ℕ} (hb0 : b ≠ 0) (hd : 227 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hbads : BadSigHyps b) :
    51757 * 227 ^ (2 * b.factorization 227) ≤ 51529 * sigma 1 (227 ^ (2 * b.factorization 227)) := by
  have he1 : 1 ≤ b.factorization 227 := ((by norm_num : Nat.Prime 227).dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 227) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_229_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 229 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    2762120141 * 229 ^ (2 * b.factorization 229) ≤ 2750058481 * sigma 1 (229 ^ (2 * b.factorization 229)) := by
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

private lemma lo_233_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 233 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    473616851514269191862563 * 233 ^ (2 * b.factorization 233) ≤ 471584161164422542970449 * sigma 1 (233 ^ (2 * b.factorization 233)) := by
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

private lemma lo_239_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 239 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    3276517921 * 239 ^ (2 * b.factorization 239) ≤ 3262808641 * sigma 1 (239 ^ (2 * b.factorization 239)) := by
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

private lemma lo_241_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 241 ∣ b)
    (_hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    196746971621047 * 241 ^ (2 * b.factorization 241) ≤ 195930594145441 * sigma 1 (241 ^ (2 * b.factorization 241)) := by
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

private lemma elim_p4_137 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 17 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 137 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 137 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 137, p5, p6}) : False := by
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gap_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 139 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 241 := (gap_241_251 hp5).resolve_right h5_cut
    have hlist := primes_139_241 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_139_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 1259 1277 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1259_1277 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_149_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 773 787 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_773_787 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_151_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 727 733 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_727_733 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_157_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 617 619 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_617_619 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_163_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 523 541 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_523_541 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_167_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 499 503 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_499_503 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_173_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 449 457 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_449_457 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_179_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 409 419 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_409_419 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_181_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 401 409 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_401_409 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_191_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 359 367 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_359_367 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_193_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 353 359 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_353_359 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_197_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 337 347 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_337_347 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_199_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 331 337 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_331_337 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_211_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 307 311 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_307_311 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_223_7 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 283 293 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_283_293 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_227_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 277 281 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_277_281 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_229_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 271 277 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_271_277 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_233_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 269 271 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_269_271 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_239_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 257 263 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_257_263 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_137_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_241_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 257 263 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_257_263 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_139 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 17 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 139 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 139 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 139, p5, p6}) : False := by
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gap_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 141 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 241 := (gap_241_251 hp5).resolve_right h5_cut
    have hlist := primes_141_241 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_149_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 719 727 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_719_727 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_151_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 677 683 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_677_683 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_157_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 577 587 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_577_587 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_163_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 509 521 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_509_521 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_167_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 467 479 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_467_479 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_173_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 431 433 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_431_433 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_179_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 397 401 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_397_401 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_181_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 383 389 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_383_389 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_191_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 349 353 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_349_353 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_193_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 337 347 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_337_347 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_197_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 317 331 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_317_331 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_199_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 317 331 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_317_331 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_211_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 293 307 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_293_307 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_223_7 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 271 277 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_271_277 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_227_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 269 271 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_269_271 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_229_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 263 269 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_263_269 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_233_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 257 263 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_257_263 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_239_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 251 257 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_251_257 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_139_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_241_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 251 257 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_251_257 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_149 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 17 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 149 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 149 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 149, p5, p6}) : False := by
  by_cases h5_cut : 233 ≤ p5
  · have h6_cut : 239 ≤ p6 := (gap_233_239 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 151 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 229 := (gap_229_233 hp5).resolve_right h5_cut
    have hlist := primes_151_229 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_151_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 509 521 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_509_521 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_157_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 449 457 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_449_457 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_163_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 401 409 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_401_409 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_167_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 383 389 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_383_389 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_173_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 353 359 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_353_359 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_179_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 331 337 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_331_337 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_181_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 317 331 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_317_331 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_191_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 293 307 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_293_307 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_193_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 293 307 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_293_307 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_197_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 283 293 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_283_293 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_199_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 277 281 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_277_281 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_211_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 257 263 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_257_263 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_223_7 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 241 251 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_241_251 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_227_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 239 241 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_239_241 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_149_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_229_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 233 239 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_151 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 17 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 151 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 151 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 151, p5, p6}) : False := by
  by_cases h5_cut : 229 ≤ p5
  · have h6_cut : 233 ≤ p6 := (gap_229_233 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 153 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 227 := (gap_227_229 hp5).resolve_right h5_cut
    have hlist := primes_153_227 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_151_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_157_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 433 439 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_433_439 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_151_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_163_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 389 397 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_389_397 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_151_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_167_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 367 373 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_367_373 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_151_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_173_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 337 347 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_337_347 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_151_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_179_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 317 331 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_317_331 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_151_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_181_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 317 331 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_317_331 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_151_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_191_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 283 293 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_283_293 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_151_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_193_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 283 293 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_283_293 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_151_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_197_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 277 281 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_277_281 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_151_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_199_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 271 277 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_271_277 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_151_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_211_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 251 257 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_251_257 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_151_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_223_7 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 233 239 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_151_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_227_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 233 239 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_157 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 17 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 157 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 157 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 157, p5, p6}) : False := by
  by_cases h5_cut : 223 ≤ p5
  · have h6_cut : 227 ≤ p6 := (gap_223_227 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 159 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 211 := (gap_211_223 hp5).resolve_right h5_cut
    have hlist := primes_159_211 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_157_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_163_3 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 353 359 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_353_359 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_157_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_167_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 337 347 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_337_347 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_157_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_173_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 317 331 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_317_331 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_157_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_179_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 293 307 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_293_307 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_157_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_181_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 293 307 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_293_307 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_157_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_191_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 269 271 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_269_271 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_157_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_193_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 263 269 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_263_269 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_157_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_197_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 257 263 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_257_263 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_157_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_199_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 251 257 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_251_257 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_157_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_211_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 233 239 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_163 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 17 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 163 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 163 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 163, p5, p6}) : False := by
  by_cases h5_cut : 223 ≤ p5
  · have h6_cut : 227 ≤ p6 := (gap_223_227 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 165 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 211 := (gap_211_223 hp5).resolve_right h5_cut
    have hlist := primes_165_211 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_163_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_167_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 313 317 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_313_317 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_163_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_173_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 293 307 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_293_307 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_163_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_179_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 277 281 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_277_281 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_163_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_181_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 271 277 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_271_277 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_163_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_191_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 251 257 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_251_257 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_163_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_193_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 251 257 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_251_257 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_163_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_197_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 241 251 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_241_251 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_163_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_199_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 241 251 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_241_251 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_163_3 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_211_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 223 227 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_223_227 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_167 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 17 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 167 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 167 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 167, p5, p6}) : False := by
  by_cases h5_cut : 211 ≤ p5
  · have h6_cut : 223 ≤ p6 := (gap_211_223 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 169 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 199 := (gap_199_211 hp5).resolve_right h5_cut
    have hlist := primes_169_199 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_167_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_173_1 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 283 293 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_283_293 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_167_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_179_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 263 269 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_263_269 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_167_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_181_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 263 269 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_263_269 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_167_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_191_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 241 251 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_241_251 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_167_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_193_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 241 251 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_241_251 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_167_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_197_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 233 239 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_167_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_199_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 233 239 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_173 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 17 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 173 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 173 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 173, p5, p6}) : False := by
  by_cases h5_cut : 211 ≤ p5
  · have h6_cut : 223 ≤ p6 := (gap_211_223 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 175 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 199 := (gap_199_211 hp5).resolve_right h5_cut
    have hlist := primes_175_199 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_173_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_179_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 251 257 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_251_257 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_173_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_181_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 241 251 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_241_251 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_173_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_191_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 233 239 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_173_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_193_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 229 233 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_229_233 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_173_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_197_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 223 227 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_223_227 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_173_1 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_199_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 211 223 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_179 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 17 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 179 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 179 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 179, p5, p6}) : False := by
  by_cases h5_cut : 211 ≤ p5
  · have h6_cut : 223 ≤ p6 := (gap_211_223 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 181 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 199 := (gap_199_211 hp5).resolve_right h5_cut
    have hlist := primes_181_199 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_179_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_181_6 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 233 239 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_179_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_191_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 223 227 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_223_227 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_179_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_193_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 211 223 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_179_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_197_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 211 223 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_179_2 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_199_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 211 223 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_181 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 17 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 181 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 181 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 181, p5, p6}) : False := by
  by_cases h5_cut : 199 ≤ p5
  · have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 183 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 197 := (gap_197_199 hp5).resolve_right h5_cut
    have hlist := primes_183_197 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_181_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_191_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 211 223 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_181_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_193_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 211 223 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_181_6 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_197_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 211 223 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)

private lemma elim_p4_191 {b p5 p6 : ℕ} (hb0 : b ≠ 0)
    (h49 : 49 ∣ b) (h121 : 121 ∣ b) (h169 : 169 ∣ b) (h3d : 17 ∣ b)
    (hsq : SqHyps b) (hbads : BadSigHyps b)
    (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (h45 : 191 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h4d : 191 ∣ b) (h5d : p5 ∣ b)
    (hpf : b.primeFactors = {7, 11, 13, 17, 191, p5, p6}) : False := by
  by_cases h5_cut : 199 ≤ p5
  · have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 193 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 197 := (gap_197_199 hp5).resolve_right h5_cut
    have hlist := primes_193_197 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_191_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_193_2 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 199 211 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl0 := lo_7_5 hb0 h49 heq hs_e hbads
      have hl1 := lo_11_3 hb0 h121 heq hs_e hbads
      have hl2 := lo_13_5 hb0 h169 heq hs_e hbads
      have hl3 := lo_17_2 hb0 (hsq.1 h3d) heq hs_e hbads
      have hl4 := lo_191_5 hb0 h4d hsq heq hs_e hbads
      have hl5 := lo_197_5 hb0 h5d hsq heq hs_e hbads
      exact close_mono_b7 199 211 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)

private lemma primes_137_191 {q : ℕ} (h1 : 137 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191} : Finset ℕ) := by
  by_cases hm : q ≤ 165
  · have h : q ∈ ({137, 139, 149, 151, 157, 163} : Finset ℕ) := by
      interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h : q ∈ ({167, 173, 179, 181, 191} : Finset ℕ) := by
      have h166 : 166 ≤ q := by omega
      interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

/-- Subcase `19 ≤ p₄ ≤ 53` in `17 ∣ b`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 →
    49 ∣ b → 11 ∣ b → 13 ∣ b → 121 ∣ b → 169 ∣ b → 17 ∣ b →
    (∀ p : ℕ, p.Prime → 17 < p → p ∣ b → 19 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ 17 < p ∧ p ∣ b ∧ p ≤ 53) →
    (17 ∣ b → 289 ∣ b) → (19 ∣ b → 361 ∣ b) → (23 ∣ b → 529 ∣ b) → (29 ∣ b → 841 ∣ b) →
    (31 ∣ b → 961 ∣ b) → (37 ∣ b → 1369 ∣ b) → (41 ∣ b → 1681 ∣ b) → (43 ∣ b → 1849 ∣ b) →
    (53 ∣ b → 2809 ∣ b) →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

/-- Subcase `59 ≤ p₄ ≤ 89` in `17 ∣ b`. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 →
    49 ∣ b → 11 ∣ b → 13 ∣ b → 121 ∣ b → 169 ∣ b → 17 ∣ b →
    (∀ p : ℕ, p.Prime → 17 < p → p ∣ b → 59 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ 17 < p ∧ p ∣ b ∧ p ≤ 89) →
    (17 ∣ b → 289 ∣ b) → (19 ∣ b → 361 ∣ b) → (23 ∣ b → 529 ∣ b) → (29 ∣ b → 841 ∣ b) →
    (31 ∣ b → 961 ∣ b) → (37 ∣ b → 1369 ∣ b) → (41 ∣ b → 1681 ∣ b) → (43 ∣ b → 1849 ∣ b) →
    (53 ∣ b → 2809 ∣ b) →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

/-- Subcase `97 ≤ p₄ ≤ 131` in `17 ∣ b`. -/
def H3 : Prop :=
  ∀ b : ℕ, Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → b.primeFactors.card = 7 →
    49 ∣ b → 11 ∣ b → 13 ∣ b → 121 ∣ b → 169 ∣ b → 17 ∣ b →
    (∀ p : ℕ, p.Prime → 17 < p → p ∣ b → 97 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ 17 < p ∧ p ∣ b ∧ p ≤ 131) →
    (17 ∣ b → 289 ∣ b) → (19 ∣ b → 361 ∣ b) → (23 ∣ b → 529 ∣ b) → (29 ∣ b → 841 ∣ b) →
    (31 ∣ b → 961 ∣ b) → (37 ∣ b → 1369 ∣ b) → (41 ∣ b → 1681 ∣ b) → (43 ∣ b → 1849 ∣ b) →
    (53 ∣ b → 2809 ∣ b) →
    ¬ 3 ∣ sigma 1 (b ^ 2) → ¬ 5 ∣ sigma 1 (b ^ 2) → ¬ 7 ∣ sigma 1 (b ^ 2) →
    ¬ 17 ∣ sigma 1 (b ^ 2) → ¬ 19 ∣ sigma 1 (b ^ 2) → ¬ 31 ∣ sigma 1 (b ^ 2) →
    ¬ 67 ∣ sigma 1 (b ^ 2) → ¬ 307 ∣ sigma 1 (b ^ 2) → ¬ 1723 ∣ sigma 1 (b ^ 2) →
    sigma 1 (b ^ 2) % 4 = 1 →
    2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 b hodd h3b h5b hc7 h49 h11d h13d h121 h169 h17d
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
  have h19_p4 : 19 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
  by_cases h53 : p4 ≤ 53
  · exact h1 b hodd h3b h5b hc7 h49 h11d h13d h121 h169 h17d
      (hge_after17 19 h19_p4) ⟨p4, hp4, h34, h4d, h53⟩
      hs17_sq hs19_sq hs23_sq hs29_sq hs31_sq hs37_sq hs41_sq hs43_sq hs53_sq
      hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs1723 hmod4 heq
  · have h59_p4 : 59 ≤ p4 := by
      have h55 : 55 ≤ p4 := odd_ge_of_gt (Nat.lt_of_not_ge h53) (by decide) hp4_o
      by_contra hlt; push Not at hlt
      interval_cases p4 <;> first | exact absurd hp4_o (by decide) | exact absurd hp4 (by norm_num)
    by_cases h89 : p4 ≤ 89
    · exact h2 b hodd h3b h5b hc7 h49 h11d h13d h121 h169 h17d
        (hge_after17 59 h59_p4) ⟨p4, hp4, h34, h4d, h89⟩
        hs17_sq hs19_sq hs23_sq hs29_sq hs31_sq hs37_sq hs41_sq hs43_sq hs53_sq
        hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs1723 hmod4 heq
    · have h97_p4 : 97 ≤ p4 := by
        have h91 : 91 ≤ p4 := odd_ge_of_gt (Nat.lt_of_not_ge h89) (by decide) hp4_o
        by_contra hlt; push Not at hlt
        interval_cases p4 <;> first | exact absurd hp4_o (by decide) | exact absurd hp4 (by norm_num)
      by_cases h131 : p4 ≤ 131
      · exact h3 b hodd h3b h5b hc7 h49 h11d h13d h121 h169 h17d
          (hge_after17 97 h97_p4) ⟨p4, hp4, h34, h4d, h131⟩
          hs17_sq hs19_sq hs23_sq hs29_sq hs31_sq hs37_sq hs41_sq hs43_sq hs53_sq
          hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs1723 hmod4 heq
      · by_cases h193 : 193 ≤ p4
        · have h197 := (gap_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h193 h45))
          have h199 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h197 h56))
          exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6
            (by norm_num) (by norm_num) (by norm_num) h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            le_rfl le_rfl le_rfl le_rfl h193 h197 h199 (by norm_num)
        · have h137_p4 : 137 ≤ p4 := by
            have h133 : 133 ≤ p4 := odd_ge_of_gt (Nat.lt_of_not_ge h131) (by decide) hp4_o
            by_contra hlt; push Not at hlt
            interval_cases p4 <;> first | exact absurd hp4_o (by decide) | exact absurd hp4 (by norm_num)
          have h191_p4 : p4 ≤ 191 := by
            have hlt193 : p4 < 193 := Nat.lt_of_not_ge h193
            by_contra hlt; push Not at hlt
            interval_cases p4; exact absurd hp4_o (by decide)
          have hp4_list := primes_137_191 h137_p4 h191_p4 hp4
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
          rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact elim_p4_137 hb0 h49 h121 h169 h3d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
          · exact elim_p4_139 hb0 h49 h121 h169 h3d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
          · exact elim_p4_149 hb0 h49 h121 h169 h3d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
          · exact elim_p4_151 hb0 h49 h121 h169 h3d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
          · exact elim_p4_157 hb0 h49 h121 h169 h3d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
          · exact elim_p4_163 hb0 h49 h121 h169 h3d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
          · exact elim_p4_167 hb0 h49 h121 h169 h3d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
          · exact elim_p4_173 hb0 h49 h121 h169 h3d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
          · exact elim_p4_179 hb0 h49 h121 h169 h3d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
          · exact elim_p4_181 hb0 h49 h121 h169 h3d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf
          · exact elim_p4_191 hb0 h49 h121 h169 h3d hsq hbads heq hs_e h45 h56 hp5 hp6 hp5_o hp6_o h4d h5d hpf

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

