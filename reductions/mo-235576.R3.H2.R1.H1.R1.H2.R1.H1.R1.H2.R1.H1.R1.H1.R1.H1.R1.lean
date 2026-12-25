import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Eliminating `p2 = 571` and splitting `379 ≤ p2 ≤ 569` in `ω(m) = 4, p1 = 29, 841 ∣ m`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1`:
1. Completely eliminates `p2 = 571`.
2. Splits `379 ≤ p2 ≤ 569` into `H1` (`[379, 439]`), `H2` (`[443, 503]`), and `H3` (`[509, 569]`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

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

private lemma euler_bad_103 : (3 : ZMod 103) ^ ((103 - 1) / 2) ≠ 1 := by
  have : NeZero 103 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 103) ^ 2 = (9 : ZMod 103) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 103 = 9)
  have p_4 : (3 : ZMod 103) ^ 4 = (81 : ZMod 103) := by
    have hs : (3 : ZMod 103) ^ 4 = (3 : ZMod 103) ^ 2 * (3 : ZMod 103) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 103 = 81)
  have p_8 : (3 : ZMod 103) ^ 8 = (72 : ZMod 103) := by
    have hs : (3 : ZMod 103) ^ 8 = (3 : ZMod 103) ^ 4 * (3 : ZMod 103) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 103 = 72)
  have p_16 : (3 : ZMod 103) ^ 16 = (34 : ZMod 103) := by
    have hs : (3 : ZMod 103) ^ 16 = (3 : ZMod 103) ^ 8 * (3 : ZMod 103) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (72 * 72) % 103 = 34)
  have p_32 : (3 : ZMod 103) ^ 32 = (23 : ZMod 103) := by
    have hs : (3 : ZMod 103) ^ 32 = (3 : ZMod 103) ^ 16 * (3 : ZMod 103) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (34 * 34) % 103 = 23)
  have hval : (3 : ZMod 103) ^ ((103 - 1) / 2) = (102 : ZMod 103) := by
    have hexp : (103 - 1) / 2 = 1 + 2 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 103) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_16]
    rw [p_32]
    rw [show (3 : ZMod 103) * (9 : ZMod 103) = (27 : ZMod 103) from zmul_step (by norm_num : (3 * 9) % 103 = 27)]
    rw [show (27 : ZMod 103) * (34 : ZMod 103) = (94 : ZMod 103) from zmul_step (by norm_num : (27 * 34) % 103 = 94)]
    exact zmul_step (by norm_num : (94 * 23) % 103 = 102)
  intro h; rw [hval] at h
  change ((102 : ℕ) : ZMod 103) = ((1 : ℕ) : ZMod 103) at h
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

private lemma euler_bad_139 : (3 : ZMod 139) ^ ((139 - 1) / 2) ≠ 1 := by
  have : NeZero 139 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 139) ^ 2 = (9 : ZMod 139) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 139 = 9)
  have p_4 : (3 : ZMod 139) ^ 4 = (81 : ZMod 139) := by
    have hs : (3 : ZMod 139) ^ 4 = (3 : ZMod 139) ^ 2 * (3 : ZMod 139) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 139 = 81)
  have p_8 : (3 : ZMod 139) ^ 8 = (28 : ZMod 139) := by
    have hs : (3 : ZMod 139) ^ 8 = (3 : ZMod 139) ^ 4 * (3 : ZMod 139) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 139 = 28)
  have p_16 : (3 : ZMod 139) ^ 16 = (89 : ZMod 139) := by
    have hs : (3 : ZMod 139) ^ 16 = (3 : ZMod 139) ^ 8 * (3 : ZMod 139) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (28 * 28) % 139 = 89)
  have p_32 : (3 : ZMod 139) ^ 32 = (137 : ZMod 139) := by
    have hs : (3 : ZMod 139) ^ 32 = (3 : ZMod 139) ^ 16 * (3 : ZMod 139) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (89 * 89) % 139 = 137)
  have p_64 : (3 : ZMod 139) ^ 64 = (4 : ZMod 139) := by
    have hs : (3 : ZMod 139) ^ 64 = (3 : ZMod 139) ^ 32 * (3 : ZMod 139) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (137 * 137) % 139 = 4)
  have hval : (3 : ZMod 139) ^ ((139 - 1) / 2) = (138 : ZMod 139) := by
    have hexp : (139 - 1) / 2 = 1 + 4 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 139) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_4]
    rw [p_64]
    rw [show (3 : ZMod 139) * (81 : ZMod 139) = (104 : ZMod 139) from zmul_step (by norm_num : (3 * 81) % 139 = 104)]
    exact zmul_step (by norm_num : (104 * 4) % 139 = 138)
  intro h; rw [hval] at h
  change ((138 : ℕ) : ZMod 139) = ((1 : ℕ) : ZMod 139) at h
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

private lemma euler_bad_163 : (3 : ZMod 163) ^ ((163 - 1) / 2) ≠ 1 := by
  have : NeZero 163 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 163) ^ 2 = (9 : ZMod 163) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 163 = 9)
  have p_4 : (3 : ZMod 163) ^ 4 = (81 : ZMod 163) := by
    have hs : (3 : ZMod 163) ^ 4 = (3 : ZMod 163) ^ 2 * (3 : ZMod 163) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 163 = 81)
  have p_8 : (3 : ZMod 163) ^ 8 = (41 : ZMod 163) := by
    have hs : (3 : ZMod 163) ^ 8 = (3 : ZMod 163) ^ 4 * (3 : ZMod 163) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 163 = 41)
  have p_16 : (3 : ZMod 163) ^ 16 = (51 : ZMod 163) := by
    have hs : (3 : ZMod 163) ^ 16 = (3 : ZMod 163) ^ 8 * (3 : ZMod 163) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (41 * 41) % 163 = 51)
  have p_32 : (3 : ZMod 163) ^ 32 = (156 : ZMod 163) := by
    have hs : (3 : ZMod 163) ^ 32 = (3 : ZMod 163) ^ 16 * (3 : ZMod 163) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (51 * 51) % 163 = 156)
  have p_64 : (3 : ZMod 163) ^ 64 = (49 : ZMod 163) := by
    have hs : (3 : ZMod 163) ^ 64 = (3 : ZMod 163) ^ 32 * (3 : ZMod 163) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (156 * 156) % 163 = 49)
  have hval : (3 : ZMod 163) ^ ((163 - 1) / 2) = (162 : ZMod 163) := by
    have hexp : (163 - 1) / 2 = 1 + 16 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 163) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_16]
    rw [p_64]
    rw [show (3 : ZMod 163) * (51 : ZMod 163) = (153 : ZMod 163) from zmul_step (by norm_num : (3 * 51) % 163 = 153)]
    exact zmul_step (by norm_num : (153 * 49) % 163 = 162)
  intro h; rw [hval] at h
  change ((162 : ℕ) : ZMod 163) = ((1 : ℕ) : ZMod 163) at h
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

private lemma euler_bad_271 : (3 : ZMod 271) ^ ((271 - 1) / 2) ≠ 1 := by
  have : NeZero 271 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 271) ^ 2 = (9 : ZMod 271) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 271 = 9)
  have p_4 : (3 : ZMod 271) ^ 4 = (81 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 4 = (3 : ZMod 271) ^ 2 * (3 : ZMod 271) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 271 = 81)
  have p_8 : (3 : ZMod 271) ^ 8 = (57 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 8 = (3 : ZMod 271) ^ 4 * (3 : ZMod 271) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 271 = 57)
  have p_16 : (3 : ZMod 271) ^ 16 = (268 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 16 = (3 : ZMod 271) ^ 8 * (3 : ZMod 271) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (57 * 57) % 271 = 268)
  have p_32 : (3 : ZMod 271) ^ 32 = (9 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 32 = (3 : ZMod 271) ^ 16 * (3 : ZMod 271) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (268 * 268) % 271 = 9)
  have p_64 : (3 : ZMod 271) ^ 64 = (81 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 64 = (3 : ZMod 271) ^ 32 * (3 : ZMod 271) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (9 * 9) % 271 = 81)
  have p_128 : (3 : ZMod 271) ^ 128 = (57 : ZMod 271) := by
    have hs : (3 : ZMod 271) ^ 128 = (3 : ZMod 271) ^ 64 * (3 : ZMod 271) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (81 * 81) % 271 = 57)
  have hval : (3 : ZMod 271) ^ ((271 - 1) / 2) = (270 : ZMod 271) := by
    have hexp : (271 - 1) / 2 = 1 + 2 + 4 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 271) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_128]
    rw [show (3 : ZMod 271) * (9 : ZMod 271) = (27 : ZMod 271) from zmul_step (by norm_num : (3 * 9) % 271 = 27)]
    rw [show (27 : ZMod 271) * (81 : ZMod 271) = (19 : ZMod 271) from zmul_step (by norm_num : (27 * 81) % 271 = 19)]
    exact zmul_step (by norm_num : (19 * 57) % 271 = 270)
  intro h; rw [hval] at h
  change ((270 : ℕ) : ZMod 271) = ((1 : ℕ) : ZMod 271) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_281 : (3 : ZMod 281) ^ ((281 - 1) / 2) ≠ 1 := by
  have : NeZero 281 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 281) ^ 2 = (9 : ZMod 281) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 281 = 9)
  have p_4 : (3 : ZMod 281) ^ 4 = (81 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 4 = (3 : ZMod 281) ^ 2 * (3 : ZMod 281) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 281 = 81)
  have p_8 : (3 : ZMod 281) ^ 8 = (98 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 8 = (3 : ZMod 281) ^ 4 * (3 : ZMod 281) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 281 = 98)
  have p_16 : (3 : ZMod 281) ^ 16 = (50 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 16 = (3 : ZMod 281) ^ 8 * (3 : ZMod 281) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (98 * 98) % 281 = 50)
  have p_32 : (3 : ZMod 281) ^ 32 = (252 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 32 = (3 : ZMod 281) ^ 16 * (3 : ZMod 281) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (50 * 50) % 281 = 252)
  have p_64 : (3 : ZMod 281) ^ 64 = (279 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 64 = (3 : ZMod 281) ^ 32 * (3 : ZMod 281) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (252 * 252) % 281 = 279)
  have p_128 : (3 : ZMod 281) ^ 128 = (4 : ZMod 281) := by
    have hs : (3 : ZMod 281) ^ 128 = (3 : ZMod 281) ^ 64 * (3 : ZMod 281) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (279 * 279) % 281 = 4)
  have hval : (3 : ZMod 281) ^ ((281 - 1) / 2) = (280 : ZMod 281) := by
    have hexp : (281 - 1) / 2 = 4 + 8 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 281) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_4]
    rw [p_8]
    rw [p_128]
    rw [show (81 : ZMod 281) * (98 : ZMod 281) = (70 : ZMod 281) from zmul_step (by norm_num : (81 * 98) % 281 = 70)]
    exact zmul_step (by norm_num : (70 * 4) % 281 = 280)
  intro h; rw [hval] at h
  change ((280 : ℕ) : ZMod 281) = ((1 : ℕ) : ZMod 281) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_353 : (3 : ZMod 353) ^ ((353 - 1) / 2) ≠ 1 := by
  have : NeZero 353 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 353) ^ 2 = (9 : ZMod 353) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 353 = 9)
  have p_4 : (3 : ZMod 353) ^ 4 = (81 : ZMod 353) := by
    have hs : (3 : ZMod 353) ^ 4 = (3 : ZMod 353) ^ 2 * (3 : ZMod 353) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 353 = 81)
  have p_8 : (3 : ZMod 353) ^ 8 = (207 : ZMod 353) := by
    have hs : (3 : ZMod 353) ^ 8 = (3 : ZMod 353) ^ 4 * (3 : ZMod 353) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 353 = 207)
  have p_16 : (3 : ZMod 353) ^ 16 = (136 : ZMod 353) := by
    have hs : (3 : ZMod 353) ^ 16 = (3 : ZMod 353) ^ 8 * (3 : ZMod 353) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (207 * 207) % 353 = 136)
  have p_32 : (3 : ZMod 353) ^ 32 = (140 : ZMod 353) := by
    have hs : (3 : ZMod 353) ^ 32 = (3 : ZMod 353) ^ 16 * (3 : ZMod 353) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (136 * 136) % 353 = 140)
  have p_64 : (3 : ZMod 353) ^ 64 = (185 : ZMod 353) := by
    have hs : (3 : ZMod 353) ^ 64 = (3 : ZMod 353) ^ 32 * (3 : ZMod 353) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (140 * 140) % 353 = 185)
  have p_128 : (3 : ZMod 353) ^ 128 = (337 : ZMod 353) := by
    have hs : (3 : ZMod 353) ^ 128 = (3 : ZMod 353) ^ 64 * (3 : ZMod 353) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (185 * 185) % 353 = 337)
  have hval : (3 : ZMod 353) ^ ((353 - 1) / 2) = (352 : ZMod 353) := by
    have hexp : (353 - 1) / 2 = 16 + 32 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 353) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_16]
    rw [p_32]
    rw [p_128]
    rw [show (136 : ZMod 353) * (140 : ZMod 353) = (331 : ZMod 353) from zmul_step (by norm_num : (136 * 140) % 353 = 331)]
    exact zmul_step (by norm_num : (331 * 337) % 353 = 352)
  intro h; rw [hval] at h
  change ((352 : ℕ) : ZMod 353) = ((1 : ℕ) : ZMod 353) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_379 : (3 : ZMod 379) ^ ((379 - 1) / 2) ≠ 1 := by
  have : NeZero 379 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 379) ^ 2 = (9 : ZMod 379) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 379 = 9)
  have p_4 : (3 : ZMod 379) ^ 4 = (81 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 4 = (3 : ZMod 379) ^ 2 * (3 : ZMod 379) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 379 = 81)
  have p_8 : (3 : ZMod 379) ^ 8 = (118 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 8 = (3 : ZMod 379) ^ 4 * (3 : ZMod 379) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 379 = 118)
  have p_16 : (3 : ZMod 379) ^ 16 = (280 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 16 = (3 : ZMod 379) ^ 8 * (3 : ZMod 379) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (118 * 118) % 379 = 280)
  have p_32 : (3 : ZMod 379) ^ 32 = (326 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 32 = (3 : ZMod 379) ^ 16 * (3 : ZMod 379) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (280 * 280) % 379 = 326)
  have p_64 : (3 : ZMod 379) ^ 64 = (156 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 64 = (3 : ZMod 379) ^ 32 * (3 : ZMod 379) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (326 * 326) % 379 = 156)
  have p_128 : (3 : ZMod 379) ^ 128 = (80 : ZMod 379) := by
    have hs : (3 : ZMod 379) ^ 128 = (3 : ZMod 379) ^ 64 * (3 : ZMod 379) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (156 * 156) % 379 = 80)
  have hval : (3 : ZMod 379) ^ ((379 - 1) / 2) = (378 : ZMod 379) := by
    have hexp : (379 - 1) / 2 = 1 + 4 + 8 + 16 + 32 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 379) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_4]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [p_128]
    rw [show (3 : ZMod 379) * (81 : ZMod 379) = (243 : ZMod 379) from zmul_step (by norm_num : (3 * 81) % 379 = 243)]
    rw [show (243 : ZMod 379) * (118 : ZMod 379) = (249 : ZMod 379) from zmul_step (by norm_num : (243 * 118) % 379 = 249)]
    rw [show (249 : ZMod 379) * (280 : ZMod 379) = (363 : ZMod 379) from zmul_step (by norm_num : (249 * 280) % 379 = 363)]
    rw [show (363 : ZMod 379) * (326 : ZMod 379) = (90 : ZMod 379) from zmul_step (by norm_num : (363 * 326) % 379 = 90)]
    exact zmul_step (by norm_num : (90 * 80) % 379 = 378)
  intro h; rw [hval] at h
  change ((378 : ℕ) : ZMod 379) = ((1 : ℕ) : ZMod 379) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_401 : (3 : ZMod 401) ^ ((401 - 1) / 2) ≠ 1 := by
  have : NeZero 401 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 401) ^ 2 = (9 : ZMod 401) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 401 = 9)
  have p_4 : (3 : ZMod 401) ^ 4 = (81 : ZMod 401) := by
    have hs : (3 : ZMod 401) ^ 4 = (3 : ZMod 401) ^ 2 * (3 : ZMod 401) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 401 = 81)
  have p_8 : (3 : ZMod 401) ^ 8 = (145 : ZMod 401) := by
    have hs : (3 : ZMod 401) ^ 8 = (3 : ZMod 401) ^ 4 * (3 : ZMod 401) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 401 = 145)
  have p_16 : (3 : ZMod 401) ^ 16 = (173 : ZMod 401) := by
    have hs : (3 : ZMod 401) ^ 16 = (3 : ZMod 401) ^ 8 * (3 : ZMod 401) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (145 * 145) % 401 = 173)
  have p_32 : (3 : ZMod 401) ^ 32 = (255 : ZMod 401) := by
    have hs : (3 : ZMod 401) ^ 32 = (3 : ZMod 401) ^ 16 * (3 : ZMod 401) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (173 * 173) % 401 = 255)
  have p_64 : (3 : ZMod 401) ^ 64 = (63 : ZMod 401) := by
    have hs : (3 : ZMod 401) ^ 64 = (3 : ZMod 401) ^ 32 * (3 : ZMod 401) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (255 * 255) % 401 = 63)
  have p_128 : (3 : ZMod 401) ^ 128 = (360 : ZMod 401) := by
    have hs : (3 : ZMod 401) ^ 128 = (3 : ZMod 401) ^ 64 * (3 : ZMod 401) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (63 * 63) % 401 = 360)
  have hval : (3 : ZMod 401) ^ ((401 - 1) / 2) = (400 : ZMod 401) := by
    have hexp : (401 - 1) / 2 = 8 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 401) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_8]
    rw [p_64]
    rw [p_128]
    rw [show (145 : ZMod 401) * (63 : ZMod 401) = (313 : ZMod 401) from zmul_step (by norm_num : (145 * 63) % 401 = 313)]
    exact zmul_step (by norm_num : (313 * 360) % 401 = 400)
  intro h; rw [hval] at h
  change ((400 : ℕ) : ZMod 401) = ((1 : ℕ) : ZMod 401) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_439 : (3 : ZMod 439) ^ ((439 - 1) / 2) ≠ 1 := by
  have : NeZero 439 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 439) ^ 2 = (9 : ZMod 439) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 439 = 9)
  have p_4 : (3 : ZMod 439) ^ 4 = (81 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 4 = (3 : ZMod 439) ^ 2 * (3 : ZMod 439) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 439 = 81)
  have p_8 : (3 : ZMod 439) ^ 8 = (415 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 8 = (3 : ZMod 439) ^ 4 * (3 : ZMod 439) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 439 = 415)
  have p_16 : (3 : ZMod 439) ^ 16 = (137 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 16 = (3 : ZMod 439) ^ 8 * (3 : ZMod 439) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (415 * 415) % 439 = 137)
  have p_32 : (3 : ZMod 439) ^ 32 = (331 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 32 = (3 : ZMod 439) ^ 16 * (3 : ZMod 439) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (137 * 137) % 439 = 331)
  have p_64 : (3 : ZMod 439) ^ 64 = (250 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 64 = (3 : ZMod 439) ^ 32 * (3 : ZMod 439) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (331 * 331) % 439 = 250)
  have p_128 : (3 : ZMod 439) ^ 128 = (162 : ZMod 439) := by
    have hs : (3 : ZMod 439) ^ 128 = (3 : ZMod 439) ^ 64 * (3 : ZMod 439) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (250 * 250) % 439 = 162)
  have hval : (3 : ZMod 439) ^ ((439 - 1) / 2) = (438 : ZMod 439) := by
    have hexp : (439 - 1) / 2 = 1 + 2 + 8 + 16 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 439) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_8]
    rw [p_16]
    rw [p_64]
    rw [p_128]
    rw [show (3 : ZMod 439) * (9 : ZMod 439) = (27 : ZMod 439) from zmul_step (by norm_num : (3 * 9) % 439 = 27)]
    rw [show (27 : ZMod 439) * (415 : ZMod 439) = (230 : ZMod 439) from zmul_step (by norm_num : (27 * 415) % 439 = 230)]
    rw [show (230 : ZMod 439) * (137 : ZMod 439) = (341 : ZMod 439) from zmul_step (by norm_num : (230 * 137) % 439 = 341)]
    rw [show (341 : ZMod 439) * (250 : ZMod 439) = (84 : ZMod 439) from zmul_step (by norm_num : (341 * 250) % 439 = 84)]
    exact zmul_step (by norm_num : (84 * 162) % 439 = 438)
  intro h; rw [hval] at h
  change ((438 : ℕ) : ZMod 439) = ((1 : ℕ) : ZMod 439) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_449 : (3 : ZMod 449) ^ ((449 - 1) / 2) ≠ 1 := by
  have : NeZero 449 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 449) ^ 2 = (9 : ZMod 449) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 449 = 9)
  have p_4 : (3 : ZMod 449) ^ 4 = (81 : ZMod 449) := by
    have hs : (3 : ZMod 449) ^ 4 = (3 : ZMod 449) ^ 2 * (3 : ZMod 449) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 449 = 81)
  have p_8 : (3 : ZMod 449) ^ 8 = (275 : ZMod 449) := by
    have hs : (3 : ZMod 449) ^ 8 = (3 : ZMod 449) ^ 4 * (3 : ZMod 449) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 449 = 275)
  have p_16 : (3 : ZMod 449) ^ 16 = (193 : ZMod 449) := by
    have hs : (3 : ZMod 449) ^ 16 = (3 : ZMod 449) ^ 8 * (3 : ZMod 449) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (275 * 275) % 449 = 193)
  have p_32 : (3 : ZMod 449) ^ 32 = (431 : ZMod 449) := by
    have hs : (3 : ZMod 449) ^ 32 = (3 : ZMod 449) ^ 16 * (3 : ZMod 449) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (193 * 193) % 449 = 431)
  have p_64 : (3 : ZMod 449) ^ 64 = (324 : ZMod 449) := by
    have hs : (3 : ZMod 449) ^ 64 = (3 : ZMod 449) ^ 32 * (3 : ZMod 449) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (431 * 431) % 449 = 324)
  have p_128 : (3 : ZMod 449) ^ 128 = (359 : ZMod 449) := by
    have hs : (3 : ZMod 449) ^ 128 = (3 : ZMod 449) ^ 64 * (3 : ZMod 449) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (324 * 324) % 449 = 359)
  have hval : (3 : ZMod 449) ^ ((449 - 1) / 2) = (448 : ZMod 449) := by
    have hexp : (449 - 1) / 2 = 32 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 449) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_32]
    rw [p_64]
    rw [p_128]
    rw [show (431 : ZMod 449) * (324 : ZMod 449) = (5 : ZMod 449) from zmul_step (by norm_num : (431 * 324) % 449 = 5)]
    exact zmul_step (by norm_num : (5 * 359) % 449 = 448)
  intro h; rw [hval] at h
  change ((448 : ℕ) : ZMod 449) = ((1 : ℕ) : ZMod 449) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_461 : (3 : ZMod 461) ^ ((461 - 1) / 2) ≠ 1 := by
  have : NeZero 461 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 461) ^ 2 = (9 : ZMod 461) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 461 = 9)
  have p_4 : (3 : ZMod 461) ^ 4 = (81 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 4 = (3 : ZMod 461) ^ 2 * (3 : ZMod 461) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 461 = 81)
  have p_8 : (3 : ZMod 461) ^ 8 = (107 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 8 = (3 : ZMod 461) ^ 4 * (3 : ZMod 461) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 461 = 107)
  have p_16 : (3 : ZMod 461) ^ 16 = (385 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 16 = (3 : ZMod 461) ^ 8 * (3 : ZMod 461) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (107 * 107) % 461 = 385)
  have p_32 : (3 : ZMod 461) ^ 32 = (244 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 32 = (3 : ZMod 461) ^ 16 * (3 : ZMod 461) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (385 * 385) % 461 = 244)
  have p_64 : (3 : ZMod 461) ^ 64 = (67 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 64 = (3 : ZMod 461) ^ 32 * (3 : ZMod 461) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (244 * 244) % 461 = 67)
  have p_128 : (3 : ZMod 461) ^ 128 = (340 : ZMod 461) := by
    have hs : (3 : ZMod 461) ^ 128 = (3 : ZMod 461) ^ 64 * (3 : ZMod 461) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (67 * 67) % 461 = 340)
  have hval : (3 : ZMod 461) ^ ((461 - 1) / 2) = (460 : ZMod 461) := by
    have hexp : (461 - 1) / 2 = 2 + 4 + 32 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 461) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_4]
    rw [p_32]
    rw [p_64]
    rw [p_128]
    rw [show (9 : ZMod 461) * (81 : ZMod 461) = (268 : ZMod 461) from zmul_step (by norm_num : (9 * 81) % 461 = 268)]
    rw [show (268 : ZMod 461) * (244 : ZMod 461) = (391 : ZMod 461) from zmul_step (by norm_num : (268 * 244) % 461 = 391)]
    rw [show (391 : ZMod 461) * (67 : ZMod 461) = (381 : ZMod 461) from zmul_step (by norm_num : (391 * 67) % 461 = 381)]
    exact zmul_step (by norm_num : (381 * 340) % 461 = 460)
  intro h; rw [hval] at h
  change ((460 : ℕ) : ZMod 461) = ((1 : ℕ) : ZMod 461) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_463 : (3 : ZMod 463) ^ ((463 - 1) / 2) ≠ 1 := by
  have : NeZero 463 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 463) ^ 2 = (9 : ZMod 463) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 463 = 9)
  have p_4 : (3 : ZMod 463) ^ 4 = (81 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 4 = (3 : ZMod 463) ^ 2 * (3 : ZMod 463) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 463 = 81)
  have p_8 : (3 : ZMod 463) ^ 8 = (79 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 8 = (3 : ZMod 463) ^ 4 * (3 : ZMod 463) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 463 = 79)
  have p_16 : (3 : ZMod 463) ^ 16 = (222 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 16 = (3 : ZMod 463) ^ 8 * (3 : ZMod 463) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (79 * 79) % 463 = 222)
  have p_32 : (3 : ZMod 463) ^ 32 = (206 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 32 = (3 : ZMod 463) ^ 16 * (3 : ZMod 463) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (222 * 222) % 463 = 206)
  have p_64 : (3 : ZMod 463) ^ 64 = (303 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 64 = (3 : ZMod 463) ^ 32 * (3 : ZMod 463) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (206 * 206) % 463 = 303)
  have p_128 : (3 : ZMod 463) ^ 128 = (135 : ZMod 463) := by
    have hs : (3 : ZMod 463) ^ 128 = (3 : ZMod 463) ^ 64 * (3 : ZMod 463) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (303 * 303) % 463 = 135)
  have hval : (3 : ZMod 463) ^ ((463 - 1) / 2) = (462 : ZMod 463) := by
    have hexp : (463 - 1) / 2 = 1 + 2 + 4 + 32 + 64 + 128 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 463) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_32]
    rw [p_64]
    rw [p_128]
    rw [show (3 : ZMod 463) * (9 : ZMod 463) = (27 : ZMod 463) from zmul_step (by norm_num : (3 * 9) % 463 = 27)]
    rw [show (27 : ZMod 463) * (81 : ZMod 463) = (335 : ZMod 463) from zmul_step (by norm_num : (27 * 81) % 463 = 335)]
    rw [show (335 : ZMod 463) * (206 : ZMod 463) = (23 : ZMod 463) from zmul_step (by norm_num : (335 * 206) % 463 = 23)]
    rw [show (23 : ZMod 463) * (303 : ZMod 463) = (24 : ZMod 463) from zmul_step (by norm_num : (23 * 303) % 463 = 24)]
    exact zmul_step (by norm_num : (24 * 135) % 463 = 462)
  intro h; rw [hval] at h
  change ((462 : ℕ) : ZMod 463) = ((1 : ℕ) : ZMod 463) at h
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

private lemma exact2_lo_up29 {m : ℕ} (he2 : m.factorization 29 = 2) :
    732541 * 29 ^ (2 * m.factorization 29) ≤ 707281 * sigma 1 (29 ^ (2 * m.factorization 29)) ∧
    707281 * sigma 1 (29 ^ (2 * m.factorization 29)) ≤ 732541 * 29 ^ (2 * m.factorization 29) ∧
    707281 ≤ 29 ^ (2 * m.factorization 29) := by
  rw [he2, show 2 * 2 = 4 by rfl, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private lemma lo_29_e2 {m : ℕ} (hm0 : m ≠ 0) (h841 : 841 ∣ m) :
    732541 * 29 ^ (2 * m.factorization 29) ≤ 707281 * sigma 1 (29 ^ (2 * m.factorization 29)) := by
  have he2 : 2 ≤ m.factorization 29 := by
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at h841
    exact ((by norm_num : Nat.Prime 29).pow_dvd_iff_le_factorization hm0).mp h841
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 29) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_29_min3_5 {m : ℕ} (hm0 : m ≠ 0) (h841 : 841 ∣ m) (hne2 : m.factorization 29 ≠ 2)
    (hs7 : ¬ 7 ∣ sigma 1 (m ^ 2)) (hs67 : ¬ 67 ∣ sigma 1 (m ^ 2)) :
    435732491632351 * 29 ^ (2 * m.factorization 29) ≤
      420707233300201 * sigma 1 (29 ^ (2 * m.factorization 29)) := by
  have he2 : 2 ≤ m.factorization 29 := by
    rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at h841
    exact ((by norm_num : Nat.Prime 29).pow_dvd_iff_le_factorization hm0).mp h841
  have he3 : 3 ≤ m.factorization 29 := by omega
  have he4 : 4 ≤ m.factorization 29 := by
    by_contra hlt
    have heqk : m.factorization 29 = 3 := by omega
    have hdiv : 7 ∣ sigma 1 (29 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs7 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 29 := by
    by_contra hlt
    have heqk : m.factorization 29 = 4 := by omega
    have hdiv : 67 ∣ sigma 1 (29 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs67 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 29) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma up_std {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) :
    (p - 1) * sigma 1 (p ^ (2 * m.factorization p)) ≤ p * p ^ (2 * m.factorization p) ∧
    p - 1 ≤ p ^ (2 * m.factorization p) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  exact ⟨up_mono hp hp.one_lt le_rfl,
    le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by linarith only [he1]) p)⟩

private lemma close_mono4_u {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 un1 ud1 un2 ud2 un3 ud3 : ℕ}
    (Nlo Mup : ℕ)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hM1 : 1 < Mup)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hu1 : ud1 * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ un1 * p1 ^ (2 * m.factorization p1))
    (hu2 : ud2 * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ un2 * p2 ^ (2 * m.factorization p2))
    (hu3 : ud3 * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ un3 * p3 ^ (2 * m.factorization p3))
    (hd1_le : ud1 ≤ p1 ^ (2 * m.factorization p1))
    (hd2_le : ud2 ≤ p2 ^ (2 * m.factorization p2))
    (hd3_le : ud3 ≤ p3 ^ (2 * m.factorization p3))
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hr_lo : 27 * (d1 * d2 * d3 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * (Nlo ^ 2 + Nlo + 1)))
    (hr_up : 26 * (un1 * un2 * un3 * Mup) < 27 * (ud1 * ud2 * ud3 * (Mup - 1))) : False := by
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
  · have hu4 := up_mono (e := m.factorization p4) hp4 hM1 hup
    have hU := up_step (up_step (up_step hu1 hu2) hu3) hu4
    rw [← hmsq, ← hs0] at hU
    have h4p : Mup - 1 < p4 ^ (2 * m.factorization p4) :=
      lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
        (le_trans hup (Nat.le_self_pow (by linarith only [he4]) p4))
    have h123 : ud1 * ud2 * ud3 ≤
        p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) :=
      Nat.mul_le_mul (Nat.mul_le_mul hd1_le hd2_le) hd3_le
    have hDm : ud1 * ud2 * ud3 * (Mup - 1) < m ^ 2 := by
      rw [hmsq]
      calc ud1 * ud2 * ud3 * (Mup - 1)
          ≤ p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * (Mup - 1) :=
            Nat.mul_le_mul_right (Mup - 1) h123
        _ < p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) :=
            Nat.mul_lt_mul_of_pos_left h4p
              (mul_pos (mul_pos (pow_pos hp1.pos _) (pow_pos hp2.pos _)) (pow_pos hp3.pos _))
    exact elim_upper27 heq hm0 hDm hU hr_up

private lemma gap_887_907 {q : ℕ} (hq : q.Prime) : q ≤ 887 ∨ 907 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1297_1301 {q : ℕ} (hq : q.Prime) : q ≤ 1297 ∨ 1301 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1741_1747 {q : ℕ} (hq : q.Prime) : q ≤ 1741 ∨ 1747 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2221_2237 {q : ℕ} (hq : q.Prime) : q ≤ 2221 ∨ 2237 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2237_2239 {q : ℕ} (hq : q.Prime) : q ≤ 2237 ∨ 2239 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2243_2251 {q : ℕ} (hq : q.Prime) : q ≤ 2243 ∨ 2251 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2251_2267 {q : ℕ} (hq : q.Prime) : q ≤ 2251 ∨ 2267 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2287_2293 {q : ℕ} (hq : q.Prime) : q ≤ 2287 ∨ 2293 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2297_2309 {q : ℕ} (hq : q.Prime) : q ≤ 2297 ∨ 2309 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2311_2333 {q : ℕ} (hq : q.Prime) : q ≤ 2311 ∨ 2333 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2333_2339 {q : ℕ} (hq : q.Prime) : q ≤ 2333 ∨ 2339 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2341_2347 {q : ℕ} (hq : q.Prime) : q ≤ 2341 ∨ 2347 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2357_2371 {q : ℕ} (hq : q.Prime) : q ≤ 2357 ∨ 2371 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2383_2389 {q : ℕ} (hq : q.Prime) : q ≤ 2383 ∨ 2389 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2393_2399 {q : ℕ} (hq : q.Prime) : q ≤ 2393 ∨ 2399 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2399_2411 {q : ℕ} (hq : q.Prime) : q ≤ 2399 ∨ 2411 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2423_2437 {q : ℕ} (hq : q.Prime) : q ≤ 2423 ∨ 2437 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2441_2447 {q : ℕ} (hq : q.Prime) : q ≤ 2441 ∨ 2447 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2459_2467 {q : ℕ} (hq : q.Prime) : q ≤ 2459 ∨ 2467 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2477_2503 {q : ℕ} (hq : q.Prime) : q ≤ 2477 ∨ 2503 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2503_2521 {q : ℕ} (hq : q.Prime) : q ≤ 2503 ∨ 2521 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2521_2531 {q : ℕ} (hq : q.Prime) : q ≤ 2521 ∨ 2531 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2531_2539 {q : ℕ} (hq : q.Prime) : q ≤ 2531 ∨ 2539 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2543_2549 {q : ℕ} (hq : q.Prime) : q ≤ 2543 ∨ 2549 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2557_2579 {q : ℕ} (hq : q.Prime) : q ≤ 2557 ∨ 2579 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2593_2609 {q : ℕ} (hq : q.Prime) : q ≤ 2593 ∨ 2609 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2609_2617 {q : ℕ} (hq : q.Prime) : q ≤ 2609 ∨ 2617 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2633_2647 {q : ℕ} (hq : q.Prime) : q ≤ 2633 ∨ 2647 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2677_2683 {q : ℕ} (hq : q.Prime) : q ≤ 2677 ∨ 2683 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2689_2693 {q : ℕ} (hq : q.Prime) : q ≤ 2689 ∨ 2693 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2699_2707 {q : ℕ} (hq : q.Prime) : q ≤ 2699 ∨ 2707 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2719_2729 {q : ℕ} (hq : q.Prime) : q ≤ 2719 ∨ 2729 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2741_2749 {q : ℕ} (hq : q.Prime) : q ≤ 2741 ∨ 2749 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2749_2753 {q : ℕ} (hq : q.Prime) : q ≤ 2749 ∨ 2753 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2753_2767 {q : ℕ} (hq : q.Prime) : q ≤ 2753 ∨ 2767 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2767_2777 {q : ℕ} (hq : q.Prime) : q ≤ 2767 ∨ 2777 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2777_2789 {q : ℕ} (hq : q.Prime) : q ≤ 2777 ∨ 2789 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2819_2833 {q : ℕ} (hq : q.Prime) : q ≤ 2819 ∨ 2833 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2857_2861 {q : ℕ} (hq : q.Prime) : q ≤ 2857 ∨ 2861 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2861_2879 {q : ℕ} (hq : q.Prime) : q ≤ 2861 ∨ 2879 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2903_2909 {q : ℕ} (hq : q.Prime) : q ≤ 2903 ∨ 2909 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2927_2939 {q : ℕ} (hq : q.Prime) : q ≤ 2927 ∨ 2939 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2963_2969 {q : ℕ} (hq : q.Prime) : q ≤ 2963 ∨ 2969 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2971_2999 {q : ℕ} (hq : q.Prime) : q ≤ 2971 ∨ 2999 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2999_3001 {q : ℕ} (hq : q.Prime) : q ≤ 2999 ∨ 3001 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3001_3011 {q : ℕ} (hq : q.Prime) : q ≤ 3001 ∨ 3011 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3049_3061 {q : ℕ} (hq : q.Prime) : q ≤ 3049 ∨ 3061 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3067_3079 {q : ℕ} (hq : q.Prime) : q ≤ 3067 ∨ 3079 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3089_3109 {q : ℕ} (hq : q.Prime) : q ≤ 3089 ∨ 3109 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3109_3119 {q : ℕ} (hq : q.Prime) : q ≤ 3109 ∨ 3119 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3121_3137 {q : ℕ} (hq : q.Prime) : q ≤ 3121 ∨ 3137 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3167_3169 {q : ℕ} (hq : q.Prime) : q ≤ 3167 ∨ 3169 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3169_3181 {q : ℕ} (hq : q.Prime) : q ≤ 3169 ∨ 3181 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3209_3217 {q : ℕ} (hq : q.Prime) : q ≤ 3209 ∨ 3217 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3217_3221 {q : ℕ} (hq : q.Prime) : q ≤ 3217 ∨ 3221 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3253_3257 {q : ℕ} (hq : q.Prime) : q ≤ 3253 ∨ 3257 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3259_3271 {q : ℕ} (hq : q.Prime) : q ≤ 3259 ∨ 3271 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3271_3299 {q : ℕ} (hq : q.Prime) : q ≤ 3271 ∨ 3299 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3361_3371 {q : ℕ} (hq : q.Prime) : q ≤ 3361 ∨ 3371 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3373_3389 {q : ℕ} (hq : q.Prime) : q ≤ 3373 ∨ 3389 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3391_3407 {q : ℕ} (hq : q.Prime) : q ≤ 3391 ∨ 3407 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3413_3433 {q : ℕ} (hq : q.Prime) : q ≤ 3413 ∨ 3433 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3499_3511 {q : ℕ} (hq : q.Prime) : q ≤ 3499 ∨ 3511 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3547_3557 {q : ℕ} (hq : q.Prime) : q ≤ 3547 ∨ 3557 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3583_3593 {q : ℕ} (hq : q.Prime) : q ≤ 3583 ∨ 3593 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3593_3607 {q : ℕ} (hq : q.Prime) : q ≤ 3593 ∨ 3607 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3617_3623 {q : ℕ} (hq : q.Prime) : q ≤ 3617 ∨ 3623 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3623_3631 {q : ℕ} (hq : q.Prime) : q ≤ 3623 ∨ 3631 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3643_3659 {q : ℕ} (hq : q.Prime) : q ≤ 3643 ∨ 3659 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3677_3691 {q : ℕ} (hq : q.Prime) : q ≤ 3677 ∨ 3691 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3701_3709 {q : ℕ} (hq : q.Prime) : q ≤ 3701 ∨ 3709 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3779_3793 {q : ℕ} (hq : q.Prime) : q ≤ 3779 ∨ 3793 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3803_3821 {q : ℕ} (hq : q.Prime) : q ≤ 3803 ∨ 3821 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3853_3863 {q : ℕ} (hq : q.Prime) : q ≤ 3853 ∨ 3863 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3877_3881 {q : ℕ} (hq : q.Prime) : q ≤ 3877 ∨ 3881 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3923_3929 {q : ℕ} (hq : q.Prime) : q ≤ 3923 ∨ 3929 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3929_3931 {q : ℕ} (hq : q.Prime) : q ≤ 3929 ∨ 3931 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3967_3989 {q : ℕ} (hq : q.Prime) : q ≤ 3967 ∨ 3989 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3989_4001 {q : ℕ} (hq : q.Prime) : q ≤ 3989 ∨ 4001 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4027_4049 {q : ℕ} (hq : q.Prime) : q ≤ 4027 ∨ 4049 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4111_4127 {q : ℕ} (hq : q.Prime) : q ≤ 4111 ∨ 4127 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4177_4201 {q : ℕ} (hq : q.Prime) : q ≤ 4177 ∨ 4201 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4261_4271 {q : ℕ} (hq : q.Prime) : q ≤ 4261 ∨ 4271 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4271_4273 {q : ℕ} (hq : q.Prime) : q ≤ 4271 ∨ 4273 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4363_4373 {q : ℕ} (hq : q.Prime) : q ≤ 4363 ∨ 4373 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4421_4423 {q : ℕ} (hq : q.Prime) : q ≤ 4421 ∨ 4423 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4457_4463 {q : ℕ} (hq : q.Prime) : q ≤ 4457 ∨ 4463 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4463_4481 {q : ℕ} (hq : q.Prime) : q ≤ 4463 ∨ 4481 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4507_4513 {q : ℕ} (hq : q.Prime) : q ≤ 4507 ∨ 4513 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4523_4547 {q : ℕ} (hq : q.Prime) : q ≤ 4523 ∨ 4547 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4621_4637 {q : ℕ} (hq : q.Prime) : q ≤ 4621 ∨ 4637 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4733_4751 {q : ℕ} (hq : q.Prime) : q ≤ 4733 ∨ 4751 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4813_4817 {q : ℕ} (hq : q.Prime) : q ≤ 4813 ∨ 4817 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4831_4861 {q : ℕ} (hq : q.Prime) : q ≤ 4831 ∨ 4861 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4877_4889 {q : ℕ} (hq : q.Prime) : q ≤ 4877 ∨ 4889 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4973_4987 {q : ℕ} (hq : q.Prime) : q ≤ 4973 ∨ 4987 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_5039_5051 {q : ℕ} (hq : q.Prime) : q ≤ 5039 ∨ 5051 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_5087_5099 {q : ℕ} (hq : q.Prime) : q ≤ 5087 ∨ 5099 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_5099_5101 {q : ℕ} (hq : q.Prime) : q ≤ 5099 ∨ 5101 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_5119_5147 {q : ℕ} (hq : q.Prime) : q ≤ 5119 ∨ 5147 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_5171_5179 {q : ℕ} (hq : q.Prime) : q ≤ 5171 ∨ 5179 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_5351_5381 {q : ℕ} (hq : q.Prime) : q ≤ 5351 ∨ 5381 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_5519_5521 {q : ℕ} (hq : q.Prime) : q ≤ 5519 ∨ 5521 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_5521_5527 {q : ℕ} (hq : q.Prime) : q ≤ 5521 ∨ 5527 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_5813_5821 {q : ℕ} (hq : q.Prime) : q ≤ 5813 ∨ 5821 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_5821_5827 {q : ℕ} (hq : q.Prime) : q ≤ 5821 ∨ 5827 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_5953_5981 {q : ℕ} (hq : q.Prime) : q ≤ 5953 ∨ 5981 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_6079_6089 {q : ℕ} (hq : q.Prime) : q ≤ 6079 ∨ 6089 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_6203_6211 {q : ℕ} (hq : q.Prime) : q ≤ 6203 ∨ 6211 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_7019_7027 {q : ℕ} (hq : q.Prime) : q ≤ 7019 ∨ 7027 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_7027_7039 {q : ℕ} (hq : q.Prime) : q ≤ 7027 ∨ 7039 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_7193_7207 {q : ℕ} (hq : q.Prime) : q ≤ 7193 ∨ 7207 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_7253_7283 {q : ℕ} (hq : q.Prime) : q ≤ 7253 ∨ 7283 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_7643_7649 {q : ℕ} (hq : q.Prime) : q ≤ 7643 ∨ 7649 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_7759_7789 {q : ℕ} (hq : q.Prime) : q ≤ 7759 ∨ 7789 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_7853_7867 {q : ℕ} (hq : q.Prime) : q ≤ 7853 ∨ 7867 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_7993_8009 {q : ℕ} (hq : q.Prime) : q ≤ 7993 ∨ 8009 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_8009_8011 {q : ℕ} (hq : q.Prime) : q ≤ 8009 ∨ 8011 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_8243_8263 {q : ℕ} (hq : q.Prime) : q ≤ 8243 ∨ 8263 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_8317_8329 {q : ℕ} (hq : q.Prime) : q ≤ 8317 ∨ 8329 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_8329_8353 {q : ℕ} (hq : q.Prime) : q ≤ 8329 ∨ 8353 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_8581_8597 {q : ℕ} (hq : q.Prime) : q ≤ 8581 ∨ 8597 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_8761_8779 {q : ℕ} (hq : q.Prime) : q ≤ 8761 ∨ 8779 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_8863_8867 {q : ℕ} (hq : q.Prime) : q ≤ 8863 ∨ 8867 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_8867_8887 {q : ℕ} (hq : q.Prime) : q ≤ 8867 ∨ 8887 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_9839_9851 {q : ℕ} (hq : q.Prime) : q ≤ 9839 ∨ 9851 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_10499_10501 {q : ℕ} (hq : q.Prime) : q ≤ 10499 ∨ 10501 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_10501_10513 {q : ℕ} (hq : q.Prime) : q ≤ 10501 ∨ 10513 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_11423_11437 {q : ℕ} (hq : q.Prime) : q ≤ 11423 ∨ 11437 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_11437_11443 {q : ℕ} (hq : q.Prime) : q ≤ 11437 ∨ 11443 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_11971_11981 {q : ℕ} (hq : q.Prime) : q ≤ 11971 ∨ 11981 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_12163_12197 {q : ℕ} (hq : q.Prime) : q ≤ 12163 ∨ 12197 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_12781_12791 {q : ℕ} (hq : q.Prime) : q ≤ 12781 ∨ 12791 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_12791_12799 {q : ℕ} (hq : q.Prime) : q ≤ 12791 ∨ 12799 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_13477_13487 {q : ℕ} (hq : q.Prime) : q ≤ 13477 ∨ 13487 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_13487_13499 {q : ℕ} (hq : q.Prime) : q ≤ 13487 ∨ 13499 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_13967_13997 {q : ℕ} (hq : q.Prime) : q ≤ 13967 ∨ 13997 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_13999_14009 {q : ℕ} (hq : q.Prime) : q ≤ 13999 ∨ 14009 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_15817_15823 {q : ℕ} (hq : q.Prime) : q ≤ 15817 ∨ 15823 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_15823_15859 {q : ℕ} (hq : q.Prime) : q ≤ 15823 ∨ 15859 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_17351_17359 {q : ℕ} (hq : q.Prime) : q ≤ 17351 ∨ 17359 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_17359_17377 {q : ℕ} (hq : q.Prime) : q ≤ 17359 ∨ 17377 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_18719_18731 {q : ℕ} (hq : q.Prime) : q ≤ 18719 ∨ 18731 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_18743_18749 {q : ℕ} (hq : q.Prime) : q ≤ 18743 ∨ 18749 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_20359_20369 {q : ℕ} (hq : q.Prime) : q ≤ 20359 ∨ 20369 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_20369_20389 {q : ℕ} (hq : q.Prime) : q ≤ 20369 ∨ 20389 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_23879_23887 {q : ℕ} (hq : q.Prime) : q ≤ 23879 ∨ 23887 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_23909_23911 {q : ℕ} (hq : q.Prime) : q ≤ 23909 ∨ 23911 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_27779_27791 {q : ℕ} (hq : q.Prime) : q ≤ 27779 ∨ 27791 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_27817_27823 {q : ℕ} (hq : q.Prime) : q ≤ 27817 ∨ 27823 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_35051_35053 {q : ℕ} (hq : q.Prime) : q ≤ 35051 ∨ 35053 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_35111_35117 {q : ℕ} (hq : q.Prime) : q ≤ 35111 ∨ 35117 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_37003_37013 {q : ℕ} (hq : q.Prime) : q ≤ 37003 ∨ 37013 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_37061_37087 {q : ℕ} (hq : q.Prime) : q ≤ 37061 ∨ 37087 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_99241_99251 {q : ℕ} (hq : q.Prime) : q ≤ 99241 ∨ 99251 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_99721_99733 {q : ℕ} (hq : q.Prime) : q ≤ 99721 ∨ 99733 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_187277_187303 {q : ℕ} (hq : q.Prime) : q ≤ 187277 ∨ 187303 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_189011_189017 {q : ℕ} (hq : q.Prime) : q ≤ 189011 ∨ 189017 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1811683_1811723 {q : ℕ} (hq : q.Prime) : q ≤ 1811683 ∨ 1811723 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1987217_1987231 {q : ℕ} (hq : q.Prime) : q ≤ 1987217 ∨ 1987231 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma lo_std_1 {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) :
    (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  have h := sigma_p2e_lower hp he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_std_2_m3 {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) (hp3 : p % 3 = 1)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have hsq : p ^ 2 ∣ m := hm3 p hp hd hp3
  have he2 : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_std_2_m7 {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) (hp7 : p % 7 = 2 ∨ p % 7 = 4)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have hsq : p ^ 2 ∣ m := hm7 p hp hd hp7
  have he2 : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma close_lo4_trivial {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hr_lo : 27 * (d1 * d2 * d3) ≤ 26 * (n1 * n2 * n3)) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hl4 : 1 * p4 ^ (2 * m.factorization p4) ≤ 1 * sigma 1 (p4 ^ (2 * m.factorization p4)) := by
    simpa using self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  have hL := lo_step (lo_step (lo_step hl1 hl2) hl3) hl4
  rw [← hmsq, ← hs0] at hL
  exact elim_lower27 (by positivity) heq hm0 hL (by simpa using hr_lo)

private lemma primes_571_571 {q : ℕ} (h1 : 571 ≤ q) (h2 : q ≤ 571) (_hq : q.Prime) :
    q ∈ ({571} : Finset ℕ) := by
  rw [Nat.le_antisymm h2 h1]; simp

private lemma primes_573_651 {q : ℕ} (h1 : 573 ≤ q) (h2 : q ≤ 651) (hq : q.Prime) :
    q ∈ ({577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_652_730 {q : ℕ} (h1 : 652 ≤ q) (h2 : q ≤ 730) (hq : q.Prime) :
    q ∈ ({653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_573_730 {q : ℕ} (h1 : 573 ≤ q) (h2 : q ≤ 730) (hq : q.Prime) :
    q ∈ ({577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727} : Finset ℕ) := by
  by_cases hm : q ≤ 651
  · have h := primes_573_651 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_652_730 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_731_809 {q : ℕ} (h1 : 731 ≤ q) (h2 : q ≤ 809) (hq : q.Prime) :
    q ∈ ({733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_810_887 {q : ℕ} (h1 : 810 ≤ q) (h2 : q ≤ 887) (hq : q.Prime) :
    q ∈ ({811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_731_887 {q : ℕ} (h1 : 731 ≤ q) (h2 : q ≤ 887) (hq : q.Prime) :
    q ∈ ({733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887} : Finset ℕ) := by
  by_cases hm : q ≤ 809
  · have h := primes_731_809 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_810_887 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_573_887 {q : ℕ} (h1 : 573 ≤ q) (h2 : q ≤ 887) (hq : q.Prime) :
    q ∈ ({577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887} : Finset ℕ) := by
  by_cases hm : q ≤ 730
  · have h := primes_573_730 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_731_887 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_907_955 {q : ℕ} (h1 : 907 ≤ q) (h2 : q ≤ 955) (hq : q.Prime) :
    q ∈ ({907, 911, 919, 929, 937, 941, 947, 953} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_956_1004 {q : ℕ} (h1 : 956 ≤ q) (h2 : q ≤ 1004) (hq : q.Prime) :
    q ∈ ({967, 971, 977, 983, 991, 997} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_907_1004 {q : ℕ} (h1 : 907 ≤ q) (h2 : q ≤ 1004) (hq : q.Prime) :
    q ∈ ({907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997} : Finset ℕ) := by
  by_cases hm : q ≤ 955
  · have h := primes_907_955 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_956_1004 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1005_1053 {q : ℕ} (h1 : 1005 ≤ q) (h2 : q ≤ 1053) (hq : q.Prime) :
    q ∈ ({1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1054_1102 {q : ℕ} (h1 : 1054 ≤ q) (h2 : q ≤ 1102) (hq : q.Prime) :
    q ∈ ({1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1005_1102 {q : ℕ} (h1 : 1005 ≤ q) (h2 : q ≤ 1102) (hq : q.Prime) :
    q ∈ ({1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 1053
  · have h := primes_1005_1053 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1054_1102 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_907_1102 {q : ℕ} (h1 : 907 ≤ q) (h2 : q ≤ 1102) (hq : q.Prime) :
    q ∈ ({907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 1004
  · have h := primes_907_1004 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1005_1102 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1103_1151 {q : ℕ} (h1 : 1103 ≤ q) (h2 : q ≤ 1151) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1152_1200 {q : ℕ} (h1 : 1152 ≤ q) (h2 : q ≤ 1200) (hq : q.Prime) :
    q ∈ ({1153, 1163, 1171, 1181, 1187, 1193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1103_1200 {q : ℕ} (h1 : 1103 ≤ q) (h2 : q ≤ 1200) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193} : Finset ℕ) := by
  by_cases hm : q ≤ 1151
  · have h := primes_1103_1151 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1152_1200 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1201_1249 {q : ℕ} (h1 : 1201 ≤ q) (h2 : q ≤ 1249) (hq : q.Prime) :
    q ∈ ({1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1250_1297 {q : ℕ} (h1 : 1250 ≤ q) (h2 : q ≤ 1297) (hq : q.Prime) :
    q ∈ ({1259, 1277, 1279, 1283, 1289, 1291, 1297} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1201_1297 {q : ℕ} (h1 : 1201 ≤ q) (h2 : q ≤ 1297) (hq : q.Prime) :
    q ∈ ({1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297} : Finset ℕ) := by
  by_cases hm : q ≤ 1249
  · have h := primes_1201_1249 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1250_1297 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1103_1297 {q : ℕ} (h1 : 1103 ≤ q) (h2 : q ≤ 1297) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297} : Finset ℕ) := by
  by_cases hm : q ≤ 1200
  · have h := primes_1103_1200 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1201_1297 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_907_1297 {q : ℕ} (h1 : 907 ≤ q) (h2 : q ≤ 1297) (hq : q.Prime) :
    q ∈ ({907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297} : Finset ℕ) := by
  by_cases hm : q ≤ 1102
  · have h := primes_907_1102 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1103_1297 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1301_1356 {q : ℕ} (h1 : 1301 ≤ q) (h2 : q ≤ 1356) (hq : q.Prime) :
    q ∈ ({1301, 1303, 1307, 1319, 1321, 1327} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1357_1411 {q : ℕ} (h1 : 1357 ≤ q) (h2 : q ≤ 1411) (hq : q.Prime) :
    q ∈ ({1361, 1367, 1373, 1381, 1399, 1409} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1301_1411 {q : ℕ} (h1 : 1301 ≤ q) (h2 : q ≤ 1411) (hq : q.Prime) :
    q ∈ ({1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409} : Finset ℕ) := by
  by_cases hm : q ≤ 1356
  · have h := primes_1301_1356 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1357_1411 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1412_1466 {q : ℕ} (h1 : 1412 ≤ q) (h2 : q ≤ 1466) (hq : q.Prime) :
    q ∈ ({1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1467_1521 {q : ℕ} (h1 : 1467 ≤ q) (h2 : q ≤ 1521) (hq : q.Prime) :
    q ∈ ({1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1412_1521 {q : ℕ} (h1 : 1412 ≤ q) (h2 : q ≤ 1521) (hq : q.Prime) :
    q ∈ ({1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511} : Finset ℕ) := by
  by_cases hm : q ≤ 1466
  · have h := primes_1412_1466 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1467_1521 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1301_1521 {q : ℕ} (h1 : 1301 ≤ q) (h2 : q ≤ 1521) (hq : q.Prime) :
    q ∈ ({1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511} : Finset ℕ) := by
  by_cases hm : q ≤ 1411
  · have h := primes_1301_1411 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1412_1521 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1522_1576 {q : ℕ} (h1 : 1522 ≤ q) (h2 : q ≤ 1576) (hq : q.Prime) :
    q ∈ ({1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1577_1631 {q : ℕ} (h1 : 1577 ≤ q) (h2 : q ≤ 1631) (hq : q.Prime) :
    q ∈ ({1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1522_1631 {q : ℕ} (h1 : 1522 ≤ q) (h2 : q ≤ 1631) (hq : q.Prime) :
    q ∈ ({1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627} : Finset ℕ) := by
  by_cases hm : q ≤ 1576
  · have h := primes_1522_1576 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1577_1631 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1632_1686 {q : ℕ} (h1 : 1632 ≤ q) (h2 : q ≤ 1686) (hq : q.Prime) :
    q ∈ ({1637, 1657, 1663, 1667, 1669} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1687_1741 {q : ℕ} (h1 : 1687 ≤ q) (h2 : q ≤ 1741) (hq : q.Prime) :
    q ∈ ({1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1632_1741 {q : ℕ} (h1 : 1632 ≤ q) (h2 : q ≤ 1741) (hq : q.Prime) :
    q ∈ ({1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741} : Finset ℕ) := by
  by_cases hm : q ≤ 1686
  · have h := primes_1632_1686 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1687_1741 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1522_1741 {q : ℕ} (h1 : 1522 ≤ q) (h2 : q ≤ 1741) (hq : q.Prime) :
    q ∈ ({1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741} : Finset ℕ) := by
  by_cases hm : q ≤ 1631
  · have h := primes_1522_1631 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1632_1741 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1301_1741 {q : ℕ} (h1 : 1301 ≤ q) (h2 : q ≤ 1741) (hq : q.Prime) :
    q ∈ ({1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741} : Finset ℕ) := by
  by_cases hm : q ≤ 1521
  · have h := primes_1301_1521 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1522_1741 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1747_1806 {q : ℕ} (h1 : 1747 ≤ q) (h2 : q ≤ 1806) (hq : q.Prime) :
    q ∈ ({1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1807_1865 {q : ℕ} (h1 : 1807 ≤ q) (h2 : q ≤ 1865) (hq : q.Prime) :
    q ∈ ({1811, 1823, 1831, 1847, 1861} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1747_1865 {q : ℕ} (h1 : 1747 ≤ q) (h2 : q ≤ 1865) (hq : q.Prime) :
    q ∈ ({1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861} : Finset ℕ) := by
  by_cases hm : q ≤ 1806
  · have h := primes_1747_1806 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1807_1865 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1866_1925 {q : ℕ} (h1 : 1866 ≤ q) (h2 : q ≤ 1925) (hq : q.Prime) :
    q ∈ ({1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1926_1984 {q : ℕ} (h1 : 1926 ≤ q) (h2 : q ≤ 1984) (hq : q.Prime) :
    q ∈ ({1931, 1933, 1949, 1951, 1973, 1979} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1866_1984 {q : ℕ} (h1 : 1866 ≤ q) (h2 : q ≤ 1984) (hq : q.Prime) :
    q ∈ ({1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979} : Finset ℕ) := by
  by_cases hm : q ≤ 1925
  · have h := primes_1866_1925 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1926_1984 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1747_1984 {q : ℕ} (h1 : 1747 ≤ q) (h2 : q ≤ 1984) (hq : q.Prime) :
    q ∈ ({1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979} : Finset ℕ) := by
  by_cases hm : q ≤ 1865
  · have h := primes_1747_1865 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1866_1984 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1985_2044 {q : ℕ} (h1 : 1985 ≤ q) (h2 : q ≤ 2044) (hq : q.Prime) :
    q ∈ ({1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_2045_2103 {q : ℕ} (h1 : 2045 ≤ q) (h2 : q ≤ 2103) (hq : q.Prime) :
    q ∈ ({2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1985_2103 {q : ℕ} (h1 : 1985 ≤ q) (h2 : q ≤ 2103) (hq : q.Prime) :
    q ∈ ({1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099} : Finset ℕ) := by
  by_cases hm : q ≤ 2044
  · have h := primes_1985_2044 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_2045_2103 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_2104_2162 {q : ℕ} (h1 : 2104 ≤ q) (h2 : q ≤ 2162) (hq : q.Prime) :
    q ∈ ({2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_2163_2221 {q : ℕ} (h1 : 2163 ≤ q) (h2 : q ≤ 2221) (hq : q.Prime) :
    q ∈ ({2179, 2203, 2207, 2213, 2221} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_2104_2221 {q : ℕ} (h1 : 2104 ≤ q) (h2 : q ≤ 2221) (hq : q.Prime) :
    q ∈ ({2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221} : Finset ℕ) := by
  by_cases hm : q ≤ 2162
  · have h := primes_2104_2162 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_2163_2221 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1985_2221 {q : ℕ} (h1 : 1985 ≤ q) (h2 : q ≤ 2221) (hq : q.Prime) :
    q ∈ ({1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221} : Finset ℕ) := by
  by_cases hm : q ≤ 2103
  · have h := primes_1985_2103 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_2104_2221 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1747_2221 {q : ℕ} (h1 : 1747 ≤ q) (h2 : q ≤ 2221) (hq : q.Prime) :
    q ∈ ({1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221} : Finset ℕ) := by
  by_cases hm : q ≤ 1984
  · have h := primes_1747_1984 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1985_2221 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private abbrev HBads (m : ℕ) : Prop :=
  ¬ 3 ∣ sigma 1 (m ^ 2) ∧ ¬ 5 ∣ sigma 1 (m ^ 2) ∧ ¬ 7 ∣ sigma 1 (m ^ 2) ∧ ¬ 17 ∣ sigma 1 (m ^ 2) ∧ ¬ 19 ∣ sigma 1 (m ^ 2) ∧ ¬ 29 ∣ sigma 1 (m ^ 2) ∧ ¬ 31 ∣ sigma 1 (m ^ 2) ∧ ¬ 41 ∣ sigma 1 (m ^ 2) ∧ ¬ 43 ∣ sigma 1 (m ^ 2) ∧ ¬ 53 ∣ sigma 1 (m ^ 2) ∧ ¬ 67 ∣ sigma 1 (m ^ 2)

private lemma lo_571_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 571 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    3690815493368791486045349861 * 571 ^ (2 * m.factorization 571) ≤ 3684351718424187648066286201 * sigma 1 (571 ^ (2 * m.factorization 571)) := by
  have hsq : 571 ^ 2 ∣ m := hm3 571 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 571 := ((by norm_num : Nat.Prime 571).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 571 := by
    by_contra hlt
    have heqk : m.factorization 571 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (571 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 571), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 571 := by
    by_contra hlt
    have heqk : m.factorization 571 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (571 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 571), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 571 := by
    by_contra hlt
    have heqk : m.factorization 571 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (571 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 571), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 571) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_593_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 593 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    5386168309002247824703683643 * 593 ^ (2 * m.factorization 593) ≤ 5377085394484537457377033249 * sigma 1 (593 ^ (2 * m.factorization 593)) := by
  have he1 : 1 ≤ m.factorization 593 := ((by norm_num : Nat.Prime 593).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 593 := by
    by_contra hlt
    have heqk : m.factorization 593 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 163 ∣ sigma 1 (593 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 593), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 163 (by norm_num) (by norm_num) euler_bad_163 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 593 := by
    by_contra hlt
    have heqk : m.factorization 593 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (593 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 593), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 593 := by
    by_contra hlt
    have heqk : m.factorization 593 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 113 ∣ sigma 1 (593 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 593), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 113 (by norm_num) (by norm_num) euler_bad_113 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 593 := by
    by_contra hlt
    have heqk : m.factorization 593 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (593 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 593), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 593) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_601_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 601 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    47203049172612607 * 601 ^ (2 * m.factorization 601) ≤ 47124508325403601 * sigma 1 (601 ^ (2 * m.factorization 601)) := by
  have hsq : 601 ^ 2 ∣ m := hm3 601 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 601 := ((by norm_num : Nat.Prime 601).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 601 := by
    by_contra hlt
    have heqk : m.factorization 601 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (601 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 601), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 601) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_631_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 631 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    3990626854076403638058349718037553 * 631 ^ (2 * m.factorization 631) ≤ 3984302564291813457966339655092961 * sigma 1 (631 ^ (2 * m.factorization 631)) := by
  have hsq : 631 ^ 2 ∣ m := hm3 631 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 631 := ((by norm_num : Nat.Prime 631).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 631 := by
    by_contra hlt
    have heqk : m.factorization 631 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (631 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 631), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 631 := by
    by_contra hlt
    have heqk : m.factorization 631 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (631 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 631), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 631 := by
    by_contra hlt
    have heqk : m.factorization 631 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (631 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 631), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 631 := by
    by_contra hlt
    have heqk : m.factorization 631 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 89 ∣ sigma 1 (631 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 631), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 89 (by norm_num) (by norm_num) euler_bad_89 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 631) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_641_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 641 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    11728928821548535306061859211 * 641 ^ (2 * m.factorization 641) ≤ 11710630960672484548954118401 * sigma 1 (641 ^ (2 * m.factorization 641)) := by
  have hsq : 641 ^ 2 ∣ m := hm7 641 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 641 := ((by norm_num : Nat.Prime 641).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 641 := by
    by_contra hlt
    have heqk : m.factorization 641 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (641 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 641), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 641 := by
    by_contra hlt
    have heqk : m.factorization 641 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 281 ∣ sigma 1 (641 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 641), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 281 (by norm_num) (by norm_num) euler_bad_281 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 641 := by
    by_contra hlt
    have heqk : m.factorization 641 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (641 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 641), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 641) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_647_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 647 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    175504754161 * 647 ^ (2 * m.factorization 647) ≤ 175233494881 * sigma 1 (647 ^ (2 * m.factorization 647)) := by
  have he1 : 1 ≤ m.factorization 647 := ((by norm_num : Nat.Prime 647).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 647 := by
    by_contra hlt
    have heqk : m.factorization 647 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 211 ∣ sigma 1 (647 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 647), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 211 (by norm_num) (by norm_num) euler_bad_211 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 647) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_653_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 653 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    77650574495881843 * 653 ^ (2 * m.factorization 653) ≤ 77531660905535929 * sigma 1 (653 ^ (2 * m.factorization 653)) := by
  have hsq : 653 ^ 2 ∣ m := hm7 653 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 653 := ((by norm_num : Nat.Prime 653).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 653 := by
    by_contra hlt
    have heqk : m.factorization 653 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (653 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 653), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 653) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_661_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 661 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    15946747540943146154917110311 * 661 ^ (2 * m.factorization 661) ≤ 15922622355555940184939928601 * sigma 1 (661 ^ (2 * m.factorization 661)) := by
  have hsq : 661 ^ 2 ∣ m := hm3 661 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 661 := ((by norm_num : Nat.Prime 661).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 661 := by
    by_contra hlt
    have heqk : m.factorization 661 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (661 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 661), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 661 := by
    by_contra hlt
    have heqk : m.factorization 661 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (661 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 661), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 661 := by
    by_contra hlt
    have heqk : m.factorization 661 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (661 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 661), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 661) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_691_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 691 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    24854751785966517721989384461 * 691 ^ (2 * m.factorization 691) ≤ 24818782535914467768701411401 * sigma 1 (691 ^ (2 * m.factorization 691)) := by
  have hsq : 691 ^ 2 ∣ m := hm3 691 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 691 := ((by norm_num : Nat.Prime 691).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 691 := by
    by_contra hlt
    have heqk : m.factorization 691 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (691 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 691), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 691 := by
    by_contra hlt
    have heqk : m.factorization 691 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (691 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 691), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 691 := by
    by_contra hlt
    have heqk : m.factorization 691 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (691 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 691), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 691) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_719_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 719 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    36973737193949719296919196401 * 719 ^ (2 * m.factorization 719) ≤ 36922313359187619548244760801 * sigma 1 (719 ^ (2 * m.factorization 719)) := by
  have he1 : 1 ≤ m.factorization 719 := ((by norm_num : Nat.Prime 719).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 719 := by
    by_contra hlt
    have heqk : m.factorization 719 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 487 ∣ sigma 1 (719 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 719), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 487 (by norm_num) (by norm_num) euler_bad_487 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 719 := by
    by_contra hlt
    have heqk : m.factorization 719 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 401 ∣ sigma 1 (719 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 719), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 401 (by norm_num) (by norm_num) euler_bad_401 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 719 := by
    by_contra hlt
    have heqk : m.factorization 719 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (719 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 719), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 719 := by
    by_contra hlt
    have heqk : m.factorization 719 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (719 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 719), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 719) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_751_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 751 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    179646307754078257 * 751 ^ (2 * m.factorization 751) ≤ 179407098289692001 * sigma 1 (751 ^ (2 * m.factorization 751)) := by
  have hsq : 751 ^ 2 ∣ m := hm3 751 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 751 := ((by norm_num : Nat.Prime 751).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 751 := by
    by_contra hlt
    have heqk : m.factorization 751 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (751 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 751), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 751) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_811_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 811 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    123237925029945549681541051061 * 811 ^ (2 * m.factorization 811) ≤ 123085967045938218547531752601 * sigma 1 (811 ^ (2 * m.factorization 811)) := by
  have hsq : 811 ^ 2 ∣ m := hm3 811 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 811 := ((by norm_num : Nat.Prime 811).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 811 := by
    by_contra hlt
    have heqk : m.factorization 811 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (811 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 811), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 811 := by
    by_contra hlt
    have heqk : m.factorization 811 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 281 ∣ sigma 1 (811 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 811), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 281 (by norm_num) (by norm_num) euler_bad_281 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 811 := by
    by_contra hlt
    have heqk : m.factorization 811 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (811 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 811), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 811) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_821_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 821 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    139303130397786313066993951111 * 821 ^ (2 * m.factorization 821) ≤ 139133455452113004524890426201 * sigma 1 (821 ^ (2 * m.factorization 821)) := by
  have hsq : 821 ^ 2 ∣ m := hm7 821 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 821 := ((by norm_num : Nat.Prime 821).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 821 := by
    by_contra hlt
    have heqk : m.factorization 821 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (821 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 821), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 821 := by
    by_contra hlt
    have heqk : m.factorization 821 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (821 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 821), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 821 := by
    by_contra hlt
    have heqk : m.factorization 821 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (821 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 821), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 821) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_823_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 823 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    311119354403376793 * 823 ^ (2 * m.factorization 823) ≤ 310741323596082289 * sigma 1 (823 ^ (2 * m.factorization 823)) := by
  have hsq : 823 ^ 2 ∣ m := hm3 823 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 823 := ((by norm_num : Nat.Prime 823).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 823 := by
    by_contra hlt
    have heqk : m.factorization 823 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 271 ∣ sigma 1 (823 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 823), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 271 (by norm_num) (by norm_num) euler_bad_271 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 823) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_829_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 829 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    324976066035776611 * 829 ^ (2 * m.factorization 829) ≤ 324584056305938521 * sigma 1 (829 ^ (2 * m.factorization 829)) := by
  have hsq : 829 ^ 2 ∣ m := hm3 829 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 829 := ((by norm_num : Nat.Prime 829).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 829 := by
    by_contra hlt
    have heqk : m.factorization 829 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 461 ∣ sigma 1 (829 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 829), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 461 (by norm_num) (by norm_num) euler_bad_461 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 829) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_853_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 853 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    385659135509482843 * 853 ^ (2 * m.factorization 853) ≤ 385207014600327529 * sigma 1 (853 ^ (2 * m.factorization 853)) := by
  have hsq : 853 ^ 2 ∣ m := hm3 853 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 853 := ((by norm_num : Nat.Prime 853).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 853 := by
    by_contra hlt
    have heqk : m.factorization 853 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (853 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 853), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 853) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_877_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 877 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    269458210250114253815773020047 * 877 ^ (2 * m.factorization 877) ≤ 269150960295439095031490496649 * sigma 1 (877 ^ (2 * m.factorization 877)) := by
  have hsq : 877 ^ 2 ∣ m := hm3 877 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 877 := ((by norm_num : Nat.Prime 877).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 877 := by
    by_contra hlt
    have heqk : m.factorization 877 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (877 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 877), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 877 := by
    by_contra hlt
    have heqk : m.factorization 877 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (877 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 877), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 877 := by
    by_contra hlt
    have heqk : m.factorization 877 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (877 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 877), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 877) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_881_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 881 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    282002085693354792001351504411 * 881 ^ (2 * m.factorization 881) ≤ 281681992520036568627910696801 * sigma 1 (881 ^ (2 * m.factorization 881)) := by
  have he1 : 1 ≤ m.factorization 881 := ((by norm_num : Nat.Prime 881).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 881 := by
    by_contra hlt
    have heqk : m.factorization 881 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (881 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 881), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 881 := by
    by_contra hlt
    have heqk : m.factorization 881 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (881 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 881), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 881 := by
    by_contra hlt
    have heqk : m.factorization 881 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (881 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 881), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 881 := by
    by_contra hlt
    have heqk : m.factorization 881 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (881 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 881), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 881) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_907_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 907 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    377182869332354606600241676757 * 907 ^ (2 * m.factorization 907) ≤ 376767011703542749261101388249 * sigma 1 (907 ^ (2 * m.factorization 907)) := by
  have hsq : 907 ^ 2 ∣ m := hm3 907 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 907 := ((by norm_num : Nat.Prime 907).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 907 := by
    by_contra hlt
    have heqk : m.factorization 907 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (907 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 907 := by
    by_contra hlt
    have heqk : m.factorization 907 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (907 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 907 := by
    by_contra hlt
    have heqk : m.factorization 907 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (907 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 907) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_971_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 971 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    839001766234416877 * 971 ^ (2 * m.factorization 971) ≤ 838137706742929321 * sigma 1 (971 ^ (2 * m.factorization 971)) := by
  have he1 : 1 ≤ m.factorization 971 := ((by norm_num : Nat.Prime 971).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 971 := by
    by_contra hlt
    have heqk : m.factorization 971 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 79 ∣ sigma 1 (971 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 971), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 971 := by
    by_contra hlt
    have heqk : m.factorization 971 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (971 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 971), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 971) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_977_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 977 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    793214022767771541397334146747 * 977 ^ (2 * m.factorization 977) ≤ 792402135334027660597541583649 * sigma 1 (977 ^ (2 * m.factorization 977)) := by
  have hsq : 977 ^ 2 ∣ m := hm7 977 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 977 := ((by norm_num : Nat.Prime 977).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 977 := by
    by_contra hlt
    have heqk : m.factorization 977 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (977 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 977), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 977 := by
    by_contra hlt
    have heqk : m.factorization 977 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (977 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 977), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 977 := by
    by_contra hlt
    have heqk : m.factorization 977 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (977 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 977), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 977) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_983_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 983 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    934665260881 * 983 ^ (2 * m.factorization 983) ≤ 933714431521 * sigma 1 (983 ^ (2 * m.factorization 983)) := by
  have he1 : 1 ≤ m.factorization 983 := ((by norm_num : Nat.Prime 983).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 983 := by
    by_contra hlt
    have heqk : m.factorization 983 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 103 ∣ sigma 1 (983 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 983), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 103 (by norm_num) (by norm_num) euler_bad_103 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 983) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_991_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 991 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    948157286261299297 * 991 ^ (2 * m.factorization 991) ≤ 947200518061237441 * sigma 1 (991 ^ (2 * m.factorization 991)) := by
  have hsq : 991 ^ 2 ∣ m := hm3 991 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 991 := ((by norm_num : Nat.Prime 991).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 991 := by
    by_contra hlt
    have heqk : m.factorization 991 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (991 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 991), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 991) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1021_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1021 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1232205069420837021133426682111 * 1021 ^ (2 * m.factorization 1021) ≤ 1230998208432178023071591788201 * sigma 1 (1021 ^ (2 * m.factorization 1021)) := by
  have hsq : 1021 ^ 2 ∣ m := hm3 1021 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1021 := ((by norm_num : Nat.Prime 1021).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1021 := by
    by_contra hlt
    have heqk : m.factorization 1021 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1021 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1021), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1021 := by
    by_contra hlt
    have heqk : m.factorization 1021 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 197 ∣ sigma 1 (1021 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1021), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 197 (by norm_num) (by norm_num) euler_bad_197 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1021 := by
    by_contra hlt
    have heqk : m.factorization 1021 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1021 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1021), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1021) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1031_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1031 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1358338760044481087714791835161 * 1031 ^ (2 * m.factorization 1031) ≤ 1357021263671984015854738690801 * sigma 1 (1031 ^ (2 * m.factorization 1031)) := by
  have hsq : 1031 ^ 2 ∣ m := hm7 1031 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1031 := ((by norm_num : Nat.Prime 1031).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1031 := by
    by_contra hlt
    have heqk : m.factorization 1031 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1031 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1031 := by
    by_contra hlt
    have heqk : m.factorization 1031 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1031 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1031 := by
    by_contra hlt
    have heqk : m.factorization 1031 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (1031 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1031) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1039_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1039 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1467484996098689051884268954801 * 1039 ^ (2 * m.factorization 1039) ≤ 1466072594754994452219317781601 * sigma 1 (1039 ^ (2 * m.factorization 1039)) := by
  have hsq : 1039 ^ 2 ∣ m := hm3 1039 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1039 := ((by norm_num : Nat.Prime 1039).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1039 := by
    by_contra hlt
    have heqk : m.factorization 1039 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1039 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1039), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1039 := by
    by_contra hlt
    have heqk : m.factorization 1039 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1039 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1039), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1039 := by
    by_contra hlt
    have heqk : m.factorization 1039 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1039 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1039), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1039) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1049_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1049 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1212037782901 * 1049 ^ (2 * m.factorization 1049) ≤ 1210882360801 * sigma 1 (1049 ^ (2 * m.factorization 1049)) := by
  have he1 : 1 ≤ m.factorization 1049 := ((by norm_num : Nat.Prime 1049).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1049 := by
    by_contra hlt
    have heqk : m.factorization 1049 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 439 ∣ sigma 1 (1049 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1049), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 439 (by norm_num) (by norm_num) euler_bad_439 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1049) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1051_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1051 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1646040729817004980277960720261 * 1051 ^ (2 * m.factorization 1051) ≤ 1644474563565989751942777123001 * sigma 1 (1051 ^ (2 * m.factorization 1051)) := by
  have hsq : 1051 ^ 2 ∣ m := hm3 1051 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1051 := ((by norm_num : Nat.Prime 1051).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1051 := by
    by_contra hlt
    have heqk : m.factorization 1051 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1051 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1051), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1051 := by
    by_contra hlt
    have heqk : m.factorization 1051 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (1051 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1051), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1051 := by
    by_contra hlt
    have heqk : m.factorization 1051 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1051 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1051), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1051) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1061_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1061 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1427913245040268267 * 1061 ^ (2 * m.factorization 1061) ≤ 1426567426713180361 * sigma 1 (1061 ^ (2 * m.factorization 1061)) := by
  have hsq : 1061 ^ 2 ∣ m := hm7 1061 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1061 := ((by norm_num : Nat.Prime 1061).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1061 := by
    by_contra hlt
    have heqk : m.factorization 1061 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1061 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1061), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1061) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1087_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1087 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1651113709150307137 * 1087 ^ (2 * m.factorization 1087) ≤ 1649594745296443009 * sigma 1 (1087 ^ (2 * m.factorization 1087)) := by
  have hsq : 1087 ^ 2 ∣ m := hm3 1087 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1087 := ((by norm_num : Nat.Prime 1087).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1087 := by
    by_contra hlt
    have heqk : m.factorization 1087 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1087 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1087), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1087) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1093_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1093 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    2435561739614584773669373665143 * 1093 ^ (2 * m.factorization 1093) ≤ 2433333412313930990710847248249 * sigma 1 (1093 ^ (2 * m.factorization 1093)) := by
  have hsq : 1093 ^ 2 ∣ m := hm3 1093 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1093 := ((by norm_num : Nat.Prime 1093).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1093 := by
    by_contra hlt
    have heqk : m.factorization 1093 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1093 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1093), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1093 := by
    by_contra hlt
    have heqk : m.factorization 1093 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (1093 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1093), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1093 := by
    by_contra hlt
    have heqk : m.factorization 1093 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1093 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1093), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1093) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1103_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1103 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1802382626809496593 * 1103 ^ (2 * m.factorization 1103) ≤ 1800748553711754529 * sigma 1 (1103 ^ (2 * m.factorization 1103)) := by
  have hsq : 1103 ^ 2 ∣ m := hm7 1103 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1103 := ((by norm_num : Nat.Prime 1103).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1103 := by
    by_contra hlt
    have heqk : m.factorization 1103 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1103 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1103), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1103) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1109_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1109 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1513972443181 * 1109 ^ (2 * m.factorization 1109) ≤ 1512607274161 * sigma 1 (1109 ^ (2 * m.factorization 1109)) := by
  have he1 : 1 ≤ m.factorization 1109 := ((by norm_num : Nat.Prime 1109).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1109 := by
    by_contra hlt
    have heqk : m.factorization 1109 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (1109 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1109) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1117_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1117 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1944052625982187267 * 1117 ^ (2 * m.factorization 1117) ≤ 1942312202861343769 * sigma 1 (1117 ^ (2 * m.factorization 1117)) := by
  have hsq : 1117 ^ 2 ∣ m := hm3 1117 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1117 := ((by norm_num : Nat.Prime 1117).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1117 := by
    by_contra hlt
    have heqk : m.factorization 1117 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1117 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1117), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1117) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1123_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1123 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    3192893714737489561249798235933 * 1123 ^ (2 * m.factorization 1123) ≤ 3190050532444758047838177756649 * sigma 1 (1123 ^ (2 * m.factorization 1123)) := by
  have hsq : 1123 ^ 2 ∣ m := hm3 1123 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1123 := ((by norm_num : Nat.Prime 1123).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1123 := by
    by_contra hlt
    have heqk : m.factorization 1123 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1123 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1123), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1123 := by
    by_contra hlt
    have heqk : m.factorization 1123 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 113 ∣ sigma 1 (1123 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1123), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 113 (by norm_num) (by norm_num) euler_bad_113 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1123 := by
    by_contra hlt
    have heqk : m.factorization 1123 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1123 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1123), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1123) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1151_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 1151 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    5411047755429177909534014023847699713 * 1151 ^ (2 * m.factorization 1151) ≤ 5406346584486146477814175610273548801 * sigma 1 (1151 ^ (2 * m.factorization 1151)) := by
  have he1 : 1 ≤ m.factorization 1151 := ((by norm_num : Nat.Prime 1151).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (1151 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1151 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1151 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (1151 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 463 ∣ sigma 1 (1151 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 463 (by norm_num) (by norm_num) euler_bad_463 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1151) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1171_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1171 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    2580550745754701077 * 1171 ^ (2 * m.factorization 1171) ≤ 2578347030344150521 * sigma 1 (1171 ^ (2 * m.factorization 1171)) := by
  have hsq : 1171 ^ 2 ∣ m := hm3 1171 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1171 := ((by norm_num : Nat.Prime 1171).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1171 := by
    by_contra hlt
    have heqk : m.factorization 1171 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1171 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1171), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1171) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1201_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1201 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    3003445846130425207 * 1201 ^ (2 * m.factorization 1201) ≤ 3000945058581607201 * sigma 1 (1201 ^ (2 * m.factorization 1201)) := by
  have hsq : 1201 ^ 2 ∣ m := hm3 1201 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1201 := ((by norm_num : Nat.Prime 1201).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1201 := by
    by_contra hlt
    have heqk : m.factorization 1201 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1201 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1201), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1201) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1213_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1213 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    6901860700121203154729787223103 * 1213 ^ (2 * m.factorization 1213) ≤ 6896170790228275534651691767849 * sigma 1 (1213 ^ (2 * m.factorization 1213)) := by
  have hsq : 1213 ^ 2 ∣ m := hm3 1213 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1213 := ((by norm_num : Nat.Prime 1213).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1213 := by
    by_contra hlt
    have heqk : m.factorization 1213 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1213 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1213), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1213 := by
    by_contra hlt
    have heqk : m.factorization 1213 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1213 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1213), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1213 := by
    by_contra hlt
    have heqk : m.factorization 1213 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1213 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1213), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1213) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1223_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1223 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    2239036014961 * 1223 ^ (2 * m.factorization 1223) ≤ 2237205241441 * sigma 1 (1223 ^ (2 * m.factorization 1223)) := by
  have he1 : 1 ≤ m.factorization 1223 := ((by norm_num : Nat.Prime 1223).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1223 := by
    by_contra hlt
    have heqk : m.factorization 1223 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (1223 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1223) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1231_8 {m : ℕ} (hm0 : m ≠ 0) (hd : 1231 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    27827986781526675197594881267427724530922506279297 * 1231 ^ (2 * m.factorization 1231) ≤ 27805380780891803812381562923587409563797467687681 * sigma 1 (1231 ^ (2 * m.factorization 1231)) := by
  have hsq : 1231 ^ 2 ∣ m := hm3 1231 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1231 := ((by norm_num : Nat.Prime 1231).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1231 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 379 ∣ sigma 1 (1231 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 379 (by norm_num) (by norm_num) euler_bad_379 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1231 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (1231 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 79 ∣ sigma 1 (1231 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 3 ∣ sigma 1 (1231 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1231) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1279_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1279 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    4380896142571925761 * 1279 ^ (2 * m.factorization 1279) ≤ 4377470891483128321 * sigma 1 (1279 ^ (2 * m.factorization 1279)) := by
  have hsq : 1279 ^ 2 ∣ m := hm3 1279 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1279 := ((by norm_num : Nat.Prime 1279).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1279 := by
    by_contra hlt
    have heqk : m.factorization 1279 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1279 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1279), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1279) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1289_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1289 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    12672614616704105816141363266051 * 1289 ^ (2 * m.factorization 1289) ≤ 12662783263238858255384077491601 * sigma 1 (1289 ^ (2 * m.factorization 1289)) := by
  have he1 : 1 ≤ m.factorization 1289 := ((by norm_num : Nat.Prime 1289).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1289 := by
    by_contra hlt
    have heqk : m.factorization 1289 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 127 ∣ sigma 1 (1289 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1289), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 127 (by norm_num) (by norm_num) euler_bad_127 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1289 := by
    by_contra hlt
    have heqk : m.factorization 1289 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1289 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1289), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1289 := by
    by_contra hlt
    have heqk : m.factorization 1289 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (1289 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1289), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1289 := by
    by_contra hlt
    have heqk : m.factorization 1289 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (1289 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1289), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1289) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1291_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1291 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    4633338027872695597 * 1291 ^ (2 * m.factorization 1291) ≤ 4629749075101299241 * sigma 1 (1291 ^ (2 * m.factorization 1291)) := by
  have hsq : 1291 ^ 2 ∣ m := hm3 1291 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1291 := ((by norm_num : Nat.Prime 1291).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1291 := by
    by_contra hlt
    have heqk : m.factorization 1291 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1291 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1291), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1291) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1307_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1307 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    4988683322107922557 * 1307 ^ (2 * m.factorization 1307) ≤ 4984866425916562249 * sigma 1 (1307 ^ (2 * m.factorization 1307)) := by
  have he1 : 1 ≤ m.factorization 1307 := ((by norm_num : Nat.Prime 1307).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1307 := by
    by_contra hlt
    have heqk : m.factorization 1307 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 31 ∣ sigma 1 (1307 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1307), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1307 := by
    by_contra hlt
    have heqk : m.factorization 1307 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 101 ∣ sigma 1 (1307 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1307), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 101 (by norm_num) (by norm_num) euler_bad_101 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1307) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1319_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1319 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    3029064822961 * 1319 ^ (2 * m.factorization 1319) ≤ 3026768337121 * sigma 1 (1319 ^ (2 * m.factorization 1319)) := by
  have he1 : 1 ≤ m.factorization 1319 := ((by norm_num : Nat.Prime 1319).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1319 := by
    by_contra hlt
    have heqk : m.factorization 1319 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 79 ∣ sigma 1 (1319 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1319), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1319) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1321_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1321 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    16194109165415342056977240528611 * 1321 ^ (2 * m.factorization 1321) ≤ 16181850188000190397585130581201 * sigma 1 (1321 ^ (2 * m.factorization 1321)) := by
  have hsq : 1321 ^ 2 ∣ m := hm3 1321 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1321 := ((by norm_num : Nat.Prime 1321).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1321 := by
    by_contra hlt
    have heqk : m.factorization 1321 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1321 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1321), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1321 := by
    by_contra hlt
    have heqk : m.factorization 1321 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1321 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1321), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1321 := by
    by_contra hlt
    have heqk : m.factorization 1321 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1321 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1321), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1321) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1367_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1367 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    6530236388683625017 * 1367 ^ (2 * m.factorization 1367) ≤ 6525459332071566769 * sigma 1 (1367 ^ (2 * m.factorization 1367)) := by
  have hsq : 1367 ^ 2 ∣ m := hm7 1367 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1367 := ((by norm_num : Nat.Prime 1367).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1367 := by
    by_contra hlt
    have heqk : m.factorization 1367 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 151 ∣ sigma 1 (1367 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1367), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 151 (by norm_num) (by norm_num) euler_bad_151 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1367) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1381_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1381 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    6941872992977362987 * 1381 ^ (2 * m.factorization 1381) ≤ 6936846292765214281 * sigma 1 (1381 ^ (2 * m.factorization 1381)) := by
  have hsq : 1381 ^ 2 ∣ m := hm3 1381 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1381 := ((by norm_num : Nat.Prime 1381).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1381 := by
    by_contra hlt
    have heqk : m.factorization 1381 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1381 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1381), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1381) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1399_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 1399 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    56250076443089006243099285889070551601 * 1399 ^ (2 * m.factorization 1399) ≤ 56209869097525683150716798908449343201 * sigma 1 (1399 ^ (2 * m.factorization 1399)) := by
  have hsq : 1399 ^ 2 ∣ m := hm3 1399 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1399 := ((by norm_num : Nat.Prime 1399).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1399 := by
    by_contra hlt
    have heqk : m.factorization 1399 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1399 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1399), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1399 := by
    by_contra hlt
    have heqk : m.factorization 1399 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1399 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1399), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1399 := by
    by_contra hlt
    have heqk : m.factorization 1399 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1399 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1399), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1399 := by
    by_contra hlt
    have heqk : m.factorization 1399 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (1399 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1399), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1399) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1423_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1423 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    34068601357460608351406856342833 * 1423 ^ (2 * m.factorization 1423) ≤ 34044659965080101950597715895649 * sigma 1 (1423 ^ (2 * m.factorization 1423)) := by
  have hsq : 1423 ^ 2 ∣ m := hm3 1423 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1423 := ((by norm_num : Nat.Prime 1423).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1423 := by
    by_contra hlt
    have heqk : m.factorization 1423 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 151 ∣ sigma 1 (1423 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1423), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 151 (by norm_num) (by norm_num) euler_bad_151 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1423 := by
    by_contra hlt
    have heqk : m.factorization 1423 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (1423 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1423), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1423 := by
    by_contra hlt
    have heqk : m.factorization 1423 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1423 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1423), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1423) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1451_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1451 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    9339075466469242957 * 1451 ^ (2 * m.factorization 1451) ≤ 9332639163597796201 * sigma 1 (1451 ^ (2 * m.factorization 1451)) := by
  have hsq : 1451 ^ 2 ∣ m := hm7 1451 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1451 := ((by norm_num : Nat.Prime 1451).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1451 := by
    by_contra hlt
    have heqk : m.factorization 1451 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1451 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1451), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1451) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1453_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1453 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    9416568797781805843 * 1453 ^ (2 * m.factorization 1453) ≤ 9410088020907902329 * sigma 1 (1453 ^ (2 * m.factorization 1453)) := by
  have hsq : 1453 ^ 2 ∣ m := hm3 1453 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1453 := ((by norm_num : Nat.Prime 1453).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1453 := by
    by_contra hlt
    have heqk : m.factorization 1453 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1453 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1453), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1453) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1459_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1459 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    9652271277473572021 * 1459 ^ (2 * m.factorization 1459) ≤ 9645655601478045241 * sigma 1 (1459 ^ (2 * m.factorization 1459)) := by
  have hsq : 1459 ^ 2 ∣ m := hm3 1459 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1459 := ((by norm_num : Nat.Prime 1459).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1459 := by
    by_contra hlt
    have heqk : m.factorization 1459 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1459 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1459), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1459) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1471_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 1471 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    102718202448455962998021356542005747073 * 1471 ^ (2 * m.factorization 1471) ≤ 102648373622862179202645407285349047041 * sigma 1 (1471 ^ (2 * m.factorization 1471)) := by
  have hsq : 1471 ^ 2 ∣ m := hm3 1471 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1471 := ((by norm_num : Nat.Prime 1471).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1471 := by
    by_contra hlt
    have heqk : m.factorization 1471 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1471 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1471), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1471 := by
    by_contra hlt
    have heqk : m.factorization 1471 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (1471 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1471), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1471 := by
    by_contra hlt
    have heqk : m.factorization 1471 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1471 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1471), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1471 := by
    by_contra hlt
    have heqk : m.factorization 1471 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (1471 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1471), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1471) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1481_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1481 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    10559021988076375087 * 1481 ^ (2 * m.factorization 1481) ≤ 10551892331095904881 * sigma 1 (1481 ^ (2 * m.factorization 1481)) := by
  have hsq : 1481 ^ 2 ∣ m := hm7 1481 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1481 := ((by norm_num : Nat.Prime 1481).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1481 := by
    by_contra hlt
    have heqk : m.factorization 1481 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1481 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1481), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1481) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1499_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1499 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    5052383997001 * 1499 ^ (2 * m.factorization 1499) ≤ 5049013494001 * sigma 1 (1499 ^ (2 * m.factorization 1499)) := by
  have he1 : 1 ≤ m.factorization 1499 := ((by norm_num : Nat.Prime 1499).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1499 := by
    by_contra hlt
    have heqk : m.factorization 1499 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 199 ∣ sigma 1 (1499 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1499), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 199 (by norm_num) (by norm_num) euler_bad_199 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1499) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1511_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1511 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    11908972792986030217 * 1511 ^ (2 * m.factorization 1511) ≤ 11901091275584980561 * sigma 1 (1511 ^ (2 * m.factorization 1511)) := by
  have he1 : 1 ≤ m.factorization 1511 := ((by norm_num : Nat.Prime 1511).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1511 := by
    by_contra hlt
    have heqk : m.factorization 1511 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 43 ∣ sigma 1 (1511 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1511), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1511 := by
    by_contra hlt
    have heqk : m.factorization 1511 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1511 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1511), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1511) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1523_8 {m : ℕ} (hm0 : m ≠ 0) (hd : 1523 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    838462616997300623977177656943254546327204460748641 * 1523 ^ (2 * m.factorization 1523) ≤ 837912083433940610435498617115977294491139323216961 * sigma 1 (1523 ^ (2 * m.factorization 1523)) := by
  have hsq : 1523 ^ 2 ∣ m := hm7 1523 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1523 := ((by norm_num : Nat.Prime 1523).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1523 := by
    by_contra hlt
    have heqk : m.factorization 1523 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1523 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1523), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1523 := by
    by_contra hlt
    have heqk : m.factorization 1523 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 449 ∣ sigma 1 (1523 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1523), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 449 (by norm_num) (by norm_num) euler_bad_449 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1523 := by
    by_contra hlt
    have heqk : m.factorization 1523 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (1523 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1523), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1523 := by
    by_contra hlt
    have heqk : m.factorization 1523 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 463 ∣ sigma 1 (1523 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1523), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 463 (by norm_num) (by norm_num) euler_bad_463 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 1523 := by
    by_contra hlt
    have heqk : m.factorization 1523 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 79 ∣ sigma 1 (1523 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1523), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 1523 := by
    by_contra hlt
    have heqk : m.factorization 1523 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 7 ∣ sigma 1 (1523 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1523), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1523) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1531_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1531 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    70800392751840645491989821562661 * 1531 ^ (2 * m.factorization 1531) ≤ 70754148210526575834581598295801 * sigma 1 (1531 ^ (2 * m.factorization 1531)) := by
  have hsq : 1531 ^ 2 ∣ m := hm3 1531 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1531 := ((by norm_num : Nat.Prime 1531).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1531 := by
    by_contra hlt
    have heqk : m.factorization 1531 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1531 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1531), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1531 := by
    by_contra hlt
    have heqk : m.factorization 1531 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1531 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1531), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1531 := by
    by_contra hlt
    have heqk : m.factorization 1531 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1531 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1531), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1531) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1571_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1571 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    15042971852143669477 * 1571 ^ (2 * m.factorization 1571) ≤ 15033396440398192921 * sigma 1 (1571 ^ (2 * m.factorization 1571)) := by
  have he1 : 1 ≤ m.factorization 1571 := ((by norm_num : Nat.Prime 1571).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1571 := by
    by_contra hlt
    have heqk : m.factorization 1571 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 139 ∣ sigma 1 (1571 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1571), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 139 (by norm_num) (by norm_num) euler_bad_139 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1571 := by
    by_contra hlt
    have heqk : m.factorization 1571 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1571 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1571), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1571) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1597_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 1597 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    275379129520662115677697091874982257781 * 1597 ^ (2 * m.factorization 1597) ≤ 275206694248576541403634664140558349041 * sigma 1 (1597 ^ (2 * m.factorization 1597)) := by
  have hsq : 1597 ^ 2 ∣ m := hm3 1597 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1597 := ((by norm_num : Nat.Prime 1597).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1597 := by
    by_contra hlt
    have heqk : m.factorization 1597 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1597 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1597), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1597 := by
    by_contra hlt
    have heqk : m.factorization 1597 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (1597 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1597), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1597 := by
    by_contra hlt
    have heqk : m.factorization 1597 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1597 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1597), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1597 := by
    by_contra hlt
    have heqk : m.factorization 1597 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 353 ∣ sigma 1 (1597 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1597), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 353 (by norm_num) (by norm_num) euler_bad_353 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1597) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1601_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1601 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    16850754089049633607 * 1601 ^ (2 * m.factorization 1601) ≤ 16840228945958409601 * sigma 1 (1601 ^ (2 * m.factorization 1601)) := by
  have he1 : 1 ≤ m.factorization 1601 := ((by norm_num : Nat.Prime 1601).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1601 := by
    by_contra hlt
    have heqk : m.factorization 1601 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 103 ∣ sigma 1 (1601 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1601), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 103 (by norm_num) (by norm_num) euler_bad_103 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1601 := by
    by_contra hlt
    have heqk : m.factorization 1601 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1601 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1601), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1601) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1609_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1609 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    17362260351137681071 * 1609 ^ (2 * m.factorization 1609) ≤ 17351469636189801841 * sigma 1 (1609 ^ (2 * m.factorization 1609)) := by
  have hsq : 1609 ^ 2 ∣ m := hm3 1609 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1609 := ((by norm_num : Nat.Prime 1609).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1609 := by
    by_contra hlt
    have heqk : m.factorization 1609 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1609 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1609), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1609) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1621_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1621 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    125342441176710189707557412075111 * 1621 ^ (2 * m.factorization 1621) ≤ 125265117030395130984727333474201 * sigma 1 (1621 ^ (2 * m.factorization 1621)) := by
  have hsq : 1621 ^ 2 ∣ m := hm3 1621 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1621 := ((by norm_num : Nat.Prime 1621).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1621 := by
    by_contra hlt
    have heqk : m.factorization 1621 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1621 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1621), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1621 := by
    by_contra hlt
    have heqk : m.factorization 1621 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 211 ∣ sigma 1 (1621 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1621), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 211 (by norm_num) (by norm_num) euler_bad_211 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1621 := by
    by_contra hlt
    have heqk : m.factorization 1621 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1621 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1621), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1621) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1637_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1637 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    19255617773380902187 * 1637 ^ (2 * m.factorization 1637) ≤ 19243855025810113609 * sigma 1 (1637 ^ (2 * m.factorization 1637)) := by
  have he1 : 1 ≤ m.factorization 1637 := ((by norm_num : Nat.Prime 1637).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1637 := by
    by_contra hlt
    have heqk : m.factorization 1637 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 31 ∣ sigma 1 (1637 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1637), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1637 := by
    by_contra hlt
    have heqk : m.factorization 1637 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 281 ∣ sigma 1 (1637 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1637), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 281 (by norm_num) (by norm_num) euler_bad_281 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1637) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1669_8 {m : ℕ} (hm0 : m ≠ 0) (hd : 1669 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    3627117938665984779434544626699561501675366082232241 * 1669 ^ (2 * m.factorization 1669) ≤ 3624944710422326310423499363292311914196830811961281 * sigma 1 (1669 ^ (2 * m.factorization 1669)) := by
  have hsq : 1669 ^ 2 ∣ m := hm3 1669 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1669 := ((by norm_num : Nat.Prime 1669).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1669 := by
    by_contra hlt
    have heqk : m.factorization 1669 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 151 ∣ sigma 1 (1669 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1669), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 151 (by norm_num) (by norm_num) euler_bad_151 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1669 := by
    by_contra hlt
    have heqk : m.factorization 1669 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1669 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1669), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1669 := by
    by_contra hlt
    have heqk : m.factorization 1669 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1669 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1669), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1669 := by
    by_contra hlt
    have heqk : m.factorization 1669 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 89 ∣ sigma 1 (1669 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1669), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 89 (by norm_num) (by norm_num) euler_bad_89 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 1669 := by
    by_contra hlt
    have heqk : m.factorization 1669 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 79 ∣ sigma 1 (1669 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1669), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 1669 := by
    by_contra hlt
    have heqk : m.factorization 1669 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 3 ∣ sigma 1 (1669 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1669), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1669) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1699_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1699 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    24066667959257004901 * 1699 ^ (2 * m.factorization 1699) ≤ 24052502763283339801 * sigma 1 (1699 ^ (2 * m.factorization 1699)) := by
  have hsq : 1699 ^ 2 ∣ m := hm3 1699 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1699 := ((by norm_num : Nat.Prime 1699).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1699 := by
    by_contra hlt
    have heqk : m.factorization 1699 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1699 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1699), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1699) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1721_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1721 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    25997862673587420127 * 1721 ^ (2 * m.factorization 1721) ≤ 25982756419854946321 * sigma 1 (1721 ^ (2 * m.factorization 1721)) := by
  have he1 : 1 ≤ m.factorization 1721 := ((by norm_num : Nat.Prime 1721).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1721 := by
    by_contra hlt
    have heqk : m.factorization 1721 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (1721 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1721), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1721 := by
    by_contra hlt
    have heqk : m.factorization 1721 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1721 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1721), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1721) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1741_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1741 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    255998390005849048852761389489711 * 1741 ^ (2 * m.factorization 1741) ≤ 255851349000676246412294553539401 * sigma 1 (1741 ^ (2 * m.factorization 1741)) := by
  have hsq : 1741 ^ 2 ∣ m := hm3 1741 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1741 := ((by norm_num : Nat.Prime 1741).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1741 := by
    by_contra hlt
    have heqk : m.factorization 1741 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1741 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1741), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1741 := by
    by_contra hlt
    have heqk : m.factorization 1741 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (1741 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1741), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1741 := by
    by_contra hlt
    have heqk : m.factorization 1741 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1741 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1741), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1741) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1753_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1753 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    29036168689106697343 * 1753 ^ (2 * m.factorization 1753) ≤ 29019604987629739729 * sigma 1 (1753 ^ (2 * m.factorization 1753)) := by
  have hsq : 1753 ^ 2 ∣ m := hm3 1753 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1753 := ((by norm_num : Nat.Prime 1753).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1753 := by
    by_contra hlt
    have heqk : m.factorization 1753 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 101 ∣ sigma 1 (1753 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1753), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 101 (by norm_num) (by norm_num) euler_bad_101 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1753) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1759_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1759 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    29637529923026145121 * 1759 ^ (2 * m.factorization 1759) ≤ 29620680844047733441 * sigma 1 (1759 ^ (2 * m.factorization 1759)) := by
  have hsq : 1759 ^ 2 ∣ m := hm3 1759 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1759 := ((by norm_num : Nat.Prime 1759).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1759 := by
    by_contra hlt
    have heqk : m.factorization 1759 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1759 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1759), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1759) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1783_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1783 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    32147832919817717593 * 1783 ^ (2 * m.factorization 1783) ≤ 32129802727490281969 * sigma 1 (1783 ^ (2 * m.factorization 1783)) := by
  have hsq : 1783 ^ 2 ∣ m := hm3 1783 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1783 := ((by norm_num : Nat.Prime 1783).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1783 := by
    by_contra hlt
    have heqk : m.factorization 1783 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1783 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1783), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1783) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1801_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 1801 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1165214181190472441681933285462006780413 * 1801 ^ (2 * m.factorization 1801) ≤ 1164567199413020763479999952155253861601 * sigma 1 (1801 ^ (2 * m.factorization 1801)) := by
  have hsq : 1801 ^ 2 ∣ m := hm3 1801 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1801 := ((by norm_num : Nat.Prime 1801).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1801 := by
    by_contra hlt
    have heqk : m.factorization 1801 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1801 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1801), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1801 := by
    by_contra hlt
    have heqk : m.factorization 1801 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 113 ∣ sigma 1 (1801 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1801), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 113 (by norm_num) (by norm_num) euler_bad_113 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1801 := by
    by_contra hlt
    have heqk : m.factorization 1801 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1801 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1801), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1801 := by
    by_contra hlt
    have heqk : m.factorization 1801 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (1801 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1801), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1801) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1823_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1823 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    11050577396161 * 1823 ^ (2 * m.factorization 1823) ≤ 11044515642241 * sigma 1 (1823 ^ (2 * m.factorization 1823)) := by
  have he1 : 1 ≤ m.factorization 1823 := ((by norm_num : Nat.Prime 1823).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1823 := by
    by_contra hlt
    have heqk : m.factorization 1823 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 31 ∣ sigma 1 (1823 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1823), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1823) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1831_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1831 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    37702254472338804937 * 1831 ^ (2 * m.factorization 1831) ≤ 37681663399442934481 * sigma 1 (1831 ^ (2 * m.factorization 1831)) := by
  have hsq : 1831 ^ 2 ∣ m := hm3 1831 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1831 := ((by norm_num : Nat.Prime 1831).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1831 := by
    by_contra hlt
    have heqk : m.factorization 1831 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1831 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1831), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1831) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1861_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1861 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    41563457506275645067 * 1861 ^ (2 * m.factorization 1861) ≤ 41541123568873025161 * sigma 1 (1861 ^ (2 * m.factorization 1861)) := by
  have hsq : 1861 ^ 2 ∣ m := hm3 1861 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1861 := ((by norm_num : Nat.Prime 1861).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1861 := by
    by_contra hlt
    have heqk : m.factorization 1861 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1861 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1861), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1861) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1871_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1871 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    42921501471500245777 * 1871 ^ (2 * m.factorization 1871) ≤ 42898561064513874721 * sigma 1 (1871 ^ (2 * m.factorization 1871)) := by
  have hsq : 1871 ^ 2 ∣ m := hm7 1871 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1871 := ((by norm_num : Nat.Prime 1871).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1871 := by
    by_contra hlt
    have heqk : m.factorization 1871 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1871 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1871), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1871) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1901_8 {m : ℕ} (hm0 : m ≠ 0) (hd : 1901 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    29103310030240434013753018850736311425359201675058417 * 1901 ^ (2 * m.factorization 1901) ≤ 29088000556263453248885184543082057710774583473230401 * sigma 1 (1901 ^ (2 * m.factorization 1901)) := by
  have hsq : 1901 ^ 2 ∣ m := hm7 1901 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1901 := ((by norm_num : Nat.Prime 1901).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1901 := by
    by_contra hlt
    have heqk : m.factorization 1901 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1901 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1901), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1901 := by
    by_contra hlt
    have heqk : m.factorization 1901 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1901 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1901), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1901 := by
    by_contra hlt
    have heqk : m.factorization 1901 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (1901 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1901), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1901 := by
    by_contra hlt
    have heqk : m.factorization 1901 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (1901 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1901), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 1901 := by
    by_contra hlt
    have heqk : m.factorization 1901 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 53 ∣ sigma 1 (1901 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1901), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 1901 := by
    by_contra hlt
    have heqk : m.factorization 1901 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 5 ∣ sigma 1 (1901 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1901), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1901) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1907_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 1907 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    2314387703958113392356475232524364272201 * 1907 ^ (2 * m.factorization 1907) ≤ 2313174076425885750304898685470077767601 * sigma 1 (1907 ^ (2 * m.factorization 1907)) := by
  have he1 : 1 ≤ m.factorization 1907 := ((by norm_num : Nat.Prime 1907).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1907 := by
    by_contra hlt
    have heqk : m.factorization 1907 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (1907 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1907 := by
    by_contra hlt
    have heqk : m.factorization 1907 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1907 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1907 := by
    by_contra hlt
    have heqk : m.factorization 1907 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 127 ∣ sigma 1 (1907 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 127 (by norm_num) (by norm_num) euler_bad_127 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1907 := by
    by_contra hlt
    have heqk : m.factorization 1907 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (1907 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1907 := by
    by_contra hlt
    have heqk : m.factorization 1907 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 463 ∣ sigma 1 (1907 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 463 (by norm_num) (by norm_num) euler_bad_463 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1907) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1913_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1913 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    656714767518906990707537090525203 * 1913 ^ (2 * m.factorization 1913) ≤ 656371476997464802003560333028849 * sigma 1 (1913 ^ (2 * m.factorization 1913)) := by
  have hsq : 1913 ^ 2 ∣ m := hm7 1913 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1913 := ((by norm_num : Nat.Prime 1913).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1913 := by
    by_contra hlt
    have heqk : m.factorization 1913 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 101 ∣ sigma 1 (1913 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1913), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 101 (by norm_num) (by norm_num) euler_bad_101 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1913 := by
    by_contra hlt
    have heqk : m.factorization 1913 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (1913 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1913), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1913 := by
    by_contra hlt
    have heqk : m.factorization 1913 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (1913 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1913), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1913) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1949_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1949 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    14436776831101 * 1949 ^ (2 * m.factorization 1949) ≤ 14429369557201 * sigma 1 (1949 ^ (2 * m.factorization 1949)) := by
  have he1 : 1 ≤ m.factorization 1949 := ((by norm_num : Nat.Prime 1949).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1949 := by
    by_contra hlt
    have heqk : m.factorization 1949 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (1949 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1949), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1949) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1951_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1951 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    799457446306749072729051548769761 * 1951 ^ (2 * m.factorization 1951) ≤ 799047678266612348447796268632001 * sigma 1 (1951 ^ (2 * m.factorization 1951)) := by
  have hsq : 1951 ^ 2 ∣ m := hm3 1951 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1951 := ((by norm_num : Nat.Prime 1951).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1951 := by
    by_contra hlt
    have heqk : m.factorization 1951 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1951 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1951), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1951 := by
    by_contra hlt
    have heqk : m.factorization 1951 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (1951 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1951), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1951 := by
    by_contra hlt
    have heqk : m.factorization 1951 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1951 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1951), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1951) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1997_8 {m : ℕ} (hm0 : m ≠ 0) (hd : 1997 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    64012761921279110287059097383861356576777408325677041 * 1997 ^ (2 * m.factorization 1997) ≤ 63980707458624488799684505948015657349648325998022721 * sigma 1 (1997 ^ (2 * m.factorization 1997)) := by
  have hsq : 1997 ^ 2 ∣ m := hm7 1997 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1997 := ((by norm_num : Nat.Prime 1997).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1997 := by
    by_contra hlt
    have heqk : m.factorization 1997 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 271 ∣ sigma 1 (1997 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1997), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 271 (by norm_num) (by norm_num) euler_bad_271 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1997 := by
    by_contra hlt
    have heqk : m.factorization 1997 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1997 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1997), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1997 := by
    by_contra hlt
    have heqk : m.factorization 1997 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (1997 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1997), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1997 := by
    by_contra hlt
    have heqk : m.factorization 1997 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 89 ∣ sigma 1 (1997 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1997), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 89 (by norm_num) (by norm_num) euler_bad_89 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 1997 := by
    by_contra hlt
    have heqk : m.factorization 1997 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 53 ∣ sigma 1 (1997 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1997), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 1997 := by
    by_contra hlt
    have heqk : m.factorization 1997 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 7 ∣ sigma 1 (1997 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1997), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1997) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_2003_8 {m : ℕ} (hm0 : m ≠ 0) (hd : 2003 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    67160213000834850433736361362922533450001497816746081 * 2003 ^ (2 * m.factorization 2003) ≤ 67126683189052107123484870418657469778783324328070721 * sigma 1 (2003 ^ (2 * m.factorization 2003)) := by
  have he1 : 1 ≤ m.factorization 2003 := ((by norm_num : Nat.Prime 2003).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 2003 := by
    by_contra hlt
    have heqk : m.factorization 2003 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 103 ∣ sigma 1 (2003 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2003), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 103 (by norm_num) (by norm_num) euler_bad_103 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 2003 := by
    by_contra hlt
    have heqk : m.factorization 2003 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 101 ∣ sigma 1 (2003 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2003), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 101 (by norm_num) (by norm_num) euler_bad_101 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 2003 := by
    by_contra hlt
    have heqk : m.factorization 2003 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (2003 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2003), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 2003 := by
    by_contra hlt
    have heqk : m.factorization 2003 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 103 ∣ sigma 1 (2003 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2003), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 103 (by norm_num) (by norm_num) euler_bad_103 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 2003 := by
    by_contra hlt
    have heqk : m.factorization 2003 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 89 ∣ sigma 1 (2003 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2003), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 89 (by norm_num) (by norm_num) euler_bad_89 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 2003 := by
    by_contra hlt
    have heqk : m.factorization 2003 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 53 ∣ sigma 1 (2003 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2003), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 2003 := by
    by_contra hlt
    have heqk : m.factorization 2003 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 31 ∣ sigma 1 (2003 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2003), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 2003) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_2011_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 2011 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    66174159936832390717 * 2011 ^ (2 * m.factorization 2011) ≤ 66141253840394383561 * sigma 1 (2011 ^ (2 * m.factorization 2011)) := by
  have hsq : 2011 ^ 2 ∣ m := hm3 2011 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 2011 := ((by norm_num : Nat.Prime 2011).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 2011 := by
    by_contra hlt
    have heqk : m.factorization 2011 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (2011 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2011), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 2011) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_2017_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 2017 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1114998678268054275011399348733227 * 2017 ^ (2 * m.factorization 2017) ≤ 1114445877733464262976192903840449 * sigma 1 (2017 ^ (2 * m.factorization 2017)) := by
  have hsq : 2017 ^ 2 ∣ m := hm3 2017 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 2017 := ((by norm_num : Nat.Prime 2017).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 2017 := by
    by_contra hlt
    have heqk : m.factorization 2017 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (2017 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2017), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 2017 := by
    by_contra hlt
    have heqk : m.factorization 2017 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (2017 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2017), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 2017 := by
    by_contra hlt
    have heqk : m.factorization 2017 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (2017 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2017), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 2017) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_2027_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 2027 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1171525630819127265272756951524597 * 2027 ^ (2 * m.factorization 2027) ≤ 1170947670468451820149287411834649 * sigma 1 (2027 ^ (2 * m.factorization 2027)) := by
  have hsq : 2027 ^ 2 ∣ m := hm7 2027 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 2027 := ((by norm_num : Nat.Prime 2027).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 2027 := by
    by_contra hlt
    have heqk : m.factorization 2027 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (2027 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2027), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 2027 := by
    by_contra hlt
    have heqk : m.factorization 2027 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 113 ∣ sigma 1 (2027 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2027), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 113 (by norm_num) (by norm_num) euler_bad_113 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 2027 := by
    by_contra hlt
    have heqk : m.factorization 2027 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (2027 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2027), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 2027) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_2053_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 2053 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    5608916637762804392160121986403692383461 * 2053 ^ (2 * m.factorization 2053) ≤ 5606184579001107945792776578714260482641 * sigma 1 (2053 ^ (2 * m.factorization 2053)) := by
  have hsq : 2053 ^ 2 ∣ m := hm3 2053 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 2053 := ((by norm_num : Nat.Prime 2053).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 2053 := by
    by_contra hlt
    have heqk : m.factorization 2053 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 281 ∣ sigma 1 (2053 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2053), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 281 (by norm_num) (by norm_num) euler_bad_281 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 2053 := by
    by_contra hlt
    have heqk : m.factorization 2053 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (2053 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2053), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 2053 := by
    by_contra hlt
    have heqk : m.factorization 2053 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (2053 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2053), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 2053 := by
    by_contra hlt
    have heqk : m.factorization 2053 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 199 ∣ sigma 1 (2053 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2053), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 199 (by norm_num) (by norm_num) euler_bad_199 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 2053) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_2063_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 2063 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    18122056451041 * 2063 ^ (2 * m.factorization 2063) ≤ 18113272128961 * sigma 1 (2063 ^ (2 * m.factorization 2063)) := by
  have he1 : 1 ≤ m.factorization 2063 := ((by norm_num : Nat.Prime 2063).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 2063 := by
    by_contra hlt
    have heqk : m.factorization 2063 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (2063 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2063), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 2063) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_2081_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 2081 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    81253340821471147687 * 2081 ^ (2 * m.factorization 2081) ≤ 81214295487102348481 * sigma 1 (2081 ^ (2 * m.factorization 2081)) := by
  have hsq : 2081 ^ 2 ∣ m := hm7 2081 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 2081 := ((by norm_num : Nat.Prime 2081).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 2081 := by
    by_contra hlt
    have heqk : m.factorization 2081 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (2081 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2081), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 2081) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_2111_8 {m : ℕ} (hm0 : m ≠ 0) (hd : 2111 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    155602837004530355749929253367331464739945954938174977 * 2111 ^ (2 * m.factorization 2111) ≤ 155529126518028920242705222456214775272991930326645761 * sigma 1 (2111 ^ (2 * m.factorization 2111)) := by
  have hsq : 2111 ^ 2 ∣ m := hm7 2111 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 2111 := ((by norm_num : Nat.Prime 2111).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 2111 := by
    by_contra hlt
    have heqk : m.factorization 2111 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (2111 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2111), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 2111 := by
    by_contra hlt
    have heqk : m.factorization 2111 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (2111 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2111), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 2111 := by
    by_contra hlt
    have heqk : m.factorization 2111 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (2111 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2111), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 2111 := by
    by_contra hlt
    have heqk : m.factorization 2111 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 89 ∣ sigma 1 (2111 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2111), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 89 (by norm_num) (by norm_num) euler_bad_89 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 2111 := by
    by_contra hlt
    have heqk : m.factorization 2111 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 53 ∣ sigma 1 (2111 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2111), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 2111 := by
    by_contra hlt
    have heqk : m.factorization 2111 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 5 ∣ sigma 1 (2111 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2111), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 2111) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_2131_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 2131 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    93692438982092641237 * 2131 ^ (2 * m.factorization 2131) ≤ 93648472563048956281 * sigma 1 (2131 ^ (2 * m.factorization 2131)) := by
  have hsq : 2131 ^ 2 ∣ m := hm3 2131 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 2131 := ((by norm_num : Nat.Prime 2131).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 2131 := by
    by_contra hlt
    have heqk : m.factorization 2131 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (2131 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2131), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 2131) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_2143_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 2143 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    2043734211550067173114985350453793 * 2143 ^ (2 * m.factorization 2143) ≤ 2042780532496614038643163145437249 * sigma 1 (2143 ^ (2 * m.factorization 2143)) := by
  have hsq : 2143 ^ 2 ∣ m := hm3 2143 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 2143 := ((by norm_num : Nat.Prime 2143).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 2143 := by
    by_contra hlt
    have heqk : m.factorization 2143 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (2143 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2143), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 2143 := by
    by_contra hlt
    have heqk : m.factorization 2143 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (2143 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2143), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 2143 := by
    by_contra hlt
    have heqk : m.factorization 2143 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (2143 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2143), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 2143) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_2161_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 2161 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    2222023688594051584565971893142811 * 2161 ^ (2 * m.factorization 2161) ≤ 2220995449959810931357010314293601 * sigma 1 (2161 ^ (2 * m.factorization 2161)) := by
  have hsq : 2161 ^ 2 ∣ m := hm3 2161 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 2161 := ((by norm_num : Nat.Prime 2161).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 2161 := by
    by_contra hlt
    have heqk : m.factorization 2161 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (2161 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2161), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 2161 := by
    by_contra hlt
    have heqk : m.factorization 2161 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (2161 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2161), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 2161 := by
    by_contra hlt
    have heqk : m.factorization 2161 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (2161 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2161), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 2161) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_2203_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 2203 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    13072876196665944709074404972226765126361 * 2203 ^ (2 * m.factorization 2203) ≤ 13066942072200821720100698932747769772241 * sigma 1 (2203 ^ (2 * m.factorization 2203)) := by
  have hsq : 2203 ^ 2 ∣ m := hm3 2203 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 2203 := ((by norm_num : Nat.Prime 2203).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 2203 := by
    by_contra hlt
    have heqk : m.factorization 2203 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (2203 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2203), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 2203 := by
    by_contra hlt
    have heqk : m.factorization 2203 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 197 ∣ sigma 1 (2203 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2203), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 197 (by norm_num) (by norm_num) euler_bad_197 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 2203 := by
    by_contra hlt
    have heqk : m.factorization 2203 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (2203 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2203), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 2203 := by
    by_contra hlt
    have heqk : m.factorization 2203 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (2203 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2203), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 2203) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_2221_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 2221 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    120084494819813380627 * 2221 ^ (2 * m.factorization 2221) ≤ 120030427059876499321 * sigma 1 (2221 ^ (2 * m.factorization 2221)) := by
  have hsq : 2221 ^ 2 ∣ m := hm3 2221 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 2221 := ((by norm_num : Nat.Prime 2221).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 2221 := by
    by_contra hlt
    have heqk : m.factorization 2221 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (2221 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2221), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 2221) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma elim_29_571 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h23 : 571 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h841d : 841 ∣ m) (h2d : 571 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 571, p3, p4}) : False := by
  have hl1 := lo_29_e2 hm0 h841d
  have hl2 := lo_571_5 hm0 h2d hm3 hm7 heq hs_e hbads
  by_cases h3_cut : 2237 ≤ p3
  · have h4_cut : 2239 ≤ p4 := (gap_2237_2239 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 573 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 2221 := (gap_2221_2237 hp3).resolve_right h3_cut
    by_cases hc1 : p3 ≤ 887
    · have hl := primes_573_887 hp3_lo hc1 hp3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_1 hm0 (by norm_num) h3d
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_593_5 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_601_3 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_1 hm0 (by norm_num) h3d
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_631_6 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_641_5 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_647_2 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_653_3 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_1 hm0 (by norm_num) h3d
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_661_5 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_1 hm0 (by norm_num) h3d
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_691_5 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_1 hm0 (by norm_num) h3d
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_719_5 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_1 hm0 (by norm_num) h3d
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_751_3 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_1 hm0 (by norm_num) h3d
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_1 hm0 (by norm_num) h3d
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_1 hm0 (by norm_num) h3d
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_811_5 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_821_5 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_823_3 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_1 hm0 (by norm_num) h3d
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_829_3 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_1 hm0 (by norm_num) h3d
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_853_3 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_1 hm0 (by norm_num) h3d
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_877_5 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_881_5 hm0 h3d hm3 hm7 heq hs_e hbads
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
      ·
        have hl3 := lo_std_1 hm0 (by norm_num) h3d
        exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    · have hlo_0 : 907 ≤ p3 := (gap_887_907 hp3).resolve_left hc1
      by_cases hc2 : p3 ≤ 1297
      · have hl := primes_907_1297 hlo_0 hc2 hp3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        ·
          have hl3 := lo_907_5 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_1 hm0 (by norm_num) h3d
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_1 hm0 (by norm_num) h3d
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_1 hm0 (by norm_num) h3d
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_1 hm0 (by norm_num) h3d
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_971_3 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_977_5 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_983_2 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_991_3 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_1 hm0 (by norm_num) h3d
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_1021_5 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_1031_5 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_1039_5 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_1049_2 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_1051_5 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_1061_3 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_1087_3 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_1 hm0 (by norm_num) h3d
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_1093_5 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_std_1 hm0 (by norm_num) h3d
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_1103_3 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_1109_2 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_lo4_trivial hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
        ·
          have hl3 := lo_1117_3 hm0 h3d hm3 hm7 heq hs_e hbads
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 1811683 1811723 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_1811683_1811723 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 1987217 1987231 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_1987217_1987231 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_1123_5 hm0 h3d hm3 hm7 heq hs_e hbads
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 187277 187303 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_187277_187303 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 189011 189017 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_189011_189017 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 99241 99251 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_99241_99251 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 99721 99733 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_99721_99733 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_1151_6 hm0 h3d hm3 hm7 heq hs_e hbads
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 37003 37013 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_37003_37013 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 37061 37087 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_37061_37087 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 35051 35053 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_35051_35053 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 35111 35117 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_35111_35117 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_1 hm0 (by norm_num) h3d
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 27779 27791 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_27779_27791 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 27817 27823 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_27817_27823 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_1171_3 hm0 h3d hm3 hm7 heq hs_e hbads
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 23879 23887 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_23879_23887 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 23909 23911 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_23909_23911 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_1 hm0 (by norm_num) h3d
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 20359 20369 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_20359_20369 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 20369 20389 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_20369_20389 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 18719 18731 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_18719_18731 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 18743 18749 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_18743_18749 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_1 hm0 (by norm_num) h3d
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 17351 17359 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_17351_17359 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 17359 17377 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_17359_17377 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_1201_3 hm0 h3d hm3 hm7 heq hs_e hbads
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 15817 15823 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_15817_15823 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 15823 15859 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_15823_15859 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_1213_5 hm0 h3d hm3 hm7 heq hs_e hbads
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 13967 13997 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_13967_13997 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 13999 14009 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_13999_14009 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_1 hm0 (by norm_num) h3d
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 13477 13487 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_13477_13487 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 13487 13499 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_13487_13499 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_1223_2 hm0 h3d hm3 hm7 heq hs_e hbads
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 12781 12791 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_12781_12791 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 12791 12799 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_12791_12799 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
          exact close_mono4 12163 12197 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 (gap_12163_12197 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_1231_8 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_mono4 11971 11981 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 (gap_11971_11981 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 11423 11437 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_11423_11437 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 11437 11443 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_11437_11443 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 10499 10501 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_10499_10501 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 10501 10513 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_10501_10513 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_1 hm0 (by norm_num) h3d
          exact close_mono4 9839 9851 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 (gap_9839_9851 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_1 hm0 (by norm_num) h3d
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 8863 8867 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_8863_8867 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 8867 8887 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_8867_8887 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_1279_3 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_mono4 8761 8779 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 (gap_8761_8779 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
          exact close_mono4 8581 8597 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 (gap_8581_8597 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_1289_5 hm0 h3d hm3 hm7 heq hs_e hbads
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 8317 8329 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_8317_8329 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 8329 8353 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_8329_8353 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_1291_3 hm0 h3d hm3 hm7 heq hs_e hbads
          exact close_mono4 8243 8263 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
            (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 (gap_8243_8263 hp4) (by norm_num) (by norm_num)
        ·
          have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
          by_cases h29e : m.factorization 29 = 2
          · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
            obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
            obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
            exact close_mono4_u 7993 8009 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num)
              hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_7993_8009 hp4) (by norm_num) (by norm_num)
          · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
            exact close_mono4 8009 8011 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1_5 hl2 hl3 (gap_8009_8011 hp4) (by norm_num) (by norm_num)
      · have hlo_1 : 1301 ≤ p3 := (gap_1297_1301 hp3).resolve_left hc2
        by_cases hc3 : p3 ≤ 1741
        · have hl := primes_1301_1741 hlo_1 hc3 hp3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 7853 7867 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_7853_7867 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 7759 7789 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_7759_7789 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1307_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 7643 7649 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_7643_7649 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1319_2 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 7253 7283 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_7253_7283 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1321_5 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 7193 7207 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_7193_7207 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            by_cases h29e : m.factorization 29 = 2
            · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
              obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
              obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
              exact close_mono4_u 7019 7027 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num)
                hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_7019_7027 hp4) (by norm_num) (by norm_num)
            · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
              exact close_mono4 7027 7039 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1_5 hl2 hl3 (gap_7027_7039 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 6203 6211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_6203_6211 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1367_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 6079 6089 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_6079_6089 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 5953 5981 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_5953_5981 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1381_3 hm0 h3d hm3 hm7 heq hs_e hbads
            by_cases h29e : m.factorization 29 = 2
            · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
              obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
              obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
              exact close_mono4_u 5813 5821 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num)
                hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_5813_5821 hp4) (by norm_num) (by norm_num)
            · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
              exact close_mono4 5821 5827 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1_5 hl2 hl3 (gap_5821_5827 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1399_6 hm0 h3d hm3 hm7 heq hs_e hbads
            by_cases h29e : m.factorization 29 = 2
            · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
              obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
              obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
              exact close_mono4_u 5519 5521 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num)
                hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_5519_5521 hp4) (by norm_num) (by norm_num)
            · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
              exact close_mono4 5521 5527 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1_5 hl2 hl3 (gap_5521_5527 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
            exact close_mono4 5351 5381 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_5351_5381 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1423_5 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 5171 5179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_5171_5179 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 5119 5147 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_5119_5147 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            by_cases h29e : m.factorization 29 = 2
            · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
              obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
              obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
              exact close_mono4_u 5087 5099 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num)
                hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_5087_5099 hp4) (by norm_num) (by norm_num)
            · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
              exact close_mono4 5099 5101 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1_5 hl2 hl3 (gap_5099_5101 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 5039 5051 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_5039_5051 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
            exact close_mono4 4973 4987 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4973_4987 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 4877 4889 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4877_4889 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1451_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 4831 4861 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4831_4861 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1453_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 4813 4817 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4813_4817 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1459_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 4733 4751 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4733_4751 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1471_6 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 4621 4637 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4621_4637 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1481_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 4523 4547 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4523_4547 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 4507 4513 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4507_4513 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 4463 4481 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4463_4481 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 4457 4463 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4457_4463 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
            exact close_mono4 4421 4423 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4421_4423 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1499_2 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 4363 4373 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4363_4373 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1511_3 hm0 h3d hm3 hm7 heq hs_e hbads
            by_cases h29e : m.factorization 29 = 2
            · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
              obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
              obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
              exact close_mono4_u 4261 4271 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num)
                hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_4261_4271 hp4) (by norm_num) (by norm_num)
            · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
              exact close_mono4 4271 4273 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1_5 hl2 hl3 (gap_4271_4273 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1523_8 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 4177 4201 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4177_4201 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1531_5 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 4111 4127 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4111_4127 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 4027 4049 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_4027_4049 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 3989 4001 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3989_4001 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 3967 3989 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3967_3989 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            by_cases h29e : m.factorization 29 = 2
            · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
              obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
              obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
              exact close_mono4_u 3923 3929 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num)
                hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_3923_3929 hp4) (by norm_num) (by norm_num)
            · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
              exact close_mono4 3929 3931 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1_5 hl2 hl3 (gap_3929_3931 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 3877 3881 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3877_3881 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1571_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 3853 3863 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3853_3863 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 3803 3821 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3803_3821 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 3779 3793 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3779_3793 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1597_6 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 3701 3709 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3701_3709 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1601_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 3677 3691 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3677_3691 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
            exact close_mono4 3643 3659 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3643_3659 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1609_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 3643 3659 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3643_3659 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            by_cases h29e : m.factorization 29 = 2
            · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
              obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
              obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
              exact close_mono4_u 3617 3623 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num)
                hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_3617_3623 hp4) (by norm_num) (by norm_num)
            · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
              exact close_mono4 3623 3631 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1_5 hl2 hl3 (gap_3623_3631 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
            exact close_mono4 3593 3607 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3593_3607 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1621_5 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 3583 3593 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3583_3593 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 3547 3557 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3547_3557 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1637_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 3499 3511 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3499_3511 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 3413 3433 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3413_3433 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 3391 3407 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3391_3407 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 3373 3389 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3373_3389 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1669_8 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 3361 3371 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3361_3371 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 3271 3299 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3271_3299 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 3259 3271 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3259_3271 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1699_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 3253 3257 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3253_3257 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            by_cases h29e : m.factorization 29 = 2
            · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
              obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
              obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
              exact close_mono4_u 3209 3217 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num)
                hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_3209_3217 hp4) (by norm_num) (by norm_num)
            · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
              exact close_mono4 3217 3221 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1_5 hl2 hl3 (gap_3217_3221 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1721_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 3169 3181 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3169_3181 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 3167 3169 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3167_3169 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
            exact close_mono4 3121 3137 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3121_3137 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1741_5 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 3109 3119 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3109_3119 hp4) (by norm_num) (by norm_num)
        · have hlo_2 : 1747 ≤ p3 := (gap_1741_1747 hp3).resolve_left hc3
          have hl := primes_1747_2221 hlo_2 hp3_hi hp3
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 3089 3109 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3089_3109 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1753_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 3067 3079 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3067_3079 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1759_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 3049 3061 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_3049_3061 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            by_cases h29e : m.factorization 29 = 2
            · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
              obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
              obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
              exact close_mono4_u 2999 3001 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num)
                hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_2999_3001 hp4) (by norm_num) (by norm_num)
            · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
              exact close_mono4 3001 3011 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1_5 hl2 hl3 (gap_3001_3011 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1783_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2971 2999 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2971_2999 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
            exact close_mono4 2971 2999 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2971_2999 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 2963 2969 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2963_2969 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1801_6 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2927 2939 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2927_2939 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 2903 2909 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2903_2909 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1823_2 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2861 2879 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2861_2879 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1831_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2857 2861 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2857_2861 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 2819 2833 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2819_2833 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1861_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2777 2789 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2777_2789 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 2767 2777 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2767_2777 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1871_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2753 2767 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2753_2767 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 2753 2767 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2753_2767 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 2753 2767 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2753_2767 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            by_cases h29e : m.factorization 29 = 2
            · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
              obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
              obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
              exact close_mono4_u 2741 2749 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num)
                hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_2741_2749 hp4) (by norm_num) (by norm_num)
            · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
              exact close_mono4 2749 2753 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1_5 hl2 hl3 (gap_2749_2753 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 2719 2729 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2719_2729 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1901_8 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2699 2707 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2699_2707 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1907_6 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2689 2693 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2689_2693 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1913_5 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2677 2683 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2677_2683 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 2633 2647 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2633_2647 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 2633 2647 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2633_2647 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1949_2 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2609 2617 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2609_2617 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1951_5 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2593 2609 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2593_2609 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 2557 2579 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2557_2579 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 2557 2579 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2557_2579 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 2543 2549 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2543_2549 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 2531 2539 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2531_2539 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_1997_8 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2521 2531 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2521_2531 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 2521 2531 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2521_2531 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_2003_8 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2503 2521 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2503_2521 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_2011_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2503 2521 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2503_2521 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_2017_5 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2477 2503 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2477_2503 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_2027_5 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2477 2503 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2477_2503 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 2477 2503 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2477_2503 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
            exact close_mono4 2459 2467 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2459_2467 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_2053_6 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2441 2447 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2441_2447 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_2063_2 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2423 2437 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2423_2437 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
            exact close_mono4 2423 2437 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2423_2437 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_2081_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2399 2411 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2399_2411 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 2399 2411 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2399_2411 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            by_cases h29e : m.factorization 29 = 2
            · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
              obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
              obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
              exact close_mono4_u 2393 2399 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num)
                hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_2393_2399 hp4) (by norm_num) (by norm_num)
            · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
              exact close_mono4 2399 2411 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
                (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1_5 hl2 hl3 (gap_2399_2411 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 2393 2399 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2393_2399 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 2383 2389 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2383_2389 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_2111_8 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2357 2371 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2357_2371 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 2357 2371 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2357_2371 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 2341 2347 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2341_2347 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_2131_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2341 2347 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2341_2347 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 2333 2339 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2333_2339 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 2311 2333 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2311_2333 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_2143_5 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2311 2333 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2311_2333 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
            exact close_mono4 2311 2333 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2311_2333 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_2161_5 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2297 2309 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2297_2309 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3
            exact close_mono4 2287 2293 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2287_2293 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_2203_6 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2251 2267 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2251_2267 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7
            exact close_mono4 2251 2267 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2251_2267 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_std_1 hm0 (by norm_num) h3d
            exact close_mono4 2251 2267 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2251_2267 hp4) (by norm_num) (by norm_num)
          ·
            have hl3 := lo_2221_3 hm0 h3d hm3 hm7 heq hs_e hbads
            exact close_mono4 2243 2251 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
              (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 (gap_2243_2251 hp4) (by norm_num) (by norm_num)

/-- Subcase `379 ≤ p2 ≤ 439` in `p1 = 29`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 439) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `443 ≤ p2 ≤ 503` in `p1 = 29`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 443 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 503) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `509 ≤ p2 ≤ 569` in `p1 = 29`. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 509 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 569) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 m hodd hc4 h29d h841d hge379 hq_571 hm3 hm7 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, h12, h23, h34, hp1, hp2, hp3, hp4, h1d, h2d, h3d, h4d, hpf, _, _⟩ :=
    omega4_decompose hm0 hc4
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp2_o := hodd_p hp2 h2d; have hp3_o := hodd_p hp3 h3d; have hp4_o := hodd_p hp4 h4d
  have hp1_eq : p1 = 29 := by
    have hmem : 29 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h29d, hm0⟩
    rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hle : p1 ≤ 29 := by rcases hmem with rfl | rfl | rfl | rfl <;> linarith only [h12, h23, h34]
    rcases hge379 p1 hp1 h1d with h | h
    · exact h
    · exfalso; linarith only [hle, h]
  subst hp1_eq
  have hp2_379 : 379 ≤ p2 := (hge379 p2 hp2 h2d).resolve_left (ne_of_gt h12)
  have hp2_571 : p2 ≤ 571 := by
    obtain ⟨q, hqp, hqd, hq29, hq571⟩ := hq_571
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · exact absurd rfl hq29
    · exact hq571
    · linarith only [h23, hq571]
    · linarith only [h23, h34, hq571]
  have hge_band : ∀ lo : ℕ, lo ≤ p2 → ∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ lo ≤ q := by
    intro lo hlo q hqp hqd
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hlo
    · exact Or.inr (by linarith only [hlo, h23])
    · exact Or.inr (by linarith only [hlo, h23, h34])
  by_cases h439 : p2 ≤ 439
  · exact h1 m hodd hc4 h29d h841d hge379 ⟨p2, hp2, h2d, ne_of_gt h12, h439⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · have hp2_443 : 443 ≤ p2 := by
      have h441 : 441 ≤ p2 := odd_ge_of_gt (Nat.lt_of_not_ge h439) (by decide) hp2_o
      by_contra hlt; push Not at hlt
      interval_cases p2 <;> exact absurd hp2 (by norm_num)
    by_cases h503 : p2 ≤ 503
    · exact h2 m hodd hc4 h29d h841d (hge_band 443 hp2_443) ⟨p2, hp2, h2d, ne_of_gt h12, h503⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
    · have hp2_509 : 509 ≤ p2 := by
        have h505 : 505 ≤ p2 := odd_ge_of_gt (Nat.lt_of_not_ge h503) (by decide) hp2_o
        by_contra hlt; push Not at hlt
        interval_cases p2 <;> first | exact absurd hp2_o (by decide) | exact absurd hp2 (by norm_num)
      by_cases h569 : p2 ≤ 569
      · exact h3 m hodd hc4 h29d h841d (hge_band 509 hp2_509) ⟨p2, hp2, h2d, ne_of_gt h12, h569⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · have hp2_571_lo : 571 ≤ p2 := odd_ge_of_gt (Nat.lt_of_not_ge h569) (by decide) hp2_o
        have hp2_eq : p2 = 571 := Nat.le_antisymm hp2_571 hp2_571_lo
        subst hp2_eq
        have hbads : HBads m := ⟨hs3, hs5, hs7, hs17, hs19, hs29, hs31, hs41, hs43, hs53, hs67⟩
        exact elim_29_571 hm0 hm3 hm7 heq hs_e hbads h23 h34 hp3 hp4 hp3_o hp4_o h1d h841d h2d h3d hpf

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
