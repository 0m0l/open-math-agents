import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Eliminating `953 ≤ p2 ≤ 977` and splitting `787 ≤ p2 ≤ 947` in `ω(m) = 4, p1 = 29, 841 ∣ m`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3`:
1. Completely eliminates `953 ≤ p2 ≤ 977`.
2. Splits `787 ≤ p2 ≤ 947` into `H1` (`[787, 839]`), `H2` (`[853, 907]`), and `H3` (`[911, 947]`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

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

private lemma euler_bad_547 : (3 : ZMod 547) ^ ((547 - 1) / 2) ≠ 1 := by
  have : NeZero 547 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 547) ^ 2 = (9 : ZMod 547) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 547 = 9)
  have p_4 : (3 : ZMod 547) ^ 4 = (81 : ZMod 547) := by
    have hs : (3 : ZMod 547) ^ 4 = (3 : ZMod 547) ^ 2 * (3 : ZMod 547) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 547 = 81)
  have p_8 : (3 : ZMod 547) ^ 8 = (544 : ZMod 547) := by
    have hs : (3 : ZMod 547) ^ 8 = (3 : ZMod 547) ^ 4 * (3 : ZMod 547) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 547 = 544)
  have p_16 : (3 : ZMod 547) ^ 16 = (9 : ZMod 547) := by
    have hs : (3 : ZMod 547) ^ 16 = (3 : ZMod 547) ^ 8 * (3 : ZMod 547) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (544 * 544) % 547 = 9)
  have p_32 : (3 : ZMod 547) ^ 32 = (81 : ZMod 547) := by
    have hs : (3 : ZMod 547) ^ 32 = (3 : ZMod 547) ^ 16 * (3 : ZMod 547) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (9 * 9) % 547 = 81)
  have p_64 : (3 : ZMod 547) ^ 64 = (544 : ZMod 547) := by
    have hs : (3 : ZMod 547) ^ 64 = (3 : ZMod 547) ^ 32 * (3 : ZMod 547) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (81 * 81) % 547 = 544)
  have p_128 : (3 : ZMod 547) ^ 128 = (9 : ZMod 547) := by
    have hs : (3 : ZMod 547) ^ 128 = (3 : ZMod 547) ^ 64 * (3 : ZMod 547) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (544 * 544) % 547 = 9)
  have p_256 : (3 : ZMod 547) ^ 256 = (81 : ZMod 547) := by
    have hs : (3 : ZMod 547) ^ 256 = (3 : ZMod 547) ^ 128 * (3 : ZMod 547) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (9 * 9) % 547 = 81)
  have hval : (3 : ZMod 547) ^ ((547 - 1) / 2) = (546 : ZMod 547) := by
    have hexp : (547 - 1) / 2 = 1 + 16 + 256 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 547) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_16]
    rw [p_256]
    rw [show (3 : ZMod 547) * (9 : ZMod 547) = (27 : ZMod 547) from zmul_step (by norm_num : (3 * 9) % 547 = 27)]
    exact zmul_step (by norm_num : (27 * 81) % 547 = 546)
  intro h; rw [hval] at h
  change ((546 : ℕ) : ZMod 547) = ((1 : ℕ) : ZMod 547) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_1291 : (3 : ZMod 1291) ^ ((1291 - 1) / 2) ≠ 1 := by
  have : NeZero 1291 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 1291) ^ 2 = (9 : ZMod 1291) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 1291 = 9)
  have p_4 : (3 : ZMod 1291) ^ 4 = (81 : ZMod 1291) := by
    have hs : (3 : ZMod 1291) ^ 4 = (3 : ZMod 1291) ^ 2 * (3 : ZMod 1291) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 1291 = 81)
  have p_8 : (3 : ZMod 1291) ^ 8 = (106 : ZMod 1291) := by
    have hs : (3 : ZMod 1291) ^ 8 = (3 : ZMod 1291) ^ 4 * (3 : ZMod 1291) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 1291 = 106)
  have p_16 : (3 : ZMod 1291) ^ 16 = (908 : ZMod 1291) := by
    have hs : (3 : ZMod 1291) ^ 16 = (3 : ZMod 1291) ^ 8 * (3 : ZMod 1291) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (106 * 106) % 1291 = 908)
  have p_32 : (3 : ZMod 1291) ^ 32 = (806 : ZMod 1291) := by
    have hs : (3 : ZMod 1291) ^ 32 = (3 : ZMod 1291) ^ 16 * (3 : ZMod 1291) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (908 * 908) % 1291 = 806)
  have p_64 : (3 : ZMod 1291) ^ 64 = (263 : ZMod 1291) := by
    have hs : (3 : ZMod 1291) ^ 64 = (3 : ZMod 1291) ^ 32 * (3 : ZMod 1291) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (806 * 806) % 1291 = 263)
  have p_128 : (3 : ZMod 1291) ^ 128 = (746 : ZMod 1291) := by
    have hs : (3 : ZMod 1291) ^ 128 = (3 : ZMod 1291) ^ 64 * (3 : ZMod 1291) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (263 * 263) % 1291 = 746)
  have p_256 : (3 : ZMod 1291) ^ 256 = (95 : ZMod 1291) := by
    have hs : (3 : ZMod 1291) ^ 256 = (3 : ZMod 1291) ^ 128 * (3 : ZMod 1291) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (746 * 746) % 1291 = 95)
  have p_512 : (3 : ZMod 1291) ^ 512 = (1279 : ZMod 1291) := by
    have hs : (3 : ZMod 1291) ^ 512 = (3 : ZMod 1291) ^ 256 * (3 : ZMod 1291) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (95 * 95) % 1291 = 1279)
  have hval : (3 : ZMod 1291) ^ ((1291 - 1) / 2) = (1290 : ZMod 1291) := by
    have hexp : (1291 - 1) / 2 = 1 + 4 + 128 + 512 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 1291) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_4]
    rw [p_128]
    rw [p_512]
    rw [show (3 : ZMod 1291) * (81 : ZMod 1291) = (243 : ZMod 1291) from zmul_step (by norm_num : (3 * 81) % 1291 = 243)]
    rw [show (243 : ZMod 1291) * (746 : ZMod 1291) = (538 : ZMod 1291) from zmul_step (by norm_num : (243 * 746) % 1291 = 538)]
    exact zmul_step (by norm_num : (538 * 1279) % 1291 = 1290)
  intro h; rw [hval] at h
  change ((1290 : ℕ) : ZMod 1291) = ((1 : ℕ) : ZMod 1291) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_1301 : (3 : ZMod 1301) ^ ((1301 - 1) / 2) ≠ 1 := by
  have : NeZero 1301 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 1301) ^ 2 = (9 : ZMod 1301) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 1301 = 9)
  have p_4 : (3 : ZMod 1301) ^ 4 = (81 : ZMod 1301) := by
    have hs : (3 : ZMod 1301) ^ 4 = (3 : ZMod 1301) ^ 2 * (3 : ZMod 1301) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 1301 = 81)
  have p_8 : (3 : ZMod 1301) ^ 8 = (56 : ZMod 1301) := by
    have hs : (3 : ZMod 1301) ^ 8 = (3 : ZMod 1301) ^ 4 * (3 : ZMod 1301) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 1301 = 56)
  have p_16 : (3 : ZMod 1301) ^ 16 = (534 : ZMod 1301) := by
    have hs : (3 : ZMod 1301) ^ 16 = (3 : ZMod 1301) ^ 8 * (3 : ZMod 1301) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (56 * 56) % 1301 = 534)
  have p_32 : (3 : ZMod 1301) ^ 32 = (237 : ZMod 1301) := by
    have hs : (3 : ZMod 1301) ^ 32 = (3 : ZMod 1301) ^ 16 * (3 : ZMod 1301) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (534 * 534) % 1301 = 237)
  have p_64 : (3 : ZMod 1301) ^ 64 = (226 : ZMod 1301) := by
    have hs : (3 : ZMod 1301) ^ 64 = (3 : ZMod 1301) ^ 32 * (3 : ZMod 1301) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (237 * 237) % 1301 = 226)
  have p_128 : (3 : ZMod 1301) ^ 128 = (337 : ZMod 1301) := by
    have hs : (3 : ZMod 1301) ^ 128 = (3 : ZMod 1301) ^ 64 * (3 : ZMod 1301) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (226 * 226) % 1301 = 337)
  have p_256 : (3 : ZMod 1301) ^ 256 = (382 : ZMod 1301) := by
    have hs : (3 : ZMod 1301) ^ 256 = (3 : ZMod 1301) ^ 128 * (3 : ZMod 1301) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (337 * 337) % 1301 = 382)
  have p_512 : (3 : ZMod 1301) ^ 512 = (212 : ZMod 1301) := by
    have hs : (3 : ZMod 1301) ^ 512 = (3 : ZMod 1301) ^ 256 * (3 : ZMod 1301) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (382 * 382) % 1301 = 212)
  have hval : (3 : ZMod 1301) ^ ((1301 - 1) / 2) = (1300 : ZMod 1301) := by
    have hexp : (1301 - 1) / 2 = 2 + 8 + 128 + 512 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 1301) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_8]
    rw [p_128]
    rw [p_512]
    rw [show (9 : ZMod 1301) * (56 : ZMod 1301) = (504 : ZMod 1301) from zmul_step (by norm_num : (9 * 56) % 1301 = 504)]
    rw [show (504 : ZMod 1301) * (337 : ZMod 1301) = (718 : ZMod 1301) from zmul_step (by norm_num : (504 * 337) % 1301 = 718)]
    exact zmul_step (by norm_num : (718 * 212) % 1301 = 1300)
  intro h; rw [hval] at h
  change ((1300 : ℕ) : ZMod 1301) = ((1 : ℕ) : ZMod 1301) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_2141 : (3 : ZMod 2141) ^ ((2141 - 1) / 2) ≠ 1 := by
  have : NeZero 2141 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 2141) ^ 2 = (9 : ZMod 2141) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 2141 = 9)
  have p_4 : (3 : ZMod 2141) ^ 4 = (81 : ZMod 2141) := by
    have hs : (3 : ZMod 2141) ^ 4 = (3 : ZMod 2141) ^ 2 * (3 : ZMod 2141) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 2141 = 81)
  have p_8 : (3 : ZMod 2141) ^ 8 = (138 : ZMod 2141) := by
    have hs : (3 : ZMod 2141) ^ 8 = (3 : ZMod 2141) ^ 4 * (3 : ZMod 2141) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 2141 = 138)
  have p_16 : (3 : ZMod 2141) ^ 16 = (1916 : ZMod 2141) := by
    have hs : (3 : ZMod 2141) ^ 16 = (3 : ZMod 2141) ^ 8 * (3 : ZMod 2141) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (138 * 138) % 2141 = 1916)
  have p_32 : (3 : ZMod 2141) ^ 32 = (1382 : ZMod 2141) := by
    have hs : (3 : ZMod 2141) ^ 32 = (3 : ZMod 2141) ^ 16 * (3 : ZMod 2141) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (1916 * 1916) % 2141 = 1382)
  have p_64 : (3 : ZMod 2141) ^ 64 = (152 : ZMod 2141) := by
    have hs : (3 : ZMod 2141) ^ 64 = (3 : ZMod 2141) ^ 32 * (3 : ZMod 2141) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (1382 * 1382) % 2141 = 152)
  have p_128 : (3 : ZMod 2141) ^ 128 = (1694 : ZMod 2141) := by
    have hs : (3 : ZMod 2141) ^ 128 = (3 : ZMod 2141) ^ 64 * (3 : ZMod 2141) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (152 * 152) % 2141 = 1694)
  have p_256 : (3 : ZMod 2141) ^ 256 = (696 : ZMod 2141) := by
    have hs : (3 : ZMod 2141) ^ 256 = (3 : ZMod 2141) ^ 128 * (3 : ZMod 2141) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (1694 * 1694) % 2141 = 696)
  have p_512 : (3 : ZMod 2141) ^ 512 = (550 : ZMod 2141) := by
    have hs : (3 : ZMod 2141) ^ 512 = (3 : ZMod 2141) ^ 256 * (3 : ZMod 2141) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (696 * 696) % 2141 = 550)
  have p_1024 : (3 : ZMod 2141) ^ 1024 = (619 : ZMod 2141) := by
    have hs : (3 : ZMod 2141) ^ 1024 = (3 : ZMod 2141) ^ 512 * (3 : ZMod 2141) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (550 * 550) % 2141 = 619)
  have hval : (3 : ZMod 2141) ^ ((2141 - 1) / 2) = (2140 : ZMod 2141) := by
    have hexp : (2141 - 1) / 2 = 2 + 4 + 8 + 32 + 1024 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 2141) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_4]
    rw [p_8]
    rw [p_32]
    rw [p_1024]
    rw [show (9 : ZMod 2141) * (81 : ZMod 2141) = (729 : ZMod 2141) from zmul_step (by norm_num : (9 * 81) % 2141 = 729)]
    rw [show (729 : ZMod 2141) * (138 : ZMod 2141) = (2116 : ZMod 2141) from zmul_step (by norm_num : (729 * 138) % 2141 = 2116)]
    rw [show (2116 : ZMod 2141) * (1382 : ZMod 2141) = (1847 : ZMod 2141) from zmul_step (by norm_num : (2116 * 1382) % 2141 = 1847)]
    exact zmul_step (by norm_num : (1847 * 619) % 2141 = 2140)
  intro h; rw [hval] at h
  change ((2140 : ℕ) : ZMod 2141) = ((1 : ℕ) : ZMod 2141) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_5023 : (3 : ZMod 5023) ^ ((5023 - 1) / 2) ≠ 1 := by
  have : NeZero 5023 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 5023) ^ 2 = (9 : ZMod 5023) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 5023 = 9)
  have p_4 : (3 : ZMod 5023) ^ 4 = (81 : ZMod 5023) := by
    have hs : (3 : ZMod 5023) ^ 4 = (3 : ZMod 5023) ^ 2 * (3 : ZMod 5023) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 5023 = 81)
  have p_8 : (3 : ZMod 5023) ^ 8 = (1538 : ZMod 5023) := by
    have hs : (3 : ZMod 5023) ^ 8 = (3 : ZMod 5023) ^ 4 * (3 : ZMod 5023) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 5023 = 1538)
  have p_16 : (3 : ZMod 5023) ^ 16 = (4634 : ZMod 5023) := by
    have hs : (3 : ZMod 5023) ^ 16 = (3 : ZMod 5023) ^ 8 * (3 : ZMod 5023) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (1538 * 1538) % 5023 = 4634)
  have p_32 : (3 : ZMod 5023) ^ 32 = (631 : ZMod 5023) := by
    have hs : (3 : ZMod 5023) ^ 32 = (3 : ZMod 5023) ^ 16 * (3 : ZMod 5023) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (4634 * 4634) % 5023 = 631)
  have p_64 : (3 : ZMod 5023) ^ 64 = (1344 : ZMod 5023) := by
    have hs : (3 : ZMod 5023) ^ 64 = (3 : ZMod 5023) ^ 32 * (3 : ZMod 5023) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (631 * 631) % 5023 = 1344)
  have p_128 : (3 : ZMod 5023) ^ 128 = (3079 : ZMod 5023) := by
    have hs : (3 : ZMod 5023) ^ 128 = (3 : ZMod 5023) ^ 64 * (3 : ZMod 5023) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (1344 * 1344) % 5023 = 3079)
  have p_256 : (3 : ZMod 5023) ^ 256 = (1840 : ZMod 5023) := by
    have hs : (3 : ZMod 5023) ^ 256 = (3 : ZMod 5023) ^ 128 * (3 : ZMod 5023) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (3079 * 3079) % 5023 = 1840)
  have p_512 : (3 : ZMod 5023) ^ 512 = (98 : ZMod 5023) := by
    have hs : (3 : ZMod 5023) ^ 512 = (3 : ZMod 5023) ^ 256 * (3 : ZMod 5023) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (1840 * 1840) % 5023 = 98)
  have p_1024 : (3 : ZMod 5023) ^ 1024 = (4581 : ZMod 5023) := by
    have hs : (3 : ZMod 5023) ^ 1024 = (3 : ZMod 5023) ^ 512 * (3 : ZMod 5023) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (98 * 98) % 5023 = 4581)
  have p_2048 : (3 : ZMod 5023) ^ 2048 = (4490 : ZMod 5023) := by
    have hs : (3 : ZMod 5023) ^ 2048 = (3 : ZMod 5023) ^ 1024 * (3 : ZMod 5023) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (4581 * 4581) % 5023 = 4490)
  have hval : (3 : ZMod 5023) ^ ((5023 - 1) / 2) = (5022 : ZMod 5023) := by
    have hexp : (5023 - 1) / 2 = 1 + 2 + 4 + 8 + 64 + 128 + 256 + 2048 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 5023) ^ k) hexp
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
    rw [p_64]
    rw [p_128]
    rw [p_256]
    rw [p_2048]
    rw [show (3 : ZMod 5023) * (9 : ZMod 5023) = (27 : ZMod 5023) from zmul_step (by norm_num : (3 * 9) % 5023 = 27)]
    rw [show (27 : ZMod 5023) * (81 : ZMod 5023) = (2187 : ZMod 5023) from zmul_step (by norm_num : (27 * 81) % 5023 = 2187)]
    rw [show (2187 : ZMod 5023) * (1538 : ZMod 5023) = (3219 : ZMod 5023) from zmul_step (by norm_num : (2187 * 1538) % 5023 = 3219)]
    rw [show (3219 : ZMod 5023) * (1344 : ZMod 5023) = (1533 : ZMod 5023) from zmul_step (by norm_num : (3219 * 1344) % 5023 = 1533)]
    rw [show (1533 : ZMod 5023) * (3079 : ZMod 5023) = (3510 : ZMod 5023) from zmul_step (by norm_num : (1533 * 3079) % 5023 = 3510)]
    rw [show (3510 : ZMod 5023) * (1840 : ZMod 5023) = (3845 : ZMod 5023) from zmul_step (by norm_num : (3510 * 1840) % 5023 = 3845)]
    exact zmul_step (by norm_num : (3845 * 4490) % 5023 = 5022)
  intro h; rw [hval] at h
  change ((5022 : ℕ) : ZMod 5023) = ((1 : ℕ) : ZMod 5023) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_5741 : (3 : ZMod 5741) ^ ((5741 - 1) / 2) ≠ 1 := by
  have : NeZero 5741 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 5741) ^ 2 = (9 : ZMod 5741) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 5741 = 9)
  have p_4 : (3 : ZMod 5741) ^ 4 = (81 : ZMod 5741) := by
    have hs : (3 : ZMod 5741) ^ 4 = (3 : ZMod 5741) ^ 2 * (3 : ZMod 5741) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 5741 = 81)
  have p_8 : (3 : ZMod 5741) ^ 8 = (820 : ZMod 5741) := by
    have hs : (3 : ZMod 5741) ^ 8 = (3 : ZMod 5741) ^ 4 * (3 : ZMod 5741) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 5741 = 820)
  have p_16 : (3 : ZMod 5741) ^ 16 = (703 : ZMod 5741) := by
    have hs : (3 : ZMod 5741) ^ 16 = (3 : ZMod 5741) ^ 8 * (3 : ZMod 5741) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (820 * 820) % 5741 = 703)
  have p_32 : (3 : ZMod 5741) ^ 32 = (483 : ZMod 5741) := by
    have hs : (3 : ZMod 5741) ^ 32 = (3 : ZMod 5741) ^ 16 * (3 : ZMod 5741) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (703 * 703) % 5741 = 483)
  have p_64 : (3 : ZMod 5741) ^ 64 = (3649 : ZMod 5741) := by
    have hs : (3 : ZMod 5741) ^ 64 = (3 : ZMod 5741) ^ 32 * (3 : ZMod 5741) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (483 * 483) % 5741 = 3649)
  have p_128 : (3 : ZMod 5741) ^ 128 = (1822 : ZMod 5741) := by
    have hs : (3 : ZMod 5741) ^ 128 = (3 : ZMod 5741) ^ 64 * (3 : ZMod 5741) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (3649 * 3649) % 5741 = 1822)
  have p_256 : (3 : ZMod 5741) ^ 256 = (1386 : ZMod 5741) := by
    have hs : (3 : ZMod 5741) ^ 256 = (3 : ZMod 5741) ^ 128 * (3 : ZMod 5741) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (1822 * 1822) % 5741 = 1386)
  have p_512 : (3 : ZMod 5741) ^ 512 = (3502 : ZMod 5741) := by
    have hs : (3 : ZMod 5741) ^ 512 = (3 : ZMod 5741) ^ 256 * (3 : ZMod 5741) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (1386 * 1386) % 5741 = 3502)
  have p_1024 : (3 : ZMod 5741) ^ 1024 = (1228 : ZMod 5741) := by
    have hs : (3 : ZMod 5741) ^ 1024 = (3 : ZMod 5741) ^ 512 * (3 : ZMod 5741) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (3502 * 3502) % 5741 = 1228)
  have p_2048 : (3 : ZMod 5741) ^ 2048 = (3842 : ZMod 5741) := by
    have hs : (3 : ZMod 5741) ^ 2048 = (3 : ZMod 5741) ^ 1024 * (3 : ZMod 5741) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (1228 * 1228) % 5741 = 3842)
  have hval : (3 : ZMod 5741) ^ ((5741 - 1) / 2) = (5740 : ZMod 5741) := by
    have hexp : (5741 - 1) / 2 = 2 + 4 + 16 + 32 + 256 + 512 + 2048 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 5741) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_4]
    rw [p_16]
    rw [p_32]
    rw [p_256]
    rw [p_512]
    rw [p_2048]
    rw [show (9 : ZMod 5741) * (81 : ZMod 5741) = (729 : ZMod 5741) from zmul_step (by norm_num : (9 * 81) % 5741 = 729)]
    rw [show (729 : ZMod 5741) * (703 : ZMod 5741) = (1538 : ZMod 5741) from zmul_step (by norm_num : (729 * 703) % 5741 = 1538)]
    rw [show (1538 : ZMod 5741) * (483 : ZMod 5741) = (2265 : ZMod 5741) from zmul_step (by norm_num : (1538 * 483) % 5741 = 2265)]
    rw [show (2265 : ZMod 5741) * (1386 : ZMod 5741) = (4704 : ZMod 5741) from zmul_step (by norm_num : (2265 * 1386) % 5741 = 4704)]
    rw [show (4704 : ZMod 5741) * (3502 : ZMod 5741) = (2479 : ZMod 5741) from zmul_step (by norm_num : (4704 * 3502) % 5741 = 2479)]
    exact zmul_step (by norm_num : (2479 * 3842) % 5741 = 5740)
  intro h; rw [hval] at h
  change ((5740 : ℕ) : ZMod 5741) = ((1 : ℕ) : ZMod 5741) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_6221 : (3 : ZMod 6221) ^ ((6221 - 1) / 2) ≠ 1 := by
  have : NeZero 6221 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 6221) ^ 2 = (9 : ZMod 6221) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 6221 = 9)
  have p_4 : (3 : ZMod 6221) ^ 4 = (81 : ZMod 6221) := by
    have hs : (3 : ZMod 6221) ^ 4 = (3 : ZMod 6221) ^ 2 * (3 : ZMod 6221) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 6221 = 81)
  have p_8 : (3 : ZMod 6221) ^ 8 = (340 : ZMod 6221) := by
    have hs : (3 : ZMod 6221) ^ 8 = (3 : ZMod 6221) ^ 4 * (3 : ZMod 6221) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 6221 = 340)
  have p_16 : (3 : ZMod 6221) ^ 16 = (3622 : ZMod 6221) := by
    have hs : (3 : ZMod 6221) ^ 16 = (3 : ZMod 6221) ^ 8 * (3 : ZMod 6221) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (340 * 340) % 6221 = 3622)
  have p_32 : (3 : ZMod 6221) ^ 32 = (5016 : ZMod 6221) := by
    have hs : (3 : ZMod 6221) ^ 32 = (3 : ZMod 6221) ^ 16 * (3 : ZMod 6221) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (3622 * 3622) % 6221 = 5016)
  have p_64 : (3 : ZMod 6221) ^ 64 = (2532 : ZMod 6221) := by
    have hs : (3 : ZMod 6221) ^ 64 = (3 : ZMod 6221) ^ 32 * (3 : ZMod 6221) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (5016 * 5016) % 6221 = 2532)
  have p_128 : (3 : ZMod 6221) ^ 128 = (3394 : ZMod 6221) := by
    have hs : (3 : ZMod 6221) ^ 128 = (3 : ZMod 6221) ^ 64 * (3 : ZMod 6221) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (2532 * 2532) % 6221 = 3394)
  have p_256 : (3 : ZMod 6221) ^ 256 = (4165 : ZMod 6221) := by
    have hs : (3 : ZMod 6221) ^ 256 = (3 : ZMod 6221) ^ 128 * (3 : ZMod 6221) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (3394 * 3394) % 6221 = 4165)
  have p_512 : (3 : ZMod 6221) ^ 512 = (3077 : ZMod 6221) := by
    have hs : (3 : ZMod 6221) ^ 512 = (3 : ZMod 6221) ^ 256 * (3 : ZMod 6221) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (4165 * 4165) % 6221 = 3077)
  have p_1024 : (3 : ZMod 6221) ^ 1024 = (5788 : ZMod 6221) := by
    have hs : (3 : ZMod 6221) ^ 1024 = (3 : ZMod 6221) ^ 512 * (3 : ZMod 6221) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (3077 * 3077) % 6221 = 5788)
  have p_2048 : (3 : ZMod 6221) ^ 2048 = (859 : ZMod 6221) := by
    have hs : (3 : ZMod 6221) ^ 2048 = (3 : ZMod 6221) ^ 1024 * (3 : ZMod 6221) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (5788 * 5788) % 6221 = 859)
  have hval : (3 : ZMod 6221) ^ ((6221 - 1) / 2) = (6220 : ZMod 6221) := by
    have hexp : (6221 - 1) / 2 = 2 + 4 + 32 + 1024 + 2048 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 6221) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_4]
    rw [p_32]
    rw [p_1024]
    rw [p_2048]
    rw [show (9 : ZMod 6221) * (81 : ZMod 6221) = (729 : ZMod 6221) from zmul_step (by norm_num : (9 * 81) % 6221 = 729)]
    rw [show (729 : ZMod 6221) * (5016 : ZMod 6221) = (4937 : ZMod 6221) from zmul_step (by norm_num : (729 * 5016) % 6221 = 4937)]
    rw [show (4937 : ZMod 6221) * (5788 : ZMod 6221) = (2303 : ZMod 6221) from zmul_step (by norm_num : (4937 * 5788) % 6221 = 2303)]
    exact zmul_step (by norm_num : (2303 * 859) % 6221 = 6220)
  intro h; rw [hval] at h
  change ((6220 : ℕ) : ZMod 6221) = ((1 : ℕ) : ZMod 6221) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_12343 : (3 : ZMod 12343) ^ ((12343 - 1) / 2) ≠ 1 := by
  have : NeZero 12343 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 12343) ^ 2 = (9 : ZMod 12343) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 12343 = 9)
  have p_4 : (3 : ZMod 12343) ^ 4 = (81 : ZMod 12343) := by
    have hs : (3 : ZMod 12343) ^ 4 = (3 : ZMod 12343) ^ 2 * (3 : ZMod 12343) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 12343 = 81)
  have p_8 : (3 : ZMod 12343) ^ 8 = (6561 : ZMod 12343) := by
    have hs : (3 : ZMod 12343) ^ 8 = (3 : ZMod 12343) ^ 4 * (3 : ZMod 12343) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 12343 = 6561)
  have p_16 : (3 : ZMod 12343) ^ 16 = (6680 : ZMod 12343) := by
    have hs : (3 : ZMod 12343) ^ 16 = (3 : ZMod 12343) ^ 8 * (3 : ZMod 12343) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 12343 = 6680)
  have p_32 : (3 : ZMod 12343) ^ 32 = (2455 : ZMod 12343) := by
    have hs : (3 : ZMod 12343) ^ 32 = (3 : ZMod 12343) ^ 16 * (3 : ZMod 12343) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (6680 * 6680) % 12343 = 2455)
  have p_64 : (3 : ZMod 12343) ^ 64 = (3641 : ZMod 12343) := by
    have hs : (3 : ZMod 12343) ^ 64 = (3 : ZMod 12343) ^ 32 * (3 : ZMod 12343) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (2455 * 2455) % 12343 = 3641)
  have p_128 : (3 : ZMod 12343) ^ 128 = (499 : ZMod 12343) := by
    have hs : (3 : ZMod 12343) ^ 128 = (3 : ZMod 12343) ^ 64 * (3 : ZMod 12343) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (3641 * 3641) % 12343 = 499)
  have p_256 : (3 : ZMod 12343) ^ 256 = (2141 : ZMod 12343) := by
    have hs : (3 : ZMod 12343) ^ 256 = (3 : ZMod 12343) ^ 128 * (3 : ZMod 12343) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (499 * 499) % 12343 = 2141)
  have p_512 : (3 : ZMod 12343) ^ 512 = (4628 : ZMod 12343) := by
    have hs : (3 : ZMod 12343) ^ 512 = (3 : ZMod 12343) ^ 256 * (3 : ZMod 12343) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (2141 * 2141) % 12343 = 4628)
  have p_1024 : (3 : ZMod 12343) ^ 1024 = (3279 : ZMod 12343) := by
    have hs : (3 : ZMod 12343) ^ 1024 = (3 : ZMod 12343) ^ 512 * (3 : ZMod 12343) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (4628 * 4628) % 12343 = 3279)
  have p_2048 : (3 : ZMod 12343) ^ 2048 = (1088 : ZMod 12343) := by
    have hs : (3 : ZMod 12343) ^ 2048 = (3 : ZMod 12343) ^ 1024 * (3 : ZMod 12343) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (3279 * 3279) % 12343 = 1088)
  have p_4096 : (3 : ZMod 12343) ^ 4096 = (11159 : ZMod 12343) := by
    have hs : (3 : ZMod 12343) ^ 4096 = (3 : ZMod 12343) ^ 2048 * (3 : ZMod 12343) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (1088 * 1088) % 12343 = 11159)
  have hval : (3 : ZMod 12343) ^ ((12343 - 1) / 2) = (12342 : ZMod 12343) := by
    have hexp : (12343 - 1) / 2 = 1 + 2 + 8 + 16 + 2048 + 4096 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 12343) ^ k) hexp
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
    rw [p_2048]
    rw [p_4096]
    rw [show (3 : ZMod 12343) * (9 : ZMod 12343) = (27 : ZMod 12343) from zmul_step (by norm_num : (3 * 9) % 12343 = 27)]
    rw [show (27 : ZMod 12343) * (6561 : ZMod 12343) = (4345 : ZMod 12343) from zmul_step (by norm_num : (27 * 6561) % 12343 = 4345)]
    rw [show (4345 : ZMod 12343) * (6680 : ZMod 12343) = (6207 : ZMod 12343) from zmul_step (by norm_num : (4345 * 6680) % 12343 = 6207)]
    rw [show (6207 : ZMod 12343) * (1088 : ZMod 12343) = (1595 : ZMod 12343) from zmul_step (by norm_num : (6207 * 1088) % 12343 = 1595)]
    exact zmul_step (by norm_num : (1595 * 11159) % 12343 = 12342)
  intro h; rw [hval] at h
  change ((12342 : ℕ) : ZMod 12343) = ((1 : ℕ) : ZMod 12343) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_14071 : (3 : ZMod 14071) ^ ((14071 - 1) / 2) ≠ 1 := by
  have : NeZero 14071 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 14071) ^ 2 = (9 : ZMod 14071) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 14071 = 9)
  have p_4 : (3 : ZMod 14071) ^ 4 = (81 : ZMod 14071) := by
    have hs : (3 : ZMod 14071) ^ 4 = (3 : ZMod 14071) ^ 2 * (3 : ZMod 14071) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 14071 = 81)
  have p_8 : (3 : ZMod 14071) ^ 8 = (6561 : ZMod 14071) := by
    have hs : (3 : ZMod 14071) ^ 8 = (3 : ZMod 14071) ^ 4 * (3 : ZMod 14071) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 14071 = 6561)
  have p_16 : (3 : ZMod 14071) ^ 16 = (3532 : ZMod 14071) := by
    have hs : (3 : ZMod 14071) ^ 16 = (3 : ZMod 14071) ^ 8 * (3 : ZMod 14071) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 14071 = 3532)
  have p_32 : (3 : ZMod 14071) ^ 32 = (8118 : ZMod 14071) := by
    have hs : (3 : ZMod 14071) ^ 32 = (3 : ZMod 14071) ^ 16 * (3 : ZMod 14071) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (3532 * 3532) % 14071 = 8118)
  have p_64 : (3 : ZMod 14071) ^ 64 = (7431 : ZMod 14071) := by
    have hs : (3 : ZMod 14071) ^ 64 = (3 : ZMod 14071) ^ 32 * (3 : ZMod 14071) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (8118 * 8118) % 14071 = 7431)
  have p_128 : (3 : ZMod 14071) ^ 128 = (5157 : ZMod 14071) := by
    have hs : (3 : ZMod 14071) ^ 128 = (3 : ZMod 14071) ^ 64 * (3 : ZMod 14071) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (7431 * 7431) % 14071 = 5157)
  have p_256 : (3 : ZMod 14071) ^ 256 = (459 : ZMod 14071) := by
    have hs : (3 : ZMod 14071) ^ 256 = (3 : ZMod 14071) ^ 128 * (3 : ZMod 14071) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (5157 * 5157) % 14071 = 459)
  have p_512 : (3 : ZMod 14071) ^ 512 = (13687 : ZMod 14071) := by
    have hs : (3 : ZMod 14071) ^ 512 = (3 : ZMod 14071) ^ 256 * (3 : ZMod 14071) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (459 * 459) % 14071 = 13687)
  have p_1024 : (3 : ZMod 14071) ^ 1024 = (6746 : ZMod 14071) := by
    have hs : (3 : ZMod 14071) ^ 1024 = (3 : ZMod 14071) ^ 512 * (3 : ZMod 14071) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (13687 * 13687) % 14071 = 6746)
  have p_2048 : (3 : ZMod 14071) ^ 2048 = (2902 : ZMod 14071) := by
    have hs : (3 : ZMod 14071) ^ 2048 = (3 : ZMod 14071) ^ 1024 * (3 : ZMod 14071) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (6746 * 6746) % 14071 = 2902)
  have p_4096 : (3 : ZMod 14071) ^ 4096 = (7146 : ZMod 14071) := by
    have hs : (3 : ZMod 14071) ^ 4096 = (3 : ZMod 14071) ^ 2048 * (3 : ZMod 14071) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (2902 * 2902) % 14071 = 7146)
  have hval : (3 : ZMod 14071) ^ ((14071 - 1) / 2) = (14070 : ZMod 14071) := by
    have hexp : (14071 - 1) / 2 = 1 + 2 + 8 + 16 + 32 + 64 + 256 + 512 + 2048 + 4096 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 14071) ^ k) hexp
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
    rw [pow_one]
    rw [p_2]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [p_64]
    rw [p_256]
    rw [p_512]
    rw [p_2048]
    rw [p_4096]
    rw [show (3 : ZMod 14071) * (9 : ZMod 14071) = (27 : ZMod 14071) from zmul_step (by norm_num : (3 * 9) % 14071 = 27)]
    rw [show (27 : ZMod 14071) * (6561 : ZMod 14071) = (8295 : ZMod 14071) from zmul_step (by norm_num : (27 * 6561) % 14071 = 8295)]
    rw [show (8295 : ZMod 14071) * (3532 : ZMod 14071) = (2118 : ZMod 14071) from zmul_step (by norm_num : (8295 * 3532) % 14071 = 2118)]
    rw [show (2118 : ZMod 14071) * (8118 : ZMod 14071) = (13233 : ZMod 14071) from zmul_step (by norm_num : (2118 * 8118) % 14071 = 13233)]
    rw [show (13233 : ZMod 14071) * (7431 : ZMod 14071) = (6275 : ZMod 14071) from zmul_step (by norm_num : (13233 * 7431) % 14071 = 6275)]
    rw [show (6275 : ZMod 14071) * (459 : ZMod 14071) = (9741 : ZMod 14071) from zmul_step (by norm_num : (6275 * 459) % 14071 = 9741)]
    rw [show (9741 : ZMod 14071) * (13687 : ZMod 14071) = (2342 : ZMod 14071) from zmul_step (by norm_num : (9741 * 13687) % 14071 = 2342)]
    rw [show (2342 : ZMod 14071) * (2902 : ZMod 14071) = (191 : ZMod 14071) from zmul_step (by norm_num : (2342 * 2902) % 14071 = 191)]
    exact zmul_step (by norm_num : (191 * 7146) % 14071 = 14070)
  intro h; rw [hval] at h
  change ((14070 : ℕ) : ZMod 14071) = ((1 : ℕ) : ZMod 14071) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_29429 : (3 : ZMod 29429) ^ ((29429 - 1) / 2) ≠ 1 := by
  have : NeZero 29429 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 29429) ^ 2 = (9 : ZMod 29429) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 29429 = 9)
  have p_4 : (3 : ZMod 29429) ^ 4 = (81 : ZMod 29429) := by
    have hs : (3 : ZMod 29429) ^ 4 = (3 : ZMod 29429) ^ 2 * (3 : ZMod 29429) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 29429 = 81)
  have p_8 : (3 : ZMod 29429) ^ 8 = (6561 : ZMod 29429) := by
    have hs : (3 : ZMod 29429) ^ 8 = (3 : ZMod 29429) ^ 4 * (3 : ZMod 29429) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 29429 = 6561)
  have p_16 : (3 : ZMod 29429) ^ 16 = (21523 : ZMod 29429) := by
    have hs : (3 : ZMod 29429) ^ 16 = (3 : ZMod 29429) ^ 8 * (3 : ZMod 29429) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 29429 = 21523)
  have p_32 : (3 : ZMod 29429) ^ 32 = (27069 : ZMod 29429) := by
    have hs : (3 : ZMod 29429) ^ 32 = (3 : ZMod 29429) ^ 16 * (3 : ZMod 29429) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (21523 * 21523) % 29429 = 27069)
  have p_64 : (3 : ZMod 29429) ^ 64 = (7519 : ZMod 29429) := by
    have hs : (3 : ZMod 29429) ^ 64 = (3 : ZMod 29429) ^ 32 * (3 : ZMod 29429) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (27069 * 27069) % 29429 = 7519)
  have p_128 : (3 : ZMod 29429) ^ 128 = (2252 : ZMod 29429) := by
    have hs : (3 : ZMod 29429) ^ 128 = (3 : ZMod 29429) ^ 64 * (3 : ZMod 29429) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (7519 * 7519) % 29429 = 2252)
  have p_256 : (3 : ZMod 29429) ^ 256 = (9716 : ZMod 29429) := by
    have hs : (3 : ZMod 29429) ^ 256 = (3 : ZMod 29429) ^ 128 * (3 : ZMod 29429) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (2252 * 2252) % 29429 = 9716)
  have p_512 : (3 : ZMod 29429) ^ 512 = (21853 : ZMod 29429) := by
    have hs : (3 : ZMod 29429) ^ 512 = (3 : ZMod 29429) ^ 256 * (3 : ZMod 29429) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (9716 * 9716) % 29429 = 21853)
  have p_1024 : (3 : ZMod 29429) ^ 1024 = (9226 : ZMod 29429) := by
    have hs : (3 : ZMod 29429) ^ 1024 = (3 : ZMod 29429) ^ 512 * (3 : ZMod 29429) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (21853 * 21853) % 29429 = 9226)
  have p_2048 : (3 : ZMod 29429) ^ 2048 = (10408 : ZMod 29429) := by
    have hs : (3 : ZMod 29429) ^ 2048 = (3 : ZMod 29429) ^ 1024 * (3 : ZMod 29429) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (9226 * 9226) % 29429 = 10408)
  have p_4096 : (3 : ZMod 29429) ^ 4096 = (27744 : ZMod 29429) := by
    have hs : (3 : ZMod 29429) ^ 4096 = (3 : ZMod 29429) ^ 2048 * (3 : ZMod 29429) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (10408 * 10408) % 29429 = 27744)
  have p_8192 : (3 : ZMod 29429) ^ 8192 = (14041 : ZMod 29429) := by
    have hs : (3 : ZMod 29429) ^ 8192 = (3 : ZMod 29429) ^ 4096 * (3 : ZMod 29429) ^ 4096 := by rw [← pow_add]
    rw [hs, p_4096]
    exact zmul_step (by decide : (27744 * 27744) % 29429 = 14041)
  have hval : (3 : ZMod 29429) ^ ((29429 - 1) / 2) = (29428 : ZMod 29429) := by
    have hexp : (29429 - 1) / 2 = 2 + 8 + 16 + 32 + 64 + 256 + 2048 + 4096 + 8192 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 29429) ^ k) hexp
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
    rw [p_32]
    rw [p_64]
    rw [p_256]
    rw [p_2048]
    rw [p_4096]
    rw [p_8192]
    rw [show (9 : ZMod 29429) * (6561 : ZMod 29429) = (191 : ZMod 29429) from zmul_step (by norm_num : (9 * 6561) % 29429 = 191)]
    rw [show (191 : ZMod 29429) * (21523 : ZMod 29429) = (20262 : ZMod 29429) from zmul_step (by norm_num : (191 * 21523) % 29429 = 20262)]
    rw [show (20262 : ZMod 29429) * (27069 : ZMod 29429) = (3805 : ZMod 29429) from zmul_step (by norm_num : (20262 * 27069) % 29429 = 3805)]
    rw [show (3805 : ZMod 29429) * (7519 : ZMod 29429) = (4807 : ZMod 29429) from zmul_step (by norm_num : (3805 * 7519) % 29429 = 4807)]
    rw [show (4807 : ZMod 29429) * (9716 : ZMod 29429) = (989 : ZMod 29429) from zmul_step (by norm_num : (4807 * 9716) % 29429 = 989)]
    rw [show (989 : ZMod 29429) * (10408 : ZMod 29429) = (22791 : ZMod 29429) from zmul_step (by norm_num : (989 * 10408) % 29429 = 22791)]
    rw [show (22791 : ZMod 29429) * (27744 : ZMod 29429) = (2010 : ZMod 29429) from zmul_step (by norm_num : (22791 * 27744) % 29429 = 2010)]
    exact zmul_step (by norm_num : (2010 * 14041) % 29429 = 29428)
  intro h; rw [hval] at h
  change ((29428 : ℕ) : ZMod 29429) = ((1 : ℕ) : ZMod 29429) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_62189 : (3 : ZMod 62189) ^ ((62189 - 1) / 2) ≠ 1 := by
  have : NeZero 62189 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 62189) ^ 2 = (9 : ZMod 62189) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 62189 = 9)
  have p_4 : (3 : ZMod 62189) ^ 4 = (81 : ZMod 62189) := by
    have hs : (3 : ZMod 62189) ^ 4 = (3 : ZMod 62189) ^ 2 * (3 : ZMod 62189) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 62189 = 81)
  have p_8 : (3 : ZMod 62189) ^ 8 = (6561 : ZMod 62189) := by
    have hs : (3 : ZMod 62189) ^ 8 = (3 : ZMod 62189) ^ 4 * (3 : ZMod 62189) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 62189 = 6561)
  have p_16 : (3 : ZMod 62189) ^ 16 = (11933 : ZMod 62189) := by
    have hs : (3 : ZMod 62189) ^ 16 = (3 : ZMod 62189) ^ 8 * (3 : ZMod 62189) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 62189 = 11933)
  have p_32 : (3 : ZMod 62189) ^ 32 = (45868 : ZMod 62189) := by
    have hs : (3 : ZMod 62189) ^ 32 = (3 : ZMod 62189) ^ 16 * (3 : ZMod 62189) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (11933 * 11933) % 62189 = 45868)
  have p_64 : (3 : ZMod 62189) ^ 64 = (19554 : ZMod 62189) := by
    have hs : (3 : ZMod 62189) ^ 64 = (3 : ZMod 62189) ^ 32 * (3 : ZMod 62189) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (45868 * 45868) % 62189 = 19554)
  have p_128 : (3 : ZMod 62189) ^ 128 = (20944 : ZMod 62189) := by
    have hs : (3 : ZMod 62189) ^ 128 = (3 : ZMod 62189) ^ 64 * (3 : ZMod 62189) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (19554 * 19554) % 62189 = 20944)
  have p_256 : (3 : ZMod 62189) ^ 256 = (32119 : ZMod 62189) := by
    have hs : (3 : ZMod 62189) ^ 256 = (3 : ZMod 62189) ^ 128 * (3 : ZMod 62189) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (20944 * 20944) % 62189 = 32119)
  have p_512 : (3 : ZMod 62189) ^ 512 = (39029 : ZMod 62189) := by
    have hs : (3 : ZMod 62189) ^ 512 = (3 : ZMod 62189) ^ 256 * (3 : ZMod 62189) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (32119 * 32119) % 62189 = 39029)
  have p_1024 : (3 : ZMod 62189) ^ 1024 = (5475 : ZMod 62189) := by
    have hs : (3 : ZMod 62189) ^ 1024 = (3 : ZMod 62189) ^ 512 * (3 : ZMod 62189) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (39029 * 39029) % 62189 = 5475)
  have p_2048 : (3 : ZMod 62189) ^ 2048 = (527 : ZMod 62189) := by
    have hs : (3 : ZMod 62189) ^ 2048 = (3 : ZMod 62189) ^ 1024 * (3 : ZMod 62189) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (5475 * 5475) % 62189 = 527)
  have p_4096 : (3 : ZMod 62189) ^ 4096 = (28973 : ZMod 62189) := by
    have hs : (3 : ZMod 62189) ^ 4096 = (3 : ZMod 62189) ^ 2048 * (3 : ZMod 62189) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (527 * 527) % 62189 = 28973)
  have p_8192 : (3 : ZMod 62189) ^ 8192 = (7607 : ZMod 62189) := by
    have hs : (3 : ZMod 62189) ^ 8192 = (3 : ZMod 62189) ^ 4096 * (3 : ZMod 62189) ^ 4096 := by rw [← pow_add]
    rw [hs, p_4096]
    exact zmul_step (by decide : (28973 * 28973) % 62189 = 7607)
  have p_16384 : (3 : ZMod 62189) ^ 16384 = (30679 : ZMod 62189) := by
    have hs : (3 : ZMod 62189) ^ 16384 = (3 : ZMod 62189) ^ 8192 * (3 : ZMod 62189) ^ 8192 := by rw [← pow_add]
    rw [hs, p_8192]
    exact zmul_step (by decide : (7607 * 7607) % 62189 = 30679)
  have hval : (3 : ZMod 62189) ^ ((62189 - 1) / 2) = (62188 : ZMod 62189) := by
    have hexp : (62189 - 1) / 2 = 2 + 4 + 16 + 32 + 64 + 256 + 2048 + 4096 + 8192 + 16384 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 62189) ^ k) hexp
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
    rw [p_2]
    rw [p_4]
    rw [p_16]
    rw [p_32]
    rw [p_64]
    rw [p_256]
    rw [p_2048]
    rw [p_4096]
    rw [p_8192]
    rw [p_16384]
    rw [show (9 : ZMod 62189) * (81 : ZMod 62189) = (729 : ZMod 62189) from zmul_step (by norm_num : (9 * 81) % 62189 = 729)]
    rw [show (729 : ZMod 62189) * (11933 : ZMod 62189) = (54886 : ZMod 62189) from zmul_step (by norm_num : (729 * 11933) % 62189 = 54886)]
    rw [show (54886 : ZMod 62189) * (45868 : ZMod 62189) = (38139 : ZMod 62189) from zmul_step (by norm_num : (54886 * 45868) % 62189 = 38139)]
    rw [show (38139 : ZMod 62189) * (19554 : ZMod 62189) = (61707 : ZMod 62189) from zmul_step (by norm_num : (38139 * 19554) % 62189 = 61707)]
    rw [show (61707 : ZMod 62189) * (32119 : ZMod 62189) = (3703 : ZMod 62189) from zmul_step (by norm_num : (61707 * 32119) % 62189 = 3703)]
    rw [show (3703 : ZMod 62189) * (527 : ZMod 62189) = (23622 : ZMod 62189) from zmul_step (by norm_num : (3703 * 527) % 62189 = 23622)]
    rw [show (23622 : ZMod 62189) * (28973 : ZMod 62189) = (10261 : ZMod 62189) from zmul_step (by norm_num : (23622 * 28973) % 62189 = 10261)]
    rw [show (10261 : ZMod 62189) * (7607 : ZMod 62189) = (8232 : ZMod 62189) from zmul_step (by norm_num : (10261 * 7607) % 62189 = 8232)]
    exact zmul_step (by norm_num : (8232 * 30679) % 62189 = 62188)
  intro h; rw [hval] at h
  change ((62188 : ℕ) : ZMod 62189) = ((1 : ℕ) : ZMod 62189) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_70709 : (3 : ZMod 70709) ^ ((70709 - 1) / 2) ≠ 1 := by
  have : NeZero 70709 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 70709) ^ 2 = (9 : ZMod 70709) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 70709 = 9)
  have p_4 : (3 : ZMod 70709) ^ 4 = (81 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 4 = (3 : ZMod 70709) ^ 2 * (3 : ZMod 70709) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 70709 = 81)
  have p_8 : (3 : ZMod 70709) ^ 8 = (6561 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 8 = (3 : ZMod 70709) ^ 4 * (3 : ZMod 70709) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 70709 = 6561)
  have p_16 : (3 : ZMod 70709) ^ 16 = (55649 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 16 = (3 : ZMod 70709) ^ 8 * (3 : ZMod 70709) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 70709 = 55649)
  have p_32 : (3 : ZMod 70709) ^ 32 = (39837 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 32 = (3 : ZMod 70709) ^ 16 * (3 : ZMod 70709) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (55649 * 55649) % 70709 = 39837)
  have p_64 : (3 : ZMod 70709) ^ 64 = (64482 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 64 = (3 : ZMod 70709) ^ 32 * (3 : ZMod 70709) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (39837 * 39837) % 70709 = 64482)
  have p_128 : (3 : ZMod 70709) ^ 128 = (26997 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 128 = (3 : ZMod 70709) ^ 64 * (3 : ZMod 70709) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (64482 * 64482) % 70709 = 26997)
  have p_256 : (3 : ZMod 70709) ^ 256 = (40346 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 256 = (3 : ZMod 70709) ^ 128 * (3 : ZMod 70709) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (26997 * 26997) % 70709 = 40346)
  have p_512 : (3 : ZMod 70709) ^ 512 = (7827 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 512 = (3 : ZMod 70709) ^ 256 * (3 : ZMod 70709) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (40346 * 40346) % 70709 = 7827)
  have p_1024 : (3 : ZMod 70709) ^ 1024 = (27935 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 1024 = (3 : ZMod 70709) ^ 512 * (3 : ZMod 70709) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (7827 * 7827) % 70709 = 27935)
  have p_2048 : (3 : ZMod 70709) ^ 2048 = (19701 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 2048 = (3 : ZMod 70709) ^ 1024 * (3 : ZMod 70709) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (27935 * 27935) % 70709 = 19701)
  have p_4096 : (3 : ZMod 70709) ^ 4096 = (7700 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 4096 = (3 : ZMod 70709) ^ 2048 * (3 : ZMod 70709) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (19701 * 19701) % 70709 = 7700)
  have p_8192 : (3 : ZMod 70709) ^ 8192 = (35858 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 8192 = (3 : ZMod 70709) ^ 4096 * (3 : ZMod 70709) ^ 4096 := by rw [← pow_add]
    rw [hs, p_4096]
    exact zmul_step (by decide : (7700 * 7700) % 70709 = 35858)
  have p_16384 : (3 : ZMod 70709) ^ 16384 = (23708 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 16384 = (3 : ZMod 70709) ^ 8192 * (3 : ZMod 70709) ^ 8192 := by rw [← pow_add]
    rw [hs, p_8192]
    exact zmul_step (by decide : (35858 * 35858) % 70709 = 23708)
  have p_32768 : (3 : ZMod 70709) ^ 32768 = (3423 : ZMod 70709) := by
    have hs : (3 : ZMod 70709) ^ 32768 = (3 : ZMod 70709) ^ 16384 * (3 : ZMod 70709) ^ 16384 := by rw [← pow_add]
    rw [hs, p_16384]
    exact zmul_step (by decide : (23708 * 23708) % 70709 = 3423)
  have hval : (3 : ZMod 70709) ^ ((70709 - 1) / 2) = (70708 : ZMod 70709) := by
    have hexp : (70709 - 1) / 2 = 2 + 8 + 16 + 512 + 2048 + 32768 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 70709) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_8]
    rw [p_16]
    rw [p_512]
    rw [p_2048]
    rw [p_32768]
    rw [show (9 : ZMod 70709) * (6561 : ZMod 70709) = (59049 : ZMod 70709) from zmul_step (by norm_num : (9 * 6561) % 70709 = 59049)]
    rw [show (59049 : ZMod 70709) * (55649 : ZMod 70709) = (29153 : ZMod 70709) from zmul_step (by norm_num : (59049 * 55649) % 70709 = 29153)]
    rw [show (29153 : ZMod 70709) * (7827 : ZMod 70709) = (2588 : ZMod 70709) from zmul_step (by norm_num : (29153 * 7827) % 70709 = 2588)]
    rw [show (2588 : ZMod 70709) * (19701 : ZMod 70709) = (4999 : ZMod 70709) from zmul_step (by norm_num : (2588 * 19701) % 70709 = 4999)]
    exact zmul_step (by norm_num : (4999 * 3423) % 70709 = 70708)
  intro h; rw [hval] at h
  change ((70708 : ℕ) : ZMod 70709) = ((1 : ℕ) : ZMod 70709) at h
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

private lemma gap_1229_1231 {q : ℕ} (hq : q.Prime) : q ≤ 1229 ∨ 1231 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1231_1237 {q : ℕ} (hq : q.Prime) : q ≤ 1231 ∨ 1237 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1237_1249 {q : ℕ} (hq : q.Prime) : q ≤ 1237 ∨ 1249 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1249_1259 {q : ℕ} (hq : q.Prime) : q ≤ 1249 ∨ 1259 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1259_1277 {q : ℕ} (hq : q.Prime) : q ≤ 1259 ∨ 1277 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1277_1279 {q : ℕ} (hq : q.Prime) : q ≤ 1277 ∨ 1279 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1279_1283 {q : ℕ} (hq : q.Prime) : q ≤ 1279 ∨ 1283 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1283_1289 {q : ℕ} (hq : q.Prime) : q ≤ 1283 ∨ 1289 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1289_1291 {q : ℕ} (hq : q.Prime) : q ≤ 1289 ∨ 1291 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1291_1297 {q : ℕ} (hq : q.Prime) : q ≤ 1291 ∨ 1297 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1297_1301 {q : ℕ} (hq : q.Prime) : q ≤ 1297 ∨ 1301 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1303_1307 {q : ℕ} (hq : q.Prime) : q ≤ 1303 ∨ 1307 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1307_1319 {q : ℕ} (hq : q.Prime) : q ≤ 1307 ∨ 1319 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1319_1321 {q : ℕ} (hq : q.Prime) : q ≤ 1319 ∨ 1321 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1321_1327 {q : ℕ} (hq : q.Prime) : q ≤ 1321 ∨ 1327 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1327_1361 {q : ℕ} (hq : q.Prime) : q ≤ 1327 ∨ 1361 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1361_1367 {q : ℕ} (hq : q.Prime) : q ≤ 1361 ∨ 1367 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1367_1373 {q : ℕ} (hq : q.Prime) : q ≤ 1367 ∨ 1373 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1373_1381 {q : ℕ} (hq : q.Prime) : q ≤ 1373 ∨ 1381 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1381_1399 {q : ℕ} (hq : q.Prime) : q ≤ 1381 ∨ 1399 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1399_1409 {q : ℕ} (hq : q.Prime) : q ≤ 1399 ∨ 1409 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1409_1423 {q : ℕ} (hq : q.Prime) : q ≤ 1409 ∨ 1423 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1423_1427 {q : ℕ} (hq : q.Prime) : q ≤ 1423 ∨ 1427 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1429_1433 {q : ℕ} (hq : q.Prime) : q ≤ 1429 ∨ 1433 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1433_1439 {q : ℕ} (hq : q.Prime) : q ≤ 1433 ∨ 1439 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1439_1447 {q : ℕ} (hq : q.Prime) : q ≤ 1439 ∨ 1447 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1451_1453 {q : ℕ} (hq : q.Prime) : q ≤ 1451 ∨ 1453 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1453_1459 {q : ℕ} (hq : q.Prime) : q ≤ 1453 ∨ 1459 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1459_1471 {q : ℕ} (hq : q.Prime) : q ≤ 1459 ∨ 1471 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1471_1481 {q : ℕ} (hq : q.Prime) : q ≤ 1471 ∨ 1481 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1483_1487 {q : ℕ} (hq : q.Prime) : q ≤ 1483 ∨ 1487 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1489_1493 {q : ℕ} (hq : q.Prime) : q ≤ 1489 ∨ 1493 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1499_1511 {q : ℕ} (hq : q.Prime) : q ≤ 1499 ∨ 1511 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1511_1523 {q : ℕ} (hq : q.Prime) : q ≤ 1511 ∨ 1523 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1523_1531 {q : ℕ} (hq : q.Prime) : q ≤ 1523 ∨ 1531 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1531_1543 {q : ℕ} (hq : q.Prime) : q ≤ 1531 ∨ 1543 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1543_1549 {q : ℕ} (hq : q.Prime) : q ≤ 1543 ∨ 1549 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1549_1553 {q : ℕ} (hq : q.Prime) : q ≤ 1549 ∨ 1553 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1553_1559 {q : ℕ} (hq : q.Prime) : q ≤ 1553 ∨ 1559 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1559_1567 {q : ℕ} (hq : q.Prime) : q ≤ 1559 ∨ 1567 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1567_1571 {q : ℕ} (hq : q.Prime) : q ≤ 1567 ∨ 1571 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1571_1579 {q : ℕ} (hq : q.Prime) : q ≤ 1571 ∨ 1579 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1579_1583 {q : ℕ} (hq : q.Prime) : q ≤ 1579 ∨ 1583 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1583_1597 {q : ℕ} (hq : q.Prime) : q ≤ 1583 ∨ 1597 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1601_1607 {q : ℕ} (hq : q.Prime) : q ≤ 1601 ∨ 1607 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1609_1613 {q : ℕ} (hq : q.Prime) : q ≤ 1609 ∨ 1613 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1613_1619 {q : ℕ} (hq : q.Prime) : q ≤ 1613 ∨ 1619 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1619_1621 {q : ℕ} (hq : q.Prime) : q ≤ 1619 ∨ 1621 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1621_1627 {q : ℕ} (hq : q.Prime) : q ≤ 1621 ∨ 1627 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1627_1637 {q : ℕ} (hq : q.Prime) : q ≤ 1627 ∨ 1637 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1637_1657 {q : ℕ} (hq : q.Prime) : q ≤ 1637 ∨ 1657 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1663_1667 {q : ℕ} (hq : q.Prime) : q ≤ 1663 ∨ 1667 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1669_1693 {q : ℕ} (hq : q.Prime) : q ≤ 1669 ∨ 1693 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1693_1697 {q : ℕ} (hq : q.Prime) : q ≤ 1693 ∨ 1697 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1709_1721 {q : ℕ} (hq : q.Prime) : q ≤ 1709 ∨ 1721 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1733_1741 {q : ℕ} (hq : q.Prime) : q ≤ 1733 ∨ 1741 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1753_1759 {q : ℕ} (hq : q.Prime) : q ≤ 1753 ∨ 1759 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1759_1777 {q : ℕ} (hq : q.Prime) : q ≤ 1759 ∨ 1777 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma primes_953_977 {q : ℕ} (h1 : 953 ≤ q) (h2 : q ≤ 977) (hq : q.Prime) :
    q ∈ ({953, 967, 971, 977} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_955_990 {q : ℕ} (h1 : 955 ≤ q) (h2 : q ≤ 990) (hq : q.Prime) :
    q ∈ ({967, 971, 977, 983} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_991_1025 {q : ℕ} (h1 : 991 ≤ q) (h2 : q ≤ 1025) (hq : q.Prime) :
    q ∈ ({991, 997, 1009, 1013, 1019, 1021} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_955_1025 {q : ℕ} (h1 : 955 ≤ q) (h2 : q ≤ 1025) (hq : q.Prime) :
    q ∈ ({967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021} : Finset ℕ) := by
  by_cases hm : q ≤ 990
  · have h := primes_955_990 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_991_1025 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1026_1061 {q : ℕ} (h1 : 1026 ≤ q) (h2 : q ≤ 1061) (hq : q.Prime) :
    q ∈ ({1031, 1033, 1039, 1049, 1051, 1061} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1062_1096 {q : ℕ} (h1 : 1062 ≤ q) (h2 : q ≤ 1096) (hq : q.Prime) :
    q ∈ ({1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1026_1096 {q : ℕ} (h1 : 1026 ≤ q) (h2 : q ≤ 1096) (hq : q.Prime) :
    q ∈ ({1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  by_cases hm : q ≤ 1061
  · have h := primes_1026_1061 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1062_1096 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_955_1096 {q : ℕ} (h1 : 955 ≤ q) (h2 : q ≤ 1096) (hq : q.Prime) :
    q ∈ ({967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  by_cases hm : q ≤ 1025
  · have h := primes_955_1025 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1026_1096 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1097_1132 {q : ℕ} (h1 : 1097 ≤ q) (h2 : q ≤ 1132) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1133_1167 {q : ℕ} (h1 : 1133 ≤ q) (h2 : q ≤ 1167) (hq : q.Prime) :
    q ∈ ({1151, 1153, 1163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1097_1167 {q : ℕ} (h1 : 1097 ≤ q) (h2 : q ≤ 1167) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163} : Finset ℕ) := by
  by_cases hm : q ≤ 1132
  · have h := primes_1097_1132 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1133_1167 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1168_1202 {q : ℕ} (h1 : 1168 ≤ q) (h2 : q ≤ 1202) (hq : q.Prime) :
    q ∈ ({1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1203_1237 {q : ℕ} (h1 : 1203 ≤ q) (h2 : q ≤ 1237) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1168_1237 {q : ℕ} (h1 : 1168 ≤ q) (h2 : q ≤ 1237) (hq : q.Prime) :
    q ∈ ({1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237} : Finset ℕ) := by
  by_cases hm : q ≤ 1202
  · have h := primes_1168_1202 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1203_1237 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1097_1237 {q : ℕ} (h1 : 1097 ≤ q) (h2 : q ≤ 1237) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237} : Finset ℕ) := by
  by_cases hm : q ≤ 1167
  · have h := primes_1097_1167 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1168_1237 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_955_1237 {q : ℕ} (h1 : 955 ≤ q) (h2 : q ≤ 1237) (hq : q.Prime) :
    q ∈ ({967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237} : Finset ℕ) := by
  by_cases hm : q ≤ 1096
  · have h := primes_955_1096 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1097_1237 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_969_1001 {q : ℕ} (h1 : 969 ≤ q) (h2 : q ≤ 1001) (hq : q.Prime) :
    q ∈ ({971, 977, 983, 991, 997} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1002_1034 {q : ℕ} (h1 : 1002 ≤ q) (h2 : q ≤ 1034) (hq : q.Prime) :
    q ∈ ({1009, 1013, 1019, 1021, 1031, 1033} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_969_1034 {q : ℕ} (h1 : 969 ≤ q) (h2 : q ≤ 1034) (hq : q.Prime) :
    q ∈ ({971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033} : Finset ℕ) := by
  by_cases hm : q ≤ 1001
  · have h := primes_969_1001 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1002_1034 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1035_1067 {q : ℕ} (h1 : 1035 ≤ q) (h2 : q ≤ 1067) (hq : q.Prime) :
    q ∈ ({1039, 1049, 1051, 1061, 1063} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1068_1100 {q : ℕ} (h1 : 1068 ≤ q) (h2 : q ≤ 1100) (hq : q.Prime) :
    q ∈ ({1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1035_1100 {q : ℕ} (h1 : 1035 ≤ q) (h2 : q ≤ 1100) (hq : q.Prime) :
    q ∈ ({1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 1067
  · have h := primes_1035_1067 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1068_1100 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_969_1100 {q : ℕ} (h1 : 969 ≤ q) (h2 : q ≤ 1100) (hq : q.Prime) :
    q ∈ ({971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 1034
  · have h := primes_969_1034 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1035_1100 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1101_1133 {q : ℕ} (h1 : 1101 ≤ q) (h2 : q ≤ 1133) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1134_1166 {q : ℕ} (h1 : 1134 ≤ q) (h2 : q ≤ 1166) (hq : q.Prime) :
    q ∈ ({1151, 1153, 1163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1101_1166 {q : ℕ} (h1 : 1101 ≤ q) (h2 : q ≤ 1166) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163} : Finset ℕ) := by
  by_cases hm : q ≤ 1133
  · have h := primes_1101_1133 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1134_1166 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1167_1199 {q : ℕ} (h1 : 1167 ≤ q) (h2 : q ≤ 1199) (hq : q.Prime) :
    q ∈ ({1171, 1181, 1187, 1193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1200_1231 {q : ℕ} (h1 : 1200 ≤ q) (h2 : q ≤ 1231) (hq : q.Prime) :
    q ∈ ({1201, 1213, 1217, 1223, 1229, 1231} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1167_1231 {q : ℕ} (h1 : 1167 ≤ q) (h2 : q ≤ 1231) (hq : q.Prime) :
    q ∈ ({1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231} : Finset ℕ) := by
  by_cases hm : q ≤ 1199
  · have h := primes_1167_1199 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1200_1231 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1101_1231 {q : ℕ} (h1 : 1101 ≤ q) (h2 : q ≤ 1231) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231} : Finset ℕ) := by
  by_cases hm : q ≤ 1166
  · have h := primes_1101_1166 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1167_1231 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_969_1231 {q : ℕ} (h1 : 969 ≤ q) (h2 : q ≤ 1231) (hq : q.Prime) :
    q ∈ ({971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231} : Finset ℕ) := by
  by_cases hm : q ≤ 1100
  · have h := primes_969_1100 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1101_1231 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_973_1005 {q : ℕ} (h1 : 973 ≤ q) (h2 : q ≤ 1005) (hq : q.Prime) :
    q ∈ ({977, 983, 991, 997} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1006_1037 {q : ℕ} (h1 : 1006 ≤ q) (h2 : q ≤ 1037) (hq : q.Prime) :
    q ∈ ({1009, 1013, 1019, 1021, 1031, 1033} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_973_1037 {q : ℕ} (h1 : 973 ≤ q) (h2 : q ≤ 1037) (hq : q.Prime) :
    q ∈ ({977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033} : Finset ℕ) := by
  by_cases hm : q ≤ 1005
  · have h := primes_973_1005 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1006_1037 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1038_1070 {q : ℕ} (h1 : 1038 ≤ q) (h2 : q ≤ 1070) (hq : q.Prime) :
    q ∈ ({1039, 1049, 1051, 1061, 1063, 1069} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1071_1102 {q : ℕ} (h1 : 1071 ≤ q) (h2 : q ≤ 1102) (hq : q.Prime) :
    q ∈ ({1087, 1091, 1093, 1097} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1038_1102 {q : ℕ} (h1 : 1038 ≤ q) (h2 : q ≤ 1102) (hq : q.Prime) :
    q ∈ ({1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 1070
  · have h := primes_1038_1070 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1071_1102 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_973_1102 {q : ℕ} (h1 : 973 ≤ q) (h2 : q ≤ 1102) (hq : q.Prime) :
    q ∈ ({977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 1037
  · have h := primes_973_1037 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1038_1102 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1103_1135 {q : ℕ} (h1 : 1103 ≤ q) (h2 : q ≤ 1135) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1136_1167 {q : ℕ} (h1 : 1136 ≤ q) (h2 : q ≤ 1167) (hq : q.Prime) :
    q ∈ ({1151, 1153, 1163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1103_1167 {q : ℕ} (h1 : 1103 ≤ q) (h2 : q ≤ 1167) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163} : Finset ℕ) := by
  by_cases hm : q ≤ 1135
  · have h := primes_1103_1135 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1136_1167 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1168_1199 {q : ℕ} (h1 : 1168 ≤ q) (h2 : q ≤ 1199) (hq : q.Prime) :
    q ∈ ({1171, 1181, 1187, 1193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1168_1231 {q : ℕ} (h1 : 1168 ≤ q) (h2 : q ≤ 1231) (hq : q.Prime) :
    q ∈ ({1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231} : Finset ℕ) := by
  by_cases hm : q ≤ 1199
  · have h := primes_1168_1199 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1200_1231 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1103_1231 {q : ℕ} (h1 : 1103 ≤ q) (h2 : q ≤ 1231) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231} : Finset ℕ) := by
  by_cases hm : q ≤ 1167
  · have h := primes_1103_1167 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1168_1231 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_973_1231 {q : ℕ} (h1 : 973 ≤ q) (h2 : q ≤ 1231) (hq : q.Prime) :
    q ∈ ({977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231} : Finset ℕ) := by
  by_cases hm : q ≤ 1102
  · have h := primes_973_1102 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1103_1231 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_979_1010 {q : ℕ} (h1 : 979 ≤ q) (h2 : q ≤ 1010) (hq : q.Prime) :
    q ∈ ({983, 991, 997, 1009} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1011_1041 {q : ℕ} (h1 : 1011 ≤ q) (h2 : q ≤ 1041) (hq : q.Prime) :
    q ∈ ({1013, 1019, 1021, 1031, 1033, 1039} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_979_1041 {q : ℕ} (h1 : 979 ≤ q) (h2 : q ≤ 1041) (hq : q.Prime) :
    q ∈ ({983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039} : Finset ℕ) := by
  by_cases hm : q ≤ 1010
  · have h := primes_979_1010 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1011_1041 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1042_1073 {q : ℕ} (h1 : 1042 ≤ q) (h2 : q ≤ 1073) (hq : q.Prime) :
    q ∈ ({1049, 1051, 1061, 1063, 1069} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1074_1104 {q : ℕ} (h1 : 1074 ≤ q) (h2 : q ≤ 1104) (hq : q.Prime) :
    q ∈ ({1087, 1091, 1093, 1097, 1103} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1042_1104 {q : ℕ} (h1 : 1042 ≤ q) (h2 : q ≤ 1104) (hq : q.Prime) :
    q ∈ ({1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103} : Finset ℕ) := by
  by_cases hm : q ≤ 1073
  · have h := primes_1042_1073 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1074_1104 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_979_1104 {q : ℕ} (h1 : 979 ≤ q) (h2 : q ≤ 1104) (hq : q.Prime) :
    q ∈ ({983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103} : Finset ℕ) := by
  by_cases hm : q ≤ 1041
  · have h := primes_979_1041 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1042_1104 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1105_1136 {q : ℕ} (h1 : 1105 ≤ q) (h2 : q ≤ 1136) (hq : q.Prime) :
    q ∈ ({1109, 1117, 1123, 1129} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1137_1167 {q : ℕ} (h1 : 1137 ≤ q) (h2 : q ≤ 1167) (hq : q.Prime) :
    q ∈ ({1151, 1153, 1163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1105_1167 {q : ℕ} (h1 : 1105 ≤ q) (h2 : q ≤ 1167) (hq : q.Prime) :
    q ∈ ({1109, 1117, 1123, 1129, 1151, 1153, 1163} : Finset ℕ) := by
  by_cases hm : q ≤ 1136
  · have h := primes_1105_1136 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1137_1167 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1168_1198 {q : ℕ} (h1 : 1168 ≤ q) (h2 : q ≤ 1198) (hq : q.Prime) :
    q ∈ ({1171, 1181, 1187, 1193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1199_1229 {q : ℕ} (h1 : 1199 ≤ q) (h2 : q ≤ 1229) (hq : q.Prime) :
    q ∈ ({1201, 1213, 1217, 1223, 1229} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_1168_1229 {q : ℕ} (h1 : 1168 ≤ q) (h2 : q ≤ 1229) (hq : q.Prime) :
    q ∈ ({1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229} : Finset ℕ) := by
  by_cases hm : q ≤ 1198
  · have h := primes_1168_1198 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1199_1229 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_1105_1229 {q : ℕ} (h1 : 1105 ≤ q) (h2 : q ≤ 1229) (hq : q.Prime) :
    q ∈ ({1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229} : Finset ℕ) := by
  by_cases hm : q ≤ 1167
  · have h := primes_1105_1167 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1168_1229 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_979_1229 {q : ℕ} (h1 : 979 ≤ q) (h2 : q ≤ 1229) (hq : q.Prime) :
    q ∈ ({983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229} : Finset ℕ) := by
  by_cases hm : q ≤ 1104
  · have h := primes_979_1104 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_1105_1229 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private abbrev HBads (m : ℕ) : Prop :=
  ¬ 3 ∣ sigma 1 (m ^ 2) ∧ ¬ 5 ∣ sigma 1 (m ^ 2) ∧ ¬ 7 ∣ sigma 1 (m ^ 2) ∧ ¬ 17 ∣ sigma 1 (m ^ 2) ∧ ¬ 19 ∣ sigma 1 (m ^ 2) ∧ ¬ 29 ∣ sigma 1 (m ^ 2) ∧ ¬ 31 ∣ sigma 1 (m ^ 2) ∧ ¬ 41 ∣ sigma 1 (m ^ 2) ∧ ¬ 43 ∣ sigma 1 (m ^ 2) ∧ ¬ 53 ∣ sigma 1 (m ^ 2) ∧ ¬ 67 ∣ sigma 1 (m ^ 2)

private lemma lo_953_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 953 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    561785803066198028717311078009768861 * 953 ^ (2 * m.factorization 953) ≤ 561196311142728775801553144034942241 * sigma 1 (953 ^ (2 * m.factorization 953)) := by
  have he1 : 1 ≤ m.factorization 953 := ((by norm_num : Nat.Prime 953).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 953 := by
    by_contra hlt
    have heqk : m.factorization 953 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 5023 ∣ sigma 1 (953 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 953), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5023 (by norm_num) (by norm_num) euler_bad_5023 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 953 := by
    by_contra hlt
    have heqk : m.factorization 953 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (953 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 953), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 953 := by
    by_contra hlt
    have heqk : m.factorization 953 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (953 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 953), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 953 := by
    by_contra hlt
    have heqk : m.factorization 953 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 5023 ∣ sigma 1 (953 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 953), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5023 (by norm_num) (by norm_num) euler_bad_5023 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 953 := by
    by_contra hlt
    have heqk : m.factorization 953 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (953 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 953), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 953) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_967_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 967 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    875296605041 * 967 ^ (2 * m.factorization 967) ≤ 874391437921 * sigma 1 (967 ^ (2 * m.factorization 967)) := by
  have hsq : 967 ^ 2 ∣ m := hm3 967 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 967 := ((by norm_num : Nat.Prime 967).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 967) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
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

private lemma lo_997_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 997 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    983120539989861547 * 997 ^ (2 * m.factorization 997) ≤ 982134461213542729 * sigma 1 (997 ^ (2 * m.factorization 997)) := by
  have hsq : 997 ^ 2 ∣ m := hm3 997 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 997 := ((by norm_num : Nat.Prime 997).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 997 := by
    by_contra hlt
    have heqk : m.factorization 997 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 2141 ∣ sigma 1 (997 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 997), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 2141 (by norm_num) (by norm_num) euler_bad_2141 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 997) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1009_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1009 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1037517185381 * 1009 ^ (2 * m.factorization 1009) ≤ 1036488922561 * sigma 1 (1009 ^ (2 * m.factorization 1009)) := by
  have hsq : 1009 ^ 2 ∣ m := hm3 1009 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1009 := ((by norm_num : Nat.Prime 1009).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1009) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1013_8 {m : ℕ} (hm0 : m ≠ 0) (hd : 1013 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1230778946361755192905025912879504395597723706161 * 1013 ^ (2 * m.factorization 1013) ≤ 1229563962209374388173629046233029070429315291841 * sigma 1 (1013 ^ (2 * m.factorization 1013)) := by
  have he1 : 1 ≤ m.factorization 1013 := ((by norm_num : Nat.Prime 1013).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 1013 := by
    by_contra hlt
    have heqk : m.factorization 1013 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 14071 ∣ sigma 1 (1013 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1013), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 14071 (by norm_num) (by norm_num) euler_bad_14071 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1013 := by
    by_contra hlt
    have heqk : m.factorization 1013 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 6221 ∣ sigma 1 (1013 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1013), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 6221 (by norm_num) (by norm_num) euler_bad_6221 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1013 := by
    by_contra hlt
    have heqk : m.factorization 1013 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 113 ∣ sigma 1 (1013 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1013), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 113 (by norm_num) (by norm_num) euler_bad_113 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1013 := by
    by_contra hlt
    have heqk : m.factorization 1013 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (1013 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1013), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1013 := by
    by_contra hlt
    have heqk : m.factorization 1013 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 199 ∣ sigma 1 (1013 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1013), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 199 (by norm_num) (by norm_num) euler_bad_199 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 1013 := by
    by_contra hlt
    have heqk : m.factorization 1013 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 79 ∣ sigma 1 (1013 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1013), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 1013 := by
    by_contra hlt
    have heqk : m.factorization 1013 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 6221 ∣ sigma 1 (1013 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1013), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 6221 (by norm_num) (by norm_num) euler_bad_6221 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1013) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1019_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1019 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1120653908215416541 * 1019 ^ (2 * m.factorization 1019) ≤ 1119554149718639881 * sigma 1 (1019 ^ (2 * m.factorization 1019)) := by
  have hsq : 1019 ^ 2 ∣ m := hm7 1019 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1019 := ((by norm_num : Nat.Prime 1019).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1019 := by
    by_contra hlt
    have heqk : m.factorization 1019 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 1301 ∣ sigma 1 (1019 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1019), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 1301 (by norm_num) (by norm_num) euler_bad_1301 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1019) he3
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

private lemma lo_1031_8 {m : ℕ} (hm0 : m ≠ 0) (hd : 1031 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1631398599388399165600860529927958530094156892097 * 1031 ^ (2 * m.factorization 1031) ≤ 1629816253511203822084273856281083691558663044481 * sigma 1 (1031 ^ (2 * m.factorization 1031)) := by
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
  have he6 : 6 ≤ m.factorization 1031 := by
    by_contra hlt
    have heqk : m.factorization 1031 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 12343 ∣ sigma 1 (1031 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 12343 (by norm_num) (by norm_num) euler_bad_12343 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 1031 := by
    by_contra hlt
    have heqk : m.factorization 1031 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 53 ∣ sigma 1 (1031 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 1031 := by
    by_contra hlt
    have heqk : m.factorization 1031 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 5 ∣ sigma 1 (1031 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1031) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1033_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1033 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1139782304981 * 1033 ^ (2 * m.factorization 1033) ≤ 1138678933921 * sigma 1 (1033 ^ (2 * m.factorization 1033)) := by
  have hsq : 1033 ^ 2 ∣ m := hm3 1033 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1033 := ((by norm_num : Nat.Prime 1033).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1033) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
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

private lemma lo_1063_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1063 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1444136799817230793 * 1063 ^ (2 * m.factorization 1063) ≤ 1442778251557760209 * sigma 1 (1063 ^ (2 * m.factorization 1063)) := by
  have hsq : 1063 ^ 2 ∣ m := hm3 1063 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1063 := ((by norm_num : Nat.Prime 1063).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1063 := by
    by_contra hlt
    have heqk : m.factorization 1063 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 1291 ∣ sigma 1 (1063 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1063), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 1291 (by norm_num) (by norm_num) euler_bad_1291 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1063) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1069_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1069 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1307125458461 * 1069 ^ (2 * m.factorization 1069) ≤ 1305902703121 * sigma 1 (1069 ^ (2 * m.factorization 1069)) := by
  have hsq : 1069 ^ 2 ∣ m := hm3 1069 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1069 := ((by norm_num : Nat.Prime 1069).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1069) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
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

private lemma lo_1091_1 {m : ℕ} (hm0 : m ≠ 0) (hd : 1091 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1191373 * 1091 ^ (2 * m.factorization 1091) ≤ 1190281 * sigma 1 (1091 ^ (2 * m.factorization 1091)) := by
  have he1 : 1 ≤ m.factorization 1091 := ((by norm_num : Nat.Prime 1091).dvd_iff_one_le_factorization hm0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1091) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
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

private lemma lo_1097_1 {m : ℕ} (hm0 : m ≠ 0) (hd : 1097 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1204507 * 1097 ^ (2 * m.factorization 1097) ≤ 1203409 * sigma 1 (1097 ^ (2 * m.factorization 1097)) := by
  have he1 : 1 ≤ m.factorization 1097 := ((by norm_num : Nat.Prime 1097).dvd_iff_one_le_factorization hm0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1097) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1103_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 1103 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    2667774041177070031643190229873 * 1103 ^ (2 * m.factorization 1103) ≤ 2665355388374552289094103022049 * sigma 1 (1103 ^ (2 * m.factorization 1103)) := by
  have hsq : 1103 ^ 2 ∣ m := hm7 1103 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1103 := ((by norm_num : Nat.Prime 1103).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1103 := by
    by_contra hlt
    have heqk : m.factorization 1103 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1103 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1103), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1103 := by
    by_contra hlt
    have heqk : m.factorization 1103 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 547 ∣ sigma 1 (1103 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1103), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 547 (by norm_num) (by norm_num) euler_bad_547 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1103 := by
    by_contra hlt
    have heqk : m.factorization 1103 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (1103 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1103), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1103) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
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

private lemma lo_1129_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1129 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1626150024341 * 1129 ^ (2 * m.factorization 1129) ≤ 1624709678881 * sigma 1 (1129 ^ (2 * m.factorization 1129)) := by
  have hsq : 1129 ^ 2 ∣ m := hm3 1129 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1129 := ((by norm_num : Nat.Prime 1129).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1129) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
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

private lemma lo_1153_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1153 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1768862428421 * 1153 ^ (2 * m.factorization 1153) ≤ 1767328289281 * sigma 1 (1153 ^ (2 * m.factorization 1153)) := by
  have hsq : 1153 ^ 2 ∣ m := hm3 1153 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1153 := ((by norm_num : Nat.Prime 1153).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1153) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1163_1 {m : ℕ} (hm0 : m ≠ 0) (hd : 1163 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1353733 * 1163 ^ (2 * m.factorization 1163) ≤ 1352569 * sigma 1 (1163 ^ (2 * m.factorization 1163)) := by
  have he1 : 1 ≤ m.factorization 1163 := ((by norm_num : Nat.Prime 1163).dvd_iff_one_le_factorization hm0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1163) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1171_8 {m : ℕ} (hm0 : m ≠ 0) (hd : 1171 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    12510692637530341436612532153409734850423460631137 * 1171 ^ (2 * m.factorization 1171) ≤ 12500008869266011512243093611861135589236079366721 * sigma 1 (1171 ^ (2 * m.factorization 1171)) := by
  have hsq : 1171 ^ 2 ∣ m := hm3 1171 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1171 := ((by norm_num : Nat.Prime 1171).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1171 := by
    by_contra hlt
    have heqk : m.factorization 1171 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1171 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1171), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1171 := by
    by_contra hlt
    have heqk : m.factorization 1171 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 62189 ∣ sigma 1 (1171 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1171), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 62189 (by norm_num) (by norm_num) euler_bad_62189 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1171 := by
    by_contra hlt
    have heqk : m.factorization 1171 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1171 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1171), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1171 := by
    by_contra hlt
    have heqk : m.factorization 1171 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 70709 ∣ sigma 1 (1171 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1171), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 70709 (by norm_num) (by norm_num) euler_bad_70709 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 1171 := by
    by_contra hlt
    have heqk : m.factorization 1171 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 79 ∣ sigma 1 (1171 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1171), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 1171 := by
    by_contra hlt
    have heqk : m.factorization 1171 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 3 ∣ sigma 1 (1171 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1171), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1171) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1181_1 {m : ℕ} (hm0 : m ≠ 0) (hd : 1181 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1395943 * 1181 ^ (2 * m.factorization 1181) ≤ 1394761 * sigma 1 (1181 ^ (2 * m.factorization 1181)) := by
  have he1 : 1 ≤ m.factorization 1181 := ((by norm_num : Nat.Prime 1181).dvd_iff_one_le_factorization hm0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1181) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1187_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1187 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1986867499321 * 1187 ^ (2 * m.factorization 1187) ≤ 1985193642961 * sigma 1 (1187 ^ (2 * m.factorization 1187)) := by
  have hsq : 1187 ^ 2 ∣ m := hm7 1187 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1187 := ((by norm_num : Nat.Prime 1187).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1187) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1193_1 {m : ℕ} (hm0 : m ≠ 0) (hd : 1193 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1424443 * 1193 ^ (2 * m.factorization 1193) ≤ 1423249 * sigma 1 (1193 ^ (2 * m.factorization 1193)) := by
  have he1 : 1 ≤ m.factorization 1193 := ((by norm_num : Nat.Prime 1193).dvd_iff_one_le_factorization hm0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1193) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1201_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 1201 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    9013175970662553680310771079131933613 * 1201 ^ (2 * m.factorization 1201) ≤ 9005671244625365875414592252255054401 * sigma 1 (1201 ^ (2 * m.factorization 1201)) := by
  have hsq : 1201 ^ 2 ∣ m := hm3 1201 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1201 := ((by norm_num : Nat.Prime 1201).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1201 := by
    by_contra hlt
    have heqk : m.factorization 1201 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1201 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1201), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1201 := by
    by_contra hlt
    have heqk : m.factorization 1201 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29429 ∣ sigma 1 (1201 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1201), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29429 (by norm_num) (by norm_num) euler_bad_29429 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1201 := by
    by_contra hlt
    have heqk : m.factorization 1201 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1201 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1201), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1201 := by
    by_contra hlt
    have heqk : m.factorization 1201 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (1201 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1201), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1201) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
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

private lemma lo_1217_1 {m : ℕ} (hm0 : m ≠ 0) (hd : 1217 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    1482307 * 1217 ^ (2 * m.factorization 1217) ≤ 1481089 * sigma 1 (1217 ^ (2 * m.factorization 1217)) := by
  have he1 : 1 ≤ m.factorization 1217 := ((by norm_num : Nat.Prime 1217).dvd_iff_one_le_factorization hm0).mp hd
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1217) he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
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

private lemma lo_1229_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 1229 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    3448774616620351411 * 1229 ^ (2 * m.factorization 1229) ≤ 3445968453384696121 * sigma 1 (1229 ^ (2 * m.factorization 1229)) := by
  have hsq : 1229 ^ 2 ∣ m := hm7 1229 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1229 := ((by norm_num : Nat.Prime 1229).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1229 := by
    by_contra hlt
    have heqk : m.factorization 1229 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5741 ∣ sigma 1 (1229 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1229), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5741 (by norm_num) (by norm_num) euler_bad_5741 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1229) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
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

private lemma lo_1237_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 1237 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    2343311519021 * 1237 ^ (2 * m.factorization 1237) ≤ 2341417168561 * sigma 1 (1237 ^ (2 * m.factorization 1237)) := by
  have hsq : 1237 ^ 2 ∣ m := hm3 1237 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1237 := ((by norm_num : Nat.Prime 1237).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1237) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma elim_29_977 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h23 : 977 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h841d : 841 ∣ m) (h2d : 977 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 977, p3, p4}) : False := by
  have hl1 := lo_29_e2 hm0 h841d
  have hl2 := lo_977_5 hm0 h2d hm3 hm7 heq hs_e hbads
  by_cases h3_cut : 1231 ≤ p3
  · have h4_cut : 1237 ≤ p4 := (gap_1231_1237 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 979 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1229 := (gap_1229_1231 hp3).resolve_right h3_cut
    have hp3_list := primes_979_1229 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_983_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1637 1657 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1637_1657 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_991_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1621 1627 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1621_1627 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_997_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1609 1613 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1609_1613 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1009_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1579 1583 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1579_1583 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1013_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1567 1571 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1567_1571 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1019_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1553 1559 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1553_1559 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1021_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1549 1553 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1549_1553 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1031_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1523 1531 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1523_1531 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1033_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1523 1531 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1523_1531 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1039_5 hm0 h3d hm3 hm7 heq hs_e hbads
      by_cases h29e : m.factorization 29 = 2
      · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
        obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
        obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
        exact close_mono4_u 1499 1511 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by norm_num) (by norm_num)
          hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_1499_1511 hp4) (by norm_num) (by norm_num)
      · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
        exact close_mono4 1511 1523 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1_5 hl2 hl3 (gap_1511_1523 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1049_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1489 1493 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1489_1493 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1051_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1483 1487 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1483_1487 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1061_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1459 1471 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1459_1471 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1063_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1459 1471 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1459_1471 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1069_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1451 1453 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1451_1453 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1087_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1409 1423 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1409_1423 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1091_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1409 1423 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1409_1423 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1093_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1409 1423 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1409_1423 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1097_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1399 1409 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1399_1409 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1103_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1381 1399 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1381_1399 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1109_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1381 1399 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1381_1399 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1117_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1367 1373 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1367_1373 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1123_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1361 1367 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1361_1367 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1129_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1327 1361 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1327_1361 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1151_6 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1321 1327 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1321_1327 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1153_2 hm0 h3d hm3 hm7 heq hs_e hbads
      by_cases h29e : m.factorization 29 = 2
      · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
        obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
        obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
        exact close_mono4_u 1319 1321 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by norm_num) (by norm_num)
          hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_1319_1321 hp4) (by norm_num) (by norm_num)
      · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
        exact close_mono4 1321 1327 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1_5 hl2 hl3 (gap_1321_1327 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1163_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1307 1319 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1307_1319 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1171_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1297 1301 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1297_1301 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1181_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1283 1289 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1283_1289 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1187_2 hm0 h3d hm3 hm7 heq hs_e hbads
      by_cases h29e : m.factorization 29 = 2
      · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
        obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
        obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
        exact close_mono4_u 1277 1279 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by norm_num) (by norm_num)
          hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_1277_1279 hp4) (by norm_num) (by norm_num)
      · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
        exact close_mono4 1279 1283 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1_5 hl2 hl3 (gap_1279_1283 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1193_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1259 1277 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1259_1277 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1201_6 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1259 1277 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1259_1277 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1213_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1249 1259 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1249_1259 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1217_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1237 1249 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1237_1249 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1223_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1237 1249 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1237_1249 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1229_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1231 1237 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1231_1237 hp4) (by norm_num) (by norm_num)

private lemma elim_29_971 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h23 : 971 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h841d : 841 ∣ m) (h2d : 971 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 971, p3, p4}) : False := by
  have hl1 := lo_29_e2 hm0 h841d
  have hl2 := lo_971_3 hm0 h2d hm3 hm7 heq hs_e hbads
  by_cases h3_cut : 1237 ≤ p3
  · have h4_cut : 1249 ≤ p4 := (gap_1237_1249 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 973 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1231 := (gap_1231_1237 hp3).resolve_right h3_cut
    have hp3_list := primes_973_1231 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_977_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1669 1693 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1669_1693 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_983_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1663 1667 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1663_1667 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_991_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1637 1657 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1637_1657 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_997_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1621 1627 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1621_1627 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1009_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1583 1597 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1583_1597 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1013_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1583 1597 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1583_1597 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1019_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1567 1571 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1567_1571 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1021_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1559 1567 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1559_1567 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1031_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1543 1549 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1543_1549 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1033_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1531 1543 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1531_1543 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1039_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1523 1531 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1523_1531 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1049_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1499 1511 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1499_1511 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1051_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1499 1511 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1499_1511 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1061_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1471 1481 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1471_1481 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1063_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1471 1481 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1471_1481 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1069_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1459 1471 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1459_1471 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1087_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1429 1433 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1429_1433 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1091_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1423 1427 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1423_1427 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1093_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1409 1423 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1409_1423 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1097_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1409 1423 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1409_1423 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1103_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1399 1409 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1399_1409 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1109_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1381 1399 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1381_1399 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1117_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1381 1399 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1381_1399 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1123_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1373 1381 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1373_1381 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1129_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1361 1367 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1361_1367 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1151_6 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1327 1361 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1327_1361 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1153_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1327 1361 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1327_1361 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1163_1 hm0 h3d hm3 hm7 heq hs_e hbads
      by_cases h29e : m.factorization 29 = 2
      · obtain ⟨hl1e, hu1, hu1_le⟩ := exact2_lo_up29 h29e
        obtain ⟨hu2, hu2_le⟩ := up_std hm0 (by norm_num) h2d
        obtain ⟨hu3, hu3_le⟩ := up_std hm0 (by norm_num) h3d
        exact close_mono4_u 1307 1319 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by norm_num) (by norm_num)
          hl1e hl2 hl3 hu1 hu2 hu3 hu1_le hu2_le hu3_le (gap_1307_1319 hp4) (by norm_num) (by norm_num)
      · have hl1_5 := lo_29_min3_5 hm0 h841d h29e hbads.2.2.1 hbads.2.2.2.2.2.2.2.2.2.2
        exact close_mono4 1319 1321 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1_5 hl2 hl3 (gap_1319_1321 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1171_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1307 1319 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1307_1319 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1181_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1291 1297 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1291_1297 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1187_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1289 1291 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1289_1291 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1193_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1279 1283 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1279_1283 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1201_6 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1259 1277 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1259_1277 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1213_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1259 1277 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1259_1277 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1217_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1249 1259 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1249_1259 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1223_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1249 1259 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1249_1259 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1229_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1237 1249 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1237_1249 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1231_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1237 1249 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1237_1249 hp4) (by norm_num) (by norm_num)

private lemma elim_29_967 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h23 : 967 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h841d : 841 ∣ m) (h2d : 967 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 967, p3, p4}) : False := by
  have hl1 := lo_29_e2 hm0 h841d
  have hl2 := lo_967_2 hm0 h2d hm3 hm7 heq hs_e hbads
  by_cases h3_cut : 1237 ≤ p3
  · have h4_cut : 1249 ≤ p4 := (gap_1237_1249 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 969 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1231 := (gap_1231_1237 hp3).resolve_right h3_cut
    have hp3_list := primes_969_1231 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_971_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1709 1721 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1709_1721 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_977_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1693 1697 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1693_1697 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_983_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1669 1693 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1669_1693 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_991_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1637 1657 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1637_1657 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_997_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1637 1657 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1637_1657 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1009_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1601 1607 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1601_1607 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1013_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1583 1597 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1583_1597 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1019_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1579 1583 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1579_1583 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1021_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1571 1579 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1571_1579 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1031_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1553 1559 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1553_1559 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1033_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1543 1549 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1543_1549 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1039_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1531 1543 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1531_1543 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1049_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1511 1523 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1511_1523 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1051_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1499 1511 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1499_1511 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1061_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1489 1493 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1489_1493 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1063_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1483 1487 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1483_1487 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1069_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1471 1481 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1471_1481 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1087_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1439 1447 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1439_1447 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1091_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1433 1439 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1433_1439 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1093_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1429 1433 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1429_1433 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1097_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1423 1427 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1423_1427 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1103_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1409 1423 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1409_1423 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1109_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1399 1409 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1399_1409 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1117_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1381 1399 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1381_1399 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1123_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1381 1399 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1381_1399 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1129_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1373 1381 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1373_1381 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1151_6 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1327 1361 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1327_1361 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1153_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1327 1361 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1327_1361 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1163_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1321 1327 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1321_1327 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1171_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1307 1319 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1307_1319 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1181_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1303 1307 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1303_1307 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1187_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1291 1297 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1291_1297 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1193_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1289 1291 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1289_1291 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1201_6 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1279 1283 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1279_1283 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1213_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1259 1277 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1259_1277 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1217_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1259 1277 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1259_1277 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1223_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1249 1259 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1249_1259 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1229_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1249 1259 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1249_1259 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1231_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1237 1249 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1237_1249 hp4) (by norm_num) (by norm_num)

private lemma elim_29_953 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h23 : 953 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h841d : 841 ∣ m) (h2d : 953 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 953, p3, p4}) : False := by
  have hl1 := lo_29_e2 hm0 h841d
  have hl2 := lo_953_6 hm0 h2d hm3 hm7 heq hs_e hbads
  by_cases h3_cut : 1249 ≤ p3
  · have h4_cut : 1259 ≤ p4 := (gap_1249_1259 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 955 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1237 := (gap_1237_1249 hp3).resolve_right h3_cut
    have hp3_list := primes_955_1237 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_967_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1759 1777 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1759_1777 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_971_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1753 1759 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1753_1759 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_977_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1733 1741 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1733_1741 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_983_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1709 1721 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1709_1721 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_991_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1693 1697 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1693_1697 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_997_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1669 1693 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1669_1693 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1009_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1637 1657 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1637_1657 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1013_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1627 1637 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1627_1637 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1019_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1619 1621 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1619_1621 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1021_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1613 1619 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1613_1619 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1031_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1583 1597 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1583_1597 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1033_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1583 1597 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1583_1597 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1039_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1571 1579 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1571_1579 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1049_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1549 1553 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1549_1553 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1051_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1543 1549 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1543_1549 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1061_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1523 1531 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1523_1531 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1063_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1511 1523 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1511_1523 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1069_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1499 1511 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1499_1511 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1087_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1471 1481 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1471_1481 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1091_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1459 1471 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1459_1471 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1093_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1459 1471 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1459_1471 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1097_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1453 1459 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1453_1459 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1103_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1439 1447 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1439_1447 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1109_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1433 1439 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1433_1439 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1117_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1409 1423 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1409_1423 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1123_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1409 1423 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1409_1423 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1129_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1399 1409 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1399_1409 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1151_6 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1367 1373 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1367_1373 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1153_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1367 1373 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1367_1373 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1163_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1327 1361 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1327_1361 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1171_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1327 1361 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1327_1361 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1181_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1327 1361 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1327_1361 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1187_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1321 1327 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1321_1327 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1193_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1307 1319 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1307_1319 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1201_6 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1303 1307 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1303_1307 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1213_5 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1291 1297 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1291_1297 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1217_1 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1283 1289 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1283_1289 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1223_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1279 1283 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1279_1283 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1229_3 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1259 1277 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1259_1277 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1231_8 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1259 1277 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1259_1277 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_1237_2 hm0 h3d hm3 hm7 heq hs_e hbads
      exact close_mono4 1259 1277 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1259_1277 hp4) (by norm_num) (by norm_num)

/-- Subcase `787 ≤ p2 ≤ 839` in `p1 = 29`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 787 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 839) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `853 ≤ p2 ≤ 907` in `p1 = 29`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 853 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 907) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `911 ≤ p2 ≤ 947` in `p1 = 29`. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    29 ∣ m → 841 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 911 ≤ q) →
    (∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 947) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 m hodd hc4 h29d h841d hge787 hq_977 hm3 hm7 hs_e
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
    rcases hge787 p1 hp1 h1d with h | h
    · exact h
    · exfalso; linarith only [hle, h]
  subst hp1_eq
  have hp2_787 : 787 ≤ p2 := (hge787 p2 hp2 h2d).resolve_left (ne_of_gt h12)
  have hp2_977 : p2 ≤ 977 := by
    obtain ⟨q, hqp, hqd, hq29, hq977⟩ := hq_977
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · exact absurd rfl hq29
    · exact hq977
    · linarith only [h23, hq977]
    · linarith only [h23, h34, hq977]
  have hge_band : ∀ lo : ℕ, lo ≤ p2 → ∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ lo ≤ q := by
    intro lo hlo q hqp hqd
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hlo
    · exact Or.inr (by linarith only [hlo, h23])
    · exact Or.inr (by linarith only [hlo, h23, h34])
  by_cases h839 : p2 ≤ 839
  · exact h1 m hodd hc4 h29d h841d hge787 ⟨p2, hp2, h2d, ne_of_gt h12, h839⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · have hp2_853 : 853 ≤ p2 := by
      have h841 : 841 ≤ p2 := odd_ge_of_gt (Nat.lt_of_not_ge h839) (by decide) hp2_o
      by_contra hlt; push Not at hlt
      interval_cases p2 <;> first | exact absurd hp2_o (by decide) | exact absurd hp2 (by norm_num)
    by_cases h907 : p2 ≤ 907
    · exact h2 m hodd hc4 h29d h841d (hge_band 853 hp2_853) ⟨p2, hp2, h2d, ne_of_gt h12, h907⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
    · have hp2_911 : 911 ≤ p2 := by
        have h909 : 909 ≤ p2 := odd_ge_of_gt (Nat.lt_of_not_ge h907) (by decide) hp2_o
        by_contra hlt; push Not at hlt
        interval_cases p2 <;> exact absurd hp2 (by norm_num)
      by_cases h947 : p2 ≤ 947
      · exact h3 m hodd hc4 h29d h841d (hge_band 911 hp2_911) ⟨p2, hp2, h2d, ne_of_gt h12, h947⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · have hp2_953 : 953 ≤ p2 := by
          have h949 : 949 ≤ p2 := odd_ge_of_gt (Nat.lt_of_not_ge h947) (by decide) hp2_o
          by_contra hlt; push Not at hlt
          interval_cases p2 <;> first | exact absurd hp2_o (by decide) | exact absurd hp2 (by norm_num)
        have hp2_list := primes_953_977 hp2_953 hp2_977 hp2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
        have hbads : HBads m := ⟨hs3, hs5, hs7, hs17, hs19, hs29, hs31, hs41, hs43, hs53, hs67⟩
        rcases hp2_list with rfl | rfl | rfl | rfl
        · exact elim_29_953 hm0 hm3 hm7 heq hs_e hbads h23 h34 hp3 hp4 hp3_o hp4_o h1d h841d h2d h3d hpf
        · exact elim_29_967 hm0 hm3 hm7 heq hs_e hbads h23 h34 hp3 hp4 hp3_o hp4_o h1d h841d h2d h3d hpf
        · exact elim_29_971 hm0 hm3 hm7 heq hs_e hbads h23 h34 hp3 hp4 hp3_o hp4_o h1d h841d h2d h3d hpf
        · exact elim_29_977 hm0 hm3 hm7 heq hs_e hbads h23 h34 hp3 hp4 hp3_o hp4_o h1d h841d h2d h3d hpf

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
