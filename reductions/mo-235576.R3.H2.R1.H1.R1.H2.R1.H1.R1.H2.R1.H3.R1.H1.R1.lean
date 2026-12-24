import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Eliminating `p1 ∈ {131, 137, 139}` in `ω(m) = 6, 3 || b` and splitting `[29, 127]`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1`:
1. Completely eliminates `p1 ∈ {137, 139}`.
2. Splits `29 ≤ p1 ≤ 131` into `H1` (`29 ≤ p1 ≤ 59`), `H2` (`61 ≤ p1 ≤ 97`), and `H3` (`101 ≤ p1 ≤ 131`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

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

private lemma factor_m6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 *
      p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
    have hn5 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45; have h16 := h15.trans h56
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h26 := h25.trans h56
  have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _))
      (hcop hp1 hp6 h16 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _))
      (hcop hp2 hp6 h26 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)) (hcop hp3 hp6 h36 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4))
      (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 h46 _ _)
  have c5 : Nat.Coprime (p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
    hcop hp5 hp6 h56 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

private lemma omega6_decompose {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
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
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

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

private lemma elim_upper_m6 {m p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hq1 : 1 < q1) (hq2 : 1 < q2) (hq3 : 1 < q3) (hq4 : 1 < q4) (hq5 : 1 < q5) (hq6 : 1 < q6)
    (hle1 : q1 ≤ p1) (hle2 : q2 ≤ p2) (hle3 : q3 ≤ p3) (hle4 : q4 ≤ p4) (hle5 : q5 ≤ p5) (hle6 : q6 ≤ p6)
    (hrat : 26 * (q1 * q2 * q3 * q4 * q5 * q6) <
      27 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he1 := hm_ge hp1 (by rw [hpf]; simp)
  have he2 := hm_ge hp2 (by rw [hpf]; simp)
  have he3 := hm_ge hp3 (by rw [hpf]; simp)
  have he4 := hm_ge hp4 (by rw [hpf]; simp)
  have he5 := hm_ge hp5 (by rw [hpf]; simp)
  have he6 := hm_ge hp6 (by rw [hpf]; simp)
  have hu1 := up_mono (e := m.factorization p1) hp1 hq1 hle1
  have hu2 := up_mono (e := m.factorization p2) hp2 hq2 hle2
  have hu3 := up_mono (e := m.factorization p3) hp3 hq3 hle3
  have hu4 := up_mono (e := m.factorization p4) hp4 hq4 hle4
  have hu5 := up_mono (e := m.factorization p5) hp5 hq5 hle5
  have hu6 := up_mono (e := m.factorization p6) hp6 hq6 hle6
  have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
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
  have h6p : q6 - 1 ≤ p6 ^ (2 * m.factorization p6) :=
    le_trans (Nat.sub_le q6 1) (le_trans hle6 (Nat.le_self_pow (by linarith only [he6]) p6))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
      h6p (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private lemma close_mono6 {m p1 p2 p3 p4 p5 p6 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 : ℕ}
    (Nlo Mup : ℕ)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5)
    (hp1_1 : 1 < p1) (hp2_1 : 1 < p2) (hp3_1 : 1 < p3)
    (hp4_1 : 1 < p4) (hp5_1 : 1 < p5) (hM1 : 1 < Mup)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hl5 : n5 * p5 ^ (2 * m.factorization p5) ≤ d5 * sigma 1 (p5 ^ (2 * m.factorization p5)))
    (hsplit : p6 ≤ Nlo ∨ Mup ≤ p6)
    (hr_lo : 27 * (d1 * d2 * d3 * d4 * d5 * Nlo ^ 2) ≤
      26 * (n1 * n2 * n3 * n4 * n5 * (Nlo ^ 2 + Nlo + 1)))
    (hr_up : 26 * (p1 * p2 * p3 * p4 * p5 * Mup) <
      27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (Mup - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he6 : 1 ≤ m.factorization p6 := hm_ge hp6 (by rw [hpf]; simp)
  rcases hsplit with hlo | hup
  · have hl6 := lo_mono hp6 he6 hlo
    have hL := lo_step (lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5) hl6
    rw [← hmsq, ← hs0] at hL
    have hNlo : 0 < Nlo := lt_of_lt_of_le hp6.pos hlo
    exact elim_lower27 (by positivity) heq hm0 hL hr_lo
  · exact elim_upper_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      hp1_1 hp2_1 hp3_1 hp4_1 hp5_1 hM1 le_rfl le_rfl le_rfl le_rfl le_rfl hup hr_up

private lemma close_lo6_N {m p1 p2 p3 p4 p5 p6 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 : ℕ}
    (Nlo : ℕ)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hl5 : n5 * p5 ^ (2 * m.factorization p5) ≤ d5 * sigma 1 (p5 ^ (2 * m.factorization p5)))
    (hlo : p6 ≤ Nlo)
    (hr_lo : 27 * (d1 * d2 * d3 * d4 * d5 * Nlo ^ 2) ≤
      26 * (n1 * n2 * n3 * n4 * n5 * (Nlo ^ 2 + Nlo + 1))) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he6 : 1 ≤ m.factorization p6 := hm_ge hp6 (by rw [hpf]; simp)
  have hl6 := lo_mono hp6 he6 hlo
  have hL := lo_step (lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5) hl6
  rw [← hmsq, ← hs0] at hL
  have hNlo : 0 < Nlo := lt_of_lt_of_le hp6.pos hlo
  exact elim_lower27 (by positivity) heq hm0 hL hr_lo

private lemma up_exact1 {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * a)) ≤ (p ^ 2 + p + 1) * p ^ (2 * a) := by
  subst ha
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.zero_add, pow_zero, pow_one, mul_one]
  ring_nf; exact le_rfl

private lemma lo_exact2 {m p : ℕ} (hp : p.Prime) (hm0 : m ≠ 0) (hd : p ∣ m) (hne : m.factorization p ≠ 1) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤
      p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization p := by omega
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [Nat.zero_add, pow_zero, pow_one, show (2 : ℕ) * 2 = 4 by rfl] at h
  ring_nf at h ⊢; exact h

private lemma odd_ge_of_gt {a b : ℕ} (h : a < b) (ha : a % 2 = 1) (hb : b % 2 = 1) : a + 2 ≤ b := by
  omega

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
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_181_191 {q : ℕ} (hq : q.Prime) : q ≤ 181 ∨ 191 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_191_193 {q : ℕ} (hq : q.Prime) : q ≤ 191 ∨ 193 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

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

private lemma gap_241_251 {q : ℕ} (hq : q.Prime) : q ≤ 241 ∨ 251 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_251_257 {q : ℕ} (hq : q.Prime) : q ≤ 251 ∨ 257 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_257_263 {q : ℕ} (hq : q.Prime) : q ≤ 257 ∨ 263 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_263_269 {q : ℕ} (hq : q.Prime) : q ≤ 263 ∨ 269 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_271_277 {q : ℕ} (hq : q.Prime) : q ≤ 271 ∨ 277 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_283_293 {q : ℕ} (hq : q.Prime) : q ≤ 283 ∨ 293 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma primes_139_151 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_151 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_163 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_151_157 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_151_173 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_153_157 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_153_167 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_153_173 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_153_175 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 175) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_176_197 {q : ℕ} (h1 : 176 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_153_197 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181, 191, 193, 197} : Finset ℕ) := by
  by_cases hm : q ≤ 175
  · have h := primes_153_175 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_176_197 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_159_163 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_159_167 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_159_173 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_159_181 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_159_193 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181, 191, 193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_159_178 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 178) (hq : q.Prime) :
    q ∈ ({163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_179_197 {q : ℕ} (h1 : 179 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_159_197 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181, 191, 193, 197} : Finset ℕ) := by
  by_cases hm : q ≤ 178
  · have h := primes_159_178 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_179_197 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_165_167 {q : ℕ} (h1 : 165 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_165_173 {q : ℕ} (h1 : 165 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_165_179 {q : ℕ} (h1 : 165 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({167, 173, 179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_165_181 {q : ℕ} (h1 : 165 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_165_191 {q : ℕ} (h1 : 165 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181, 191} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_169_173 {q : ℕ} (h1 : 169 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_169_179 {q : ℕ} (h1 : 169 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({173, 179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_169_181 {q : ℕ} (h1 : 169 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_175_179 {q : ℕ} (h1 : 175 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_175_181 {q : ℕ} (h1 : 175 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma lo_base1 {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) :
    (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  simpa only [add_assoc, add_comm 1 p] using lo_mono hp he1 (le_refl p)

private lemma lo_137_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 137 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    6660472840687 * 137 ^ (2 * m.factorization 137) ≤ 6611856250609 * sigma 1 (137 ^ (2 * m.factorization 137)) := by
  have hsq : 137 ^ 2 ∣ m := hm7 137 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 137 := ((by norm_num : Nat.Prime 137).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 137 := by
    by_contra hlt
    have heqk : m.factorization 137 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 101 ∣ sigma 1 (137 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 137), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 101 (by norm_num) (by norm_num) euler_bad_101 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 137) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_139_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 139 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    52397831856399875954504761 * 139 ^ (2 * m.factorization 139) ≤ 52020869037289085480011921 * sigma 1 (139 ^ (2 * m.factorization 139)) := by
  have hsq : 139 ^ 2 ∣ m := hm3 139 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 139 := ((by norm_num : Nat.Prime 139).pow_dvd_iff_le_factorization hm0).mp hsq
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
  have he6 : 6 ≤ m.factorization 139 := by
    by_contra hlt
    have heqk : m.factorization 139 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 199 ∣ sigma 1 (139 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 199 (by norm_num) (by norm_num) euler_bad_199 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 139) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_149_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 149 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    11016462577051 * 149 ^ (2 * m.factorization 149) ≤ 10942526586601 * sigma 1 (149 ^ (2 * m.factorization 149)) := by
  have hsq : 149 ^ 2 ∣ m := hm7 149 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 149 := ((by norm_num : Nat.Prime 149).pow_dvd_iff_le_factorization hm0).mp hsq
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
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    11932937665657 * 151 ^ (2 * m.factorization 151) ≤ 11853911588401 * sigma 1 (151 ^ (2 * m.factorization 151)) := by
  have hsq : 151 ^ 2 ∣ m := hm3 151 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 151 := ((by norm_num : Nat.Prime 151).pow_dvd_iff_le_factorization hm0).mp hsq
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
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    15072072291907 * 157 ^ (2 * m.factorization 157) ≤ 14976071831449 * sigma 1 (157 ^ (2 * m.factorization 157)) := by
  have hsq : 157 ^ 2 ∣ m := hm3 157 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 157 := ((by norm_num : Nat.Prime 157).pow_dvd_iff_le_factorization hm0).mp hsq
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
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    18871143464293 * 163 ^ (2 * m.factorization 163) ≤ 18755369578009 * sigma 1 (163 ^ (2 * m.factorization 163)) := by
  have hsq : 163 ^ 2 ∣ m := hm3 163 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 163 := ((by norm_num : Nat.Prime 163).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 163 := by
    by_contra hlt
    have heqk : m.factorization 163 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (163 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 163), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 31 (by norm_num) (by norm_num) (by have : NeZero 31 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 163) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_179_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 179 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1032393241 * 179 ^ (2 * m.factorization 179) ≤ 1026625681 * sigma 1 (179 ^ (2 * m.factorization 179)) := by
  have hsq : 179 ^ 2 ∣ m := hm7 179 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 179 := ((by norm_num : Nat.Prime 179).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 179) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_181_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 181 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1243222805588133145313080453 * 181 ^ (2 * m.factorization 181) ≤ 1236354171303115835117980561 * sigma 1 (181 ^ (2 * m.factorization 181)) := by
  have hsq : 181 ^ 2 ∣ m := hm3 181 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 181 := ((by norm_num : Nat.Prime 181).pow_dvd_iff_le_factorization hm0).mp hsq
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
  have he6 : 6 ≤ m.factorization 181 := by
    by_contra hlt
    have heqk : m.factorization 181 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 727 ∣ sigma 1 (181 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 727 (by norm_num) (by norm_num) euler_bad_727 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 181) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_191_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 191 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    64955127378814706256961 * 191 ^ (2 * m.factorization 191) ≤ 64615048177878503606401 * sigma 1 (191 ^ (2 * m.factorization 191)) := by
  have hsq : 191 ^ 2 ∣ m := hm7 191 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 191 := ((by norm_num : Nat.Prime 191).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 191 := by
    by_contra hlt
    have heqk : m.factorization 191 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (191 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5 (by norm_num) (by norm_num) (by have : NeZero 5 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 191 := by
    by_contra hlt
    have heqk : m.factorization 191 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 127 ∣ sigma 1 (191 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 127 (by norm_num) (by norm_num) euler_bad_127 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 191 := by
    by_contra hlt
    have heqk : m.factorization 191 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (191 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) (by have : NeZero 7 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 191) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_193_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 193 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1394714501 * 193 ^ (2 * m.factorization 193) ≤ 1387488001 * sigma 1 (193 ^ (2 * m.factorization 193)) := by
  have hsq : 193 ^ 2 ∣ m := hm3 193 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 193 := ((by norm_num : Nat.Prime 193).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 193) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_197_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 197 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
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

private lemma elim_139_149_151_157 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 157 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 139 ∣ m) (h2d : 149 ∣ m) (h3d : 151 ∣ m) (h4d : 157 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {139, 149, 151, 157, p5, p6}) : False := by
  by_cases h5_cut : 191 ≤ p5
  · have h6_cut : 193 ≤ p6 := (gap_191_193 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 159 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 181 := (gap_181_191 hp5).resolve_right h5_cut
    have hlist := primes_159_181 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_163_3 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_193_197 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_6 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_191_193 hp6) (by norm_num) (by norm_num)

private lemma elim_139_149_151_163 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 163 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 139 ∣ m) (h2d : 149 ∣ m) (h3d : 151 ∣ m) (h4d : 163 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {139, 149, 151, 163, p5, p6}) : False := by
  by_cases h5_cut : 181 ≤ p5
  · have h6_cut : 191 ≤ p6 := (gap_181_191 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 165 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 179 := (gap_179_181 hp5).resolve_right h5_cut
    have hlist := primes_165_179 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_193_197 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)

private lemma elim_139_149_151_167 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 167 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 139 ∣ m) (h2d : 149 ∣ m) (h3d : 151 ∣ m) (h4d : 167 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {139, 149, 151, 167, p5, p6}) : False := by
  by_cases h5_cut : 181 ≤ p5
  · have h6_cut : 191 ≤ p6 := (gap_181_191 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 169 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 179 := (gap_179_181 hp5).resolve_right h5_cut
    have hlist := primes_169_179 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)

private lemma elim_139_149_151 {m p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 151 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 139 ∣ m) (h2d : 149 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {139, 149, 151, p4, p5, p6}) : False := by
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 179 ≤ p5 := (gap_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 181 ≤ p6 := (gap_179_181 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 153 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hlist := primes_153_167 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact elim_139_149_151_157 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_139_149_151_163 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_139_149_151_167 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_139_149_157_163 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 163 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 139 ∣ m) (h2d : 149 ∣ m) (h3d : 157 ∣ m) (h4d : 163 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {139, 149, 157, 163, p5, p6}) : False := by
  by_cases h5_cut : 179 ≤ p5
  · have h6_cut : 181 ≤ p6 := (gap_179_181 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 165 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 173 := (gap_173_179 hp5).resolve_right h5_cut
    have hlist := primes_165_173 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_191_193 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)

private lemma elim_139_149_157_167 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 167 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 139 ∣ m) (h2d : 149 ∣ m) (h3d : 157 ∣ m) (h4d : 167 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {139, 149, 157, 167, p5, p6}) : False := by
  by_cases h5_cut : 179 ≤ p5
  · have h6_cut : 181 ≤ p6 := (gap_179_181 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 169 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 173 := (gap_173_179 hp5).resolve_right h5_cut
    have hlist := primes_169_173 hlo hhi hp5
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
    have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_base1 hm0 (by norm_num) h4d
    have hl5 := lo_base1 hm0 (by norm_num) h5d
    exact close_mono6 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 (gap_179_181 hp6) (by norm_num) (by norm_num)

private lemma elim_139_149_157 {m p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 157 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 139 ∣ m) (h2d : 149 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {139, 149, 157, p4, p5, p6}) : False := by
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 179 ≤ p5 := (gap_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 181 ≤ p6 := (gap_179_181 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 159 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hlist := primes_159_167 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_139_149_157_163 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_139_149_157_167 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_139_149 {m p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 149 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 139 ∣ m) (h2d : 149 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {139, 149, p3, p4, p5, p6}) : False := by
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 167 ≤ p4 := (gap_163_167 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 173 ≤ p5 := (gap_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 179 ≤ p6 := (gap_173_179 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 hp6 (by norm_num) h23 h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 151 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 157 := (gap_157_163 hp3).resolve_right h3_cut
    have hlist := primes_151_157 hlo hhi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_139_149_151 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_139_149_157 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_139_151_157_163 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 163 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 139 ∣ m) (h2d : 151 ∣ m) (h3d : 157 ∣ m) (h4d : 163 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {139, 151, 157, 163, p5, p6}) : False := by
  by_cases h5_cut : 179 ≤ p5
  · have h6_cut : 181 ≤ p6 := (gap_179_181 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 165 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 173 := (gap_173_179 hp5).resolve_right h5_cut
    have hlist := primes_165_173 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_151_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_139_6 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_151_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)

private lemma elim_139_151_157 {m p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 157 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 139 ∣ m) (h2d : 151 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {139, 151, 157, p4, p5, p6}) : False := by
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 173 ≤ p5 := (gap_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 179 ≤ p6 := (gap_173_179 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 159 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 163 := (gap_163_167 hp4).resolve_right h4_cut
    have hlist := primes_159_163 hlo hhi hp4
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_139_151_157_163 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_139_151 {m p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 151 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 139 ∣ m) (h2d : 151 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {139, 151, p3, p4, p5, p6}) : False := by
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 167 ≤ p4 := (gap_163_167 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 173 ≤ p5 := (gap_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 179 ≤ p6 := (gap_173_179 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 hp6 (by norm_num) h23 h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 153 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 157 := (gap_157_163 hp3).resolve_right h3_cut
    have hlist := primes_153_157 hlo hhi hp3
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_139_151_157 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_139 {m p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 139 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 139 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {139, p2, p3, p4, p5, p6}) : False := by
  by_cases h2_cut : 157 ≤ p2
  · have h3_cut : 163 ≤ p3 := (gap_157_163 hp3).resolve_left (not_le_of_gt (lt_of_le_of_lt h2_cut h23))
    have h4_cut : 167 ≤ p4 := (gap_163_167 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 173 ≤ p5 := (gap_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 179 ≤ p6 := (gap_173_179 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl h2_cut h3_cut h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 141 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hhi : p2 ≤ 151 := (gap_151_157 hp2).resolve_right h2_cut
    have hlist := primes_141_151 hlo hhi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_139_149 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 h56 hp3 hp4 hp5 hp6 hp3_o hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_139_151 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 h56 hp3 hp4 hp5 hp6 hp3_o hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_137_139_149_151 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 151 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 149 ∣ m) (h4d : 151 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 149, 151, p5, p6}) : False := by
  by_cases h5_cut : 199 ≤ p5
  · have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 153 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 197 := (gap_197_199 hp5).resolve_right h5_cut
    have hlist := primes_153_197 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_157_3 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_283_293 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_163_3 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 271 277 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_271_277 hp6) (by norm_num) (by norm_num)
    ·
      by_cases hfa : m.factorization 167 = 1
      · rcases gap_257_263 hp6 with hlo_s | hup_s
        ·
          have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
          have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
          have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
          have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
          have hl5 := lo_base1 hm0 (by norm_num) h5d
          exact close_lo6_N 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
            (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
            hl1 hl2 hl3 hl4 hl5 hlo_s (by norm_num)
        · obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
          have hm_ge : ∀ (p : ℕ), p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun _ hp hm =>
            (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
          have he1 := hm_ge 137 (by norm_num) (by rw [hpf]; simp)
          have he2 := hm_ge 139 (by norm_num) (by rw [hpf]; simp)
          have he3 := hm_ge 149 (by norm_num) (by rw [hpf]; simp)
          have he4 := hm_ge 151 (by norm_num) (by rw [hpf]; simp)
          have he5 := hm_ge 167 (by norm_num) (by rw [hpf]; simp)
          have he6 := hm_ge p6 hp6 (by rw [hpf]; simp)
          have hu1 := up_mono (p := 137) (e := m.factorization 137) (M := 137) (by norm_num) (by norm_num) le_rfl
          have hu2 := up_mono (p := 139) (e := m.factorization 139) (M := 139) (by norm_num) (by norm_num) le_rfl
          have hu3 := up_mono (p := 149) (e := m.factorization 149) (M := 149) (by norm_num) (by norm_num) le_rfl
          have hu4 := up_mono (p := 151) (e := m.factorization 151) (M := 151) (by norm_num) (by norm_num) le_rfl
          have hu5 := up_exact1 (by norm_num : Nat.Prime 167) hfa
          have hu6 := up_mono (e := m.factorization p6) hp6 (by norm_num) hup_s
          have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
          rw [← hmsq, ← hs0] at hU
          have h1p : 137 - 1 < 137 ^ (2 * m.factorization 137) := lt_of_lt_of_le (Nat.sub_lt (by norm_num) zero_lt_one) (Nat.le_self_pow (by linarith only [he1]) 137)
          have h2p : 139 - 1 ≤ 139 ^ (2 * m.factorization 139) := le_trans (Nat.sub_le 139 1) (Nat.le_self_pow (by linarith only [he2]) 139)
          have h3p : 149 - 1 ≤ 149 ^ (2 * m.factorization 149) := le_trans (Nat.sub_le 149 1) (Nat.le_self_pow (by linarith only [he3]) 149)
          have h4p : 151 - 1 ≤ 151 ^ (2 * m.factorization 151) := le_trans (Nat.sub_le 151 1) (Nat.le_self_pow (by linarith only [he4]) 151)
          have h5p : 167 ^ 2 ≤ 167 ^ (2 * m.factorization 167) := by rw [hfa]
          have h6p : 263 - 1 ≤ p6 ^ (2 * m.factorization p6) := le_trans (Nat.sub_le 263 1) (le_trans hup_s (Nat.le_self_pow (by linarith only [he6]) p6))
          have hDm : (137 - 1) * (139 - 1) * (149 - 1) * (151 - 1) * (167 ^ 2) * (263 - 1) < m ^ 2 := by
            rw [hmsq]
            exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos (by norm_num) _)) h3p (pow_pos (by norm_num) _)) h4p (pow_pos (by norm_num) _)) h5p (pow_pos (by norm_num) _)) h6p (pow_pos hp6.pos _)
          exact elim_upper27 heq hm0 hDm hU (by norm_num)
      ·
        have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
        have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
        have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
        have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
        have hl5 := lo_exact2 (by norm_num : Nat.Prime 167) hm0 h5d hfa
        exact close_mono6 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
          (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (gap_263_269 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_241_251 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_6 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_197_5 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)

private lemma elim_137_139_149_157 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 157 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 149 ∣ m) (h4d : 157 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 149, 157, p5, p6}) : False := by
  by_cases h5_cut : 199 ≤ p5
  · have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 159 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 197 := (gap_197_199 hp5).resolve_right h5_cut
    have hlist := primes_159_197 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_163_3 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_251_257 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_241_251 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_223_227 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_6 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_197_5 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)

private lemma elim_137_139_149_163 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 163 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 149 ∣ m) (h4d : 163 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 149, 163, p5, p6}) : False := by
  by_cases h5_cut : 193 ≤ p5
  · have h6_cut : 197 ≤ p6 := (gap_193_197 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 165 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 191 := (gap_191_193 hp5).resolve_right h5_cut
    have hlist := primes_165_191 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_233_239 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_6 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_197_199 hp6) (by norm_num) (by norm_num)

private lemma elim_137_139_149_167 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 167 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 149 ∣ m) (h4d : 167 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 149, 167, p5, p6}) : False := by
  by_cases h5_cut : 191 ≤ p5
  · have h6_cut : 193 ≤ p6 := (gap_191_193 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 169 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 181 := (gap_181_191 hp5).resolve_right h5_cut
    have hlist := primes_169_181 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_181_6 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)

private lemma elim_137_139_149_173 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 173 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 149 ∣ m) (h4d : 173 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 149, 173, p5, p6}) : False := by
  by_cases h5_cut : 191 ≤ p5
  · have h6_cut : 193 ≤ p6 := (gap_191_193 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 175 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 181 := (gap_181_191 hp5).resolve_right h5_cut
    have hlist := primes_175_181 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_197_199 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_181_6 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_193_197 hp6) (by norm_num) (by norm_num)

private lemma elim_137_139_149 {m p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 149 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 149, p4, p5, p6}) : False := by
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := (gap_179_181 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 191 ≤ p6 := (gap_181_191 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 151 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 173 := (gap_173_179 hp4).resolve_right h4_cut
    have hlist := primes_151_173 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl
    · exact elim_137_139_149_151 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_139_149_157 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_139_149_163 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_139_149_167 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_139_149_173 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_137_139_151_157 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 157 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 151 ∣ m) (h4d : 157 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 151, 157, p5, p6}) : False := by
  by_cases h5_cut : 197 ≤ p5
  · have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 159 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 193 := (gap_193_197 hp5).resolve_right h5_cut
    have hlist := primes_159_193 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_163_3 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_241_251 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_241_251 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_229_233 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_6 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)

private lemma elim_137_139_151_163 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 163 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 151 ∣ m) (h4d : 163 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 151, 163, p5, p6}) : False := by
  by_cases h5_cut : 193 ≤ p5
  · have h6_cut : 197 ≤ p6 := (gap_193_197 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 165 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 191 := (gap_191_193 hp5).resolve_right h5_cut
    have hlist := primes_165_191 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 227 229 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_227_229 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_6 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_193_197 hp6) (by norm_num) (by norm_num)

private lemma elim_137_139_151_167 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 167 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 151 ∣ m) (h4d : 167 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 151, 167, p5, p6}) : False := by
  by_cases h5_cut : 191 ≤ p5
  · have h6_cut : 193 ≤ p6 := (gap_191_193 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 169 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 181 := (gap_181_191 hp5).resolve_right h5_cut
    have hlist := primes_169_181 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_181_6 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)

private lemma elim_137_139_151_173 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 173 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 151 ∣ m) (h4d : 173 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 151, 173, p5, p6}) : False := by
  by_cases h5_cut : 191 ≤ p5
  · have h6_cut : 193 ≤ p6 := (gap_191_193 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 175 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 181 := (gap_181_191 hp5).resolve_right h5_cut
    have hlist := primes_175_181 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_193_197 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_181_6 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_191_193 hp6) (by norm_num) (by norm_num)

private lemma elim_137_139_151 {m p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 151 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 151, p4, p5, p6}) : False := by
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := (gap_179_181 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 191 ≤ p6 := (gap_181_191 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 153 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 173 := (gap_173_179 hp4).resolve_right h4_cut
    have hlist := primes_153_173 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    · exact elim_137_139_151_157 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_139_151_163 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_139_151_167 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_139_151_173 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_137_139_157_163 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 163 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 157 ∣ m) (h4d : 163 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 157, 163, p5, p6}) : False := by
  by_cases h5_cut : 191 ≤ p5
  · have h6_cut : 193 ≤ p6 := (gap_191_193 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 165 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 181 := (gap_181_191 hp5).resolve_right h5_cut
    have hlist := primes_165_181 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_197_199 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_6 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_193_197 hp6) (by norm_num) (by norm_num)

private lemma elim_137_139_157_167 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 167 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 157 ∣ m) (h4d : 167 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 157, 167, p5, p6}) : False := by
  by_cases h5_cut : 181 ≤ p5
  · have h6_cut : 191 ≤ p6 := (gap_181_191 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 169 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 179 := (gap_179_181 hp5).resolve_right h5_cut
    have hlist := primes_169_179 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_191_193 hp6) (by norm_num) (by norm_num)

private lemma elim_137_139_157_173 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 173 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 157 ∣ m) (h4d : 173 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 157, 173, p5, p6}) : False := by
  by_cases h5_cut : 181 ≤ p5
  · have h6_cut : 191 ≤ p6 := (gap_181_191 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 175 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 179 := (gap_179_181 hp5).resolve_right h5_cut
    have hlist := primes_175_179 hlo hhi hp5
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
    have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_base1 hm0 (by norm_num) h4d
    have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
    exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)

private lemma elim_137_139_157 {m p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 157 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 157, p4, p5, p6}) : False := by
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := (gap_179_181 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 191 ≤ p6 := (gap_181_191 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 159 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 173 := (gap_173_179 hp4).resolve_right h4_cut
    have hlist := primes_159_173 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact elim_137_139_157_163 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_139_157_167 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_139_157_173 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_137_139_163_167 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 167 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 163 ∣ m) (h4d : 167 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 163, 167, p5, p6}) : False := by
  by_cases h5_cut : 181 ≤ p5
  · have h6_cut : 191 ≤ p6 := (gap_181_191 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 169 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 179 := (gap_179_181 hp5).resolve_right h5_cut
    have hlist := primes_169_179 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_163_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_191_193 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_139_6 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_163_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)

private lemma elim_137_139_163 {m p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 163 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : 163 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, 163, p4, p5, p6}) : False := by
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 179 ≤ p5 := (gap_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 181 ≤ p6 := (gap_179_181 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 165 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hlist := primes_165_167 hlo hhi hp4
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_137_139_163_167 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_137_139 {m p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 139 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 139 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 139, p3, p4, p5, p6}) : False := by
  by_cases h3_cut : 167 ≤ p3
  · have h4_cut : 173 ≤ p4 := (gap_167_173 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 179 ≤ p5 := (gap_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 181 ≤ p6 := (gap_179_181 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 hp6 (by norm_num) h23 h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 141 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 163 := (gap_163_167 hp3).resolve_right h3_cut
    have hlist := primes_141_163 hlo hhi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    · exact elim_137_139_149 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_139_151 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_139_157 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_139_163 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_137_149_151_157 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 157 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 149 ∣ m) (h3d : 151 ∣ m) (h4d : 157 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 149, 151, 157, p5, p6}) : False := by
  by_cases h5_cut : 191 ≤ p5
  · have h6_cut : 193 ≤ p6 := (gap_191_193 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 159 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 181 := (gap_181_191 hp5).resolve_right h5_cut
    have hlist := primes_159_181 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_163_3 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_223_227 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_211_223 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_197_199 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_6 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_193_197 hp6) (by norm_num) (by norm_num)

private lemma elim_137_149_151_163 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 163 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 149 ∣ m) (h3d : 151 ∣ m) (h4d : 163 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 149, 151, 163, p5, p6}) : False := by
  by_cases h5_cut : 181 ≤ p5
  · have h6_cut : 191 ≤ p6 := (gap_181_191 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 165 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 179 := (gap_179_181 hp5).resolve_right h5_cut
    have hlist := primes_165_179 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_199_211 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_197_199 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)

private lemma elim_137_149_151_167 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 167 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 149 ∣ m) (h3d : 151 ∣ m) (h4d : 167 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 149, 151, 167, p5, p6}) : False := by
  by_cases h5_cut : 181 ≤ p5
  · have h6_cut : 191 ≤ p6 := (gap_181_191 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 169 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 179 := (gap_179_181 hp5).resolve_right h5_cut
    have hlist := primes_169_179 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_191_193 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)

private lemma elim_137_149_151 {m p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 151 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 149 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 149, 151, p4, p5, p6}) : False := by
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 179 ≤ p5 := (gap_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 181 ≤ p6 := (gap_179_181 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 153 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hlist := primes_153_167 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact elim_137_149_151_157 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_149_151_163 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_149_151_167 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_137_149_157_163 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 163 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 149 ∣ m) (h3d : 157 ∣ m) (h4d : 163 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 149, 157, 163, p5, p6}) : False := by
  by_cases h5_cut : 181 ≤ p5
  · have h6_cut : 191 ≤ p6 := (gap_181_191 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 165 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 179 := (gap_179_181 hp5).resolve_right h5_cut
    have hlist := primes_165_179 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_193_197 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_179_2 hm0 h5d hm3 hm7 heq hs_e hs3
      exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)

private lemma elim_137_149_157_167 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 167 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 149 ∣ m) (h3d : 157 ∣ m) (h4d : 167 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 149, 157, 167, p5, p6}) : False := by
  by_cases h5_cut : 179 ≤ p5
  · have h6_cut : 181 ≤ p6 := (gap_179_181 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 169 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 173 := (gap_173_179 hp5).resolve_right h5_cut
    have hlist := primes_169_173 hlo hhi hp5
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_149_3 hm0 h2d hm3 hm7 heq hs_e hs3
    have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_base1 hm0 (by norm_num) h4d
    have hl5 := lo_base1 hm0 (by norm_num) h5d
    exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)

private lemma elim_137_149_157 {m p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 157 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 149 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 149, 157, p4, p5, p6}) : False := by
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 179 ≤ p5 := (gap_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 181 ≤ p6 := (gap_179_181 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 159 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hlist := primes_159_167 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_137_149_157_163 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_149_157_167 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_137_149 {m p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 149 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 149 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 149, p3, p4, p5, p6}) : False := by
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 167 ≤ p4 := (gap_163_167 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 173 ≤ p5 := (gap_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 179 ≤ p6 := (gap_173_179 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 hp6 (by norm_num) h23 h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 151 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 157 := (gap_157_163 hp3).resolve_right h3_cut
    have hlist := primes_151_157 hlo hhi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_137_149_151 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_149_157 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_137_151_157_163 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 163 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 151 ∣ m) (h3d : 157 ∣ m) (h4d : 163 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 151, 157, 163, p5, p6}) : False := by
  by_cases h5_cut : 179 ≤ p5
  · have h6_cut : 181 ≤ p6 := (gap_179_181 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 165 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 173 := (gap_173_179 hp5).resolve_right h5_cut
    have hlist := primes_165_173 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_151_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_191_193 hp6) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_151_3 hm0 h2d hm3 hm7 heq hs_e hs3
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_base1 hm0 (by norm_num) h5d
      exact close_mono6 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (gap_181_191 hp6) (by norm_num) (by norm_num)

private lemma elim_137_151_157_167 {m p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 167 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 151 ∣ m) (h3d : 157 ∣ m) (h4d : 167 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 151, 157, 167, p5, p6}) : False := by
  by_cases h5_cut : 179 ≤ p5
  · have h6_cut : 181 ≤ p6 := (gap_179_181 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 (by norm_num) (by norm_num) (by norm_num) h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hlo : 169 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 173 := (gap_173_179 hp5).resolve_right h5_cut
    have hlist := primes_169_173 hlo hhi hp5
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_137_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_151_3 hm0 h2d hm3 hm7 heq hs_e hs3
    have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_base1 hm0 (by norm_num) h4d
    have hl5 := lo_base1 hm0 (by norm_num) h5d
    exact close_mono6 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 (gap_179_181 hp6) (by norm_num) (by norm_num)

private lemma elim_137_151_157 {m p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 157 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 151 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 151, 157, p4, p5, p6}) : False := by
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 179 ≤ p5 := (gap_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 181 ≤ p6 := (gap_179_181 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 (by norm_num) (by norm_num) h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 159 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hlist := primes_159_167 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_137_151_157_163 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_151_157_167 hm0 hm3 hm7 heq hs_e hs3 h45 h56 hp5 hp6 hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_137_151 {m p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 151 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : 151 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, 151, p3, p4, p5, p6}) : False := by
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 167 ≤ p4 := (gap_163_167 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 173 ≤ p5 := (gap_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 179 ≤ p6 := (gap_173_179 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 hp6 (by norm_num) h23 h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 153 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 157 := (gap_157_163 hp3).resolve_right h3_cut
    have hlist := primes_153_157 hlo hhi hp3
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_137_151_157 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 hp4 hp5 hp6 hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma elim_137 {m p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 137 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1)
    (h1d : 137 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (hpf : m.primeFactors = {137, p2, p3, p4, p5, p6}) : False := by
  by_cases h2_cut : 157 ≤ p2
  · have h3_cut : 163 ≤ p3 := (gap_157_163 hp3).resolve_left (not_le_of_gt (lt_of_le_of_lt h2_cut h23))
    have h4_cut : 167 ≤ p4 := (gap_163_167 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 173 ≤ p5 := (gap_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 179 ≤ p6 := (gap_173_179 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hm0 heq (by norm_num) hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl h2_cut h3_cut h4_cut h5_cut h6_cut (by norm_num)
  · have hlo : 139 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hhi : p2 ≤ 151 := (gap_151_157 hp2).resolve_right h2_cut
    have hlist := primes_139_151 hlo hhi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact elim_137_139 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 h56 hp3 hp4 hp5 hp6 hp3_o hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_149 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 h56 hp3 hp4 hp5 hp6 hp3_o hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf
    · exact elim_137_151 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 h56 hp3 hp4 hp5 hp6 hp3_o hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf

private lemma primes_101_139 {q : ℕ} (h1 : 101 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  by_cases hm : q ≤ 119
  · have h : q ∈ ({101, 103, 107, 109, 113} : Finset ℕ) := by
      interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h : q ∈ ({127, 131, 137, 139} : Finset ℕ) := by
      have h120 : 120 ≤ q := by omega
      interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

/-- Subcase `29 ≤ p1 ≤ 59` in `ω(m) = 6`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 59) →
    (29 ∣ m → ∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) →
    (29 ∣ m → ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1873) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `61 ≤ p1 ≤ 97` in `ω(m) = 6`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 61 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 97) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `101 ≤ p1 ≤ 131` in `ω(m) = 6`. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 101 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 131) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 m hodd hc6 hge29 hle139 hgap29 h29_1873 hm3 hm7 h841 h6889 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hm0 hc6
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp1_o := hodd_p hp1 h1d; have hp2_o := hodd_p hp2 h2d; have hp3_o := hodd_p hp3 h3d
  have hp4_o := hodd_p hp4 h4d; have hp5_o := hodd_p hp5 h5d; have hp6_o := hodd_p hp6 h6d
  have hp1_le : p1 ≤ 139 := by
    obtain ⟨q, hqp, hqd, hq139⟩ := hle139
    have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [h12, h23, h34, h45, h56, hq139]
  have hge_range : ∀ lo : ℕ, lo ≤ p1 → ∀ q : ℕ, q.Prime → q ∣ m → lo ≤ q := by
    intro lo hlo q hqp hqd
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [hlo, h12, h23, h34, h45, h56]
  by_cases h59 : p1 ≤ 59
  · exact h1 m hodd hc6 hge29 ⟨p1, hp1, h1d, h59⟩ hgap29 h29_1873 hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · have hp1_61 : 61 ≤ p1 := odd_ge_of_gt (Nat.lt_of_not_ge h59) (by decide) hp1_o
    by_cases h97 : p1 ≤ 97
    · exact h2 m hodd hc6 (hge_range 61 hp1_61) ⟨p1, hp1, h1d, h97⟩ hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
    · have hp1_101 : 101 ≤ p1 := by
        have h99 : 99 ≤ p1 := odd_ge_of_gt (Nat.lt_of_not_ge h97) (by decide) hp1_o
        by_contra hlt; push Not at hlt
        interval_cases p1 <;> first | exact absurd hp1_o (by decide) | exact absurd hp1 (by norm_num)
      have hp1_list := primes_101_139 hp1_101 hp1_le hp1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_list
      rcases hp1_list with hle | hle | hle | hle | hle | hle | hle | rfl | rfl
      · exact h3 m hodd hc6 (hge_range 101 (by linarith only [hle])) ⟨p1, hp1, h1d, by linarith only [hle]⟩ hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact h3 m hodd hc6 (hge_range 101 (by linarith only [hle])) ⟨p1, hp1, h1d, by linarith only [hle]⟩ hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact h3 m hodd hc6 (hge_range 101 (by linarith only [hle])) ⟨p1, hp1, h1d, by linarith only [hle]⟩ hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact h3 m hodd hc6 (hge_range 101 (by linarith only [hle])) ⟨p1, hp1, h1d, by linarith only [hle]⟩ hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact h3 m hodd hc6 (hge_range 101 (by linarith only [hle])) ⟨p1, hp1, h1d, by linarith only [hle]⟩ hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact h3 m hodd hc6 (hge_range 101 (by linarith only [hle])) ⟨p1, hp1, h1d, by linarith only [hle]⟩ hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact h3 m hodd hc6 (hge_range 101 (by linarith only [hle])) ⟨p1, hp1, h1d, by linarith only [hle]⟩ hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact elim_137 hm0 hm3 hm7 heq hs_e hs3 h12 h23 h34 h45 h56 hp2 hp3 hp4 hp5 hp6 hp2_o hp3_o hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf
      · exact elim_139 hm0 hm3 hm7 heq hs_e hs3 h12 h23 h34 h45 h56 hp2 hp3 hp4 hp5 hp6 hp2_o hp3_o hp4_o hp5_o hp6_o h1d h2d h3d h4d h5d hpf

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

