import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Eliminating `p1 = 101` in `ω(m) = 5, 3 || b` and splitting `[53, 97]`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3`:
1. Completely eliminates `p1 = 101`.
2. Splits `53 ≤ p1 ≤ 97` into `H1` (`53 ≤ p1 ≤ 71`), `H2` (`73 ≤ p1 ≤ 89`), and `H3` (`p1 = 97`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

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
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 79 = 9)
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
    rw [show (3 : ZMod 79) * (9 : ZMod 79) = (27 : ZMod 79) from zmul_step (by decide : (3 * 9) % 79 = 27)]
    rw [show (27 : ZMod 79) * (2 : ZMod 79) = (54 : ZMod 79) from zmul_step (by decide : (27 * 2) % 79 = 54)]
    exact zmul_step (by decide : (54 * 19) % 79 = 78)
  intro h; rw [hval] at h
  change ((78 : ℕ) : ZMod 79) = ((1 : ℕ) : ZMod 79) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_101 : (3 : ZMod 101) ^ ((101 - 1) / 2) ≠ 1 := by
  have : NeZero 101 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 101) ^ 2 = (9 : ZMod 101) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 101 = 9)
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
    rw [show (9 : ZMod 101) * (16 : ZMod 101) = (43 : ZMod 101) from zmul_step (by decide : (9 * 16) % 101 = 43)]
    exact zmul_step (by decide : (43 * 54) % 101 = 100)
  intro h; rw [hval] at h
  change ((100 : ℕ) : ZMod 101) = ((1 : ℕ) : ZMod 101) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_113 : (3 : ZMod 113) ^ ((113 - 1) / 2) ≠ 1 := by
  have : NeZero 113 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 113) ^ 2 = (9 : ZMod 113) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 113 = 9)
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
    rw [show (7 : ZMod 113) * (49 : ZMod 113) = (4 : ZMod 113) from zmul_step (by decide : (7 * 49) % 113 = 4)]
    exact zmul_step (by decide : (4 * 28) % 113 = 112)
  intro h; rw [hval] at h
  change ((112 : ℕ) : ZMod 113) = ((1 : ℕ) : ZMod 113) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_127 : (3 : ZMod 127) ^ ((127 - 1) / 2) ≠ 1 := by
  have : NeZero 127 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 127) ^ 2 = (9 : ZMod 127) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 127 = 9)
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
    rw [show (3 : ZMod 127) * (9 : ZMod 127) = (27 : ZMod 127) from zmul_step (by decide : (3 * 9) % 127 = 27)]
    rw [show (27 : ZMod 127) * (81 : ZMod 127) = (28 : ZMod 127) from zmul_step (by decide : (27 * 81) % 127 = 28)]
    rw [show (28 : ZMod 127) * (84 : ZMod 127) = (66 : ZMod 127) from zmul_step (by decide : (28 * 84) % 127 = 66)]
    rw [show (66 : ZMod 127) * (71 : ZMod 127) = (114 : ZMod 127) from zmul_step (by decide : (66 * 71) % 127 = 114)]
    exact zmul_step (by decide : (114 * 88) % 127 = 126)
  intro h; rw [hval] at h
  change ((126 : ℕ) : ZMod 127) = ((1 : ℕ) : ZMod 127) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_199 : (3 : ZMod 199) ^ ((199 - 1) / 2) ≠ 1 := by
  have : NeZero 199 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 199) ^ 2 = (9 : ZMod 199) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 199 = 9)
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
    rw [show (3 : ZMod 199) * (9 : ZMod 199) = (27 : ZMod 199) from zmul_step (by decide : (3 * 9) % 199 = 27)]
    rw [show (27 : ZMod 199) * (102 : ZMod 199) = (167 : ZMod 199) from zmul_step (by decide : (27 * 102) % 199 = 167)]
    exact zmul_step (by decide : (167 * 56) % 199 = 198)
  intro h; rw [hval] at h
  change ((198 : ℕ) : ZMod 199) = ((1 : ℕ) : ZMod 199) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_211 : (3 : ZMod 211) ^ ((211 - 1) / 2) ≠ 1 := by
  have : NeZero 211 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 211) ^ 2 = (9 : ZMod 211) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 211 = 9)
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
    rw [show (3 : ZMod 211) * (20 : ZMod 211) = (60 : ZMod 211) from zmul_step (by decide : (3 * 20) % 211 = 60)]
    rw [show (60 : ZMod 211) * (62 : ZMod 211) = (133 : ZMod 211) from zmul_step (by decide : (60 * 62) % 211 = 133)]
    exact zmul_step (by decide : (133 * 46) % 211 = 210)
  intro h; rw [hval] at h
  change ((210 : ℕ) : ZMod 211) = ((1 : ℕ) : ZMod 211) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_691 : (3 : ZMod 691) ^ ((691 - 1) / 2) ≠ 1 := by
  have : NeZero 691 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 691) ^ 2 = (9 : ZMod 691) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 691 = 9)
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
    rw [show (3 : ZMod 691) * (342 : ZMod 691) = (335 : ZMod 691) from zmul_step (by decide : (3 * 342) % 691 = 335)]
    rw [show (335 : ZMod 691) * (185 : ZMod 691) = (476 : ZMod 691) from zmul_step (by decide : (335 * 185) % 691 = 476)]
    rw [show (476 : ZMod 691) * (593 : ZMod 691) = (340 : ZMod 691) from zmul_step (by decide : (476 * 593) % 691 = 340)]
    exact zmul_step (by decide : (340 * 63) % 691 = 690)
  intro h; rw [hval] at h
  change ((690 : ℕ) : ZMod 691) = ((1 : ℕ) : ZMod 691) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_727 : (3 : ZMod 727) ^ ((727 - 1) / 2) ≠ 1 := by
  have : NeZero 727 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 727) ^ 2 = (9 : ZMod 727) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 727 = 9)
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
    rw [show (3 : ZMod 727) * (9 : ZMod 727) = (27 : ZMod 727) from zmul_step (by decide : (3 * 9) % 727 = 27)]
    rw [show (27 : ZMod 727) * (18 : ZMod 727) = (486 : ZMod 727) from zmul_step (by decide : (27 * 18) % 727 = 486)]
    rw [show (486 : ZMod 727) * (288 : ZMod 727) = (384 : ZMod 727) from zmul_step (by decide : (486 * 288) % 727 = 384)]
    rw [show (384 : ZMod 727) * (66 : ZMod 727) = (626 : ZMod 727) from zmul_step (by decide : (384 * 66) % 727 = 626)]
    exact zmul_step (by decide : (626 * 36) % 727 = 726)
  intro h; rw [hval] at h
  change ((726 : ℕ) : ZMod 727) = ((1 : ℕ) : ZMod 727) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_991 : (3 : ZMod 991) ^ ((991 - 1) / 2) ≠ 1 := by
  have : NeZero 991 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 991) ^ 2 = (9 : ZMod 991) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 991 = 9)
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
    rw [show (3 : ZMod 991) * (9 : ZMod 991) = (27 : ZMod 991) from zmul_step (by decide : (3 * 9) % 991 = 27)]
    rw [show (27 : ZMod 991) * (81 : ZMod 991) = (205 : ZMod 991) from zmul_step (by decide : (27 * 81) % 991 = 205)]
    rw [show (205 : ZMod 991) * (615 : ZMod 991) = (218 : ZMod 991) from zmul_step (by decide : (205 * 615) % 991 = 218)]
    rw [show (218 : ZMod 991) * (595 : ZMod 991) = (880 : ZMod 991) from zmul_step (by decide : (218 * 595) % 991 = 880)]
    rw [show (880 : ZMod 991) * (238 : ZMod 991) = (339 : ZMod 991) from zmul_step (by decide : (880 * 238) % 991 = 339)]
    rw [show (339 : ZMod 991) * (157 : ZMod 991) = (700 : ZMod 991) from zmul_step (by decide : (339 * 157) % 991 = 700)]
    exact zmul_step (by decide : (700 * 865) % 991 = 990)
  intro h; rw [hval] at h
  change ((990 : ℕ) : ZMod 991) = ((1 : ℕ) : ZMod 991) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_2069 : (3 : ZMod 2069) ^ ((2069 - 1) / 2) ≠ 1 := by
  have : NeZero 2069 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 2069) ^ 2 = (9 : ZMod 2069) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 2069 = 9)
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
    rw [show (9 : ZMod 2069) * (354 : ZMod 2069) = (1117 : ZMod 2069) from zmul_step (by decide : (9 * 354) % 2069 = 1117)]
    exact zmul_step (by decide : (1117 * 163) % 2069 = 2068)
  intro h; rw [hval] at h
  change ((2068 : ℕ) : ZMod 2069) = ((1 : ℕ) : ZMod 2069) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_6449 : (3 : ZMod 6449) ^ ((6449 - 1) / 2) ≠ 1 := by
  have : NeZero 6449 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 6449) ^ 2 = (9 : ZMod 6449) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 6449 = 9)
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
    rw [show (112 : ZMod 6449) * (6095 : ZMod 6449) = (5495 : ZMod 6449) from zmul_step (by decide : (112 * 6095) % 6449 = 5495)]
    rw [show (5495 : ZMod 6449) * (5256 : ZMod 6449) = (3098 : ZMod 6449) from zmul_step (by decide : (5495 * 5256) % 6449 = 3098)]
    rw [show (3098 : ZMod 6449) * (2218 : ZMod 6449) = (3179 : ZMod 6449) from zmul_step (by decide : (3098 * 2218) % 6449 = 3179)]
    exact zmul_step (by decide : (3179 * 5386) % 6449 = 6448)
  intro h; rw [hval] at h
  change ((6448 : ℕ) : ZMod 6449) = ((1 : ℕ) : ZMod 6449) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_8933 : (3 : ZMod 8933) ^ ((8933 - 1) / 2) ≠ 1 := by
  have : NeZero 8933 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 8933) ^ 2 = (9 : ZMod 8933) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 8933 = 9)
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
    rw [show (9 : ZMod 8933) * (7527 : ZMod 8933) = (5212 : ZMod 8933) from zmul_step (by decide : (9 * 7527) % 8933 = 5212)]
    rw [show (5212 : ZMod 8933) * (2643 : ZMod 8933) = (630 : ZMod 8933) from zmul_step (by decide : (5212 * 2643) % 8933 = 630)]
    rw [show (630 : ZMod 8933) * (8776 : ZMod 8933) = (8286 : ZMod 8933) from zmul_step (by decide : (630 * 8776) % 8933 = 8286)]
    rw [show (8286 : ZMod 8933) * (4139 : ZMod 8933) = (1967 : ZMod 8933) from zmul_step (by decide : (8286 * 4139) % 8933 = 1967)]
    exact zmul_step (by decide : (1967 * 8111) % 8933 = 8932)
  intro h; rw [hval] at h
  change ((8932 : ℕ) : ZMod 8933) = ((1 : ℕ) : ZMod 8933) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_9967 : (3 : ZMod 9967) ^ ((9967 - 1) / 2) ≠ 1 := by
  have : NeZero 9967 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 9967) ^ 2 = (9 : ZMod 9967) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 9967 = 9)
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
    rw [show (3 : ZMod 9967) * (9 : ZMod 9967) = (27 : ZMod 9967) from zmul_step (by decide : (3 * 9) % 9967 = 27)]
    rw [show (27 : ZMod 9967) * (81 : ZMod 9967) = (2187 : ZMod 9967) from zmul_step (by decide : (27 * 81) % 9967 = 2187)]
    rw [show (2187 : ZMod 9967) * (9215 : ZMod 9967) = (9898 : ZMod 9967) from zmul_step (by decide : (2187 * 9215) % 9967 = 9898)]
    rw [show (9898 : ZMod 9967) * (7352 : ZMod 9967) = (1029 : ZMod 9967) from zmul_step (by decide : (9898 * 7352) % 9967 = 1029)]
    rw [show (1029 : ZMod 9967) * (863 : ZMod 9967) = (964 : ZMod 9967) from zmul_step (by decide : (1029 * 863) % 9967 = 964)]
    rw [show (964 : ZMod 9967) * (682 : ZMod 9967) = (9593 : ZMod 9967) from zmul_step (by decide : (964 * 682) % 9967 = 9593)]
    rw [show (9593 : ZMod 9967) * (6642 : ZMod 9967) = (7642 : ZMod 9967) from zmul_step (by decide : (9593 * 6642) % 9967 = 7642)]
    exact zmul_step (by decide : (7642 * 523) % 9967 = 9966)
  intro h; rw [hval] at h
  change ((9966 : ℕ) : ZMod 9967) = ((1 : ℕ) : ZMod 9967) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_10303 : (3 : ZMod 10303) ^ ((10303 - 1) / 2) ≠ 1 := by
  have : NeZero 10303 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 10303) ^ 2 = (9 : ZMod 10303) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 10303 = 9)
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
    rw [show (3 : ZMod 10303) * (9 : ZMod 10303) = (27 : ZMod 10303) from zmul_step (by decide : (3 * 9) % 10303 = 27)]
    rw [show (27 : ZMod 10303) * (81 : ZMod 10303) = (2187 : ZMod 10303) from zmul_step (by decide : (27 * 81) % 10303 = 2187)]
    rw [show (2187 : ZMod 10303) * (6561 : ZMod 10303) = (7131 : ZMod 10303) from zmul_step (by decide : (2187 * 6561) % 10303 = 7131)]
    rw [show (7131 : ZMod 10303) * (787 : ZMod 10303) = (7265 : ZMod 10303) from zmul_step (by decide : (7131 * 787) % 10303 = 7265)]
    rw [show (7265 : ZMod 10303) * (789 : ZMod 10303) = (3617 : ZMod 10303) from zmul_step (by decide : (7265 * 789) % 10303 = 3617)]
    exact zmul_step (by decide : (3617 * 94) % 10303 = 10302)
  intro h; rw [hval] at h
  change ((10302 : ℕ) : ZMod 10303) = ((1 : ℕ) : ZMod 10303) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_17117 : (3 : ZMod 17117) ^ ((17117 - 1) / 2) ≠ 1 := by
  have : NeZero 17117 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 17117) ^ 2 = (9 : ZMod 17117) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 17117 = 9)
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
    rw [show (9 : ZMod 17117) * (81 : ZMod 17117) = (729 : ZMod 17117) from zmul_step (by decide : (9 * 81) % 17117 = 729)]
    rw [show (729 : ZMod 17117) * (6561 : ZMod 17117) = (7326 : ZMod 17117) from zmul_step (by decide : (729 * 6561) % 17117 = 7326)]
    rw [show (7326 : ZMod 17117) * (2281 : ZMod 17117) = (4414 : ZMod 17117) from zmul_step (by decide : (7326 * 2281) % 17117 = 4414)]
    rw [show (4414 : ZMod 17117) * (16510 : ZMod 17117) = (8071 : ZMod 17117) from zmul_step (by decide : (4414 * 16510) % 17117 = 8071)]
    rw [show (8071 : ZMod 17117) * (12473 : ZMod 17117) = (4506 : ZMod 17117) from zmul_step (by decide : (8071 * 12473) % 17117 = 4506)]
    exact zmul_step (by decide : (4506 * 6492) % 17117 = 17116)
  intro h; rw [hval] at h
  change ((17116 : ℕ) : ZMod 17117) = ((1 : ℕ) : ZMod 17117) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_30103 : (3 : ZMod 30103) ^ ((30103 - 1) / 2) ≠ 1 := by
  have : NeZero 30103 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 30103) ^ 2 = (9 : ZMod 30103) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 30103 = 9)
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
    rw [show (3 : ZMod 30103) * (9 : ZMod 30103) = (27 : ZMod 30103) from zmul_step (by decide : (3 * 9) % 30103 = 27)]
    rw [show (27 : ZMod 30103) * (6561 : ZMod 30103) = (26632 : ZMod 30103) from zmul_step (by decide : (27 * 6561) % 30103 = 26632)]
    rw [show (26632 : ZMod 30103) * (10469 : ZMod 30103) = (26525 : ZMod 30103) from zmul_step (by decide : (26632 * 10469) % 30103 = 26525)]
    rw [show (26525 : ZMod 30103) * (25041 : ZMod 30103) = (19933 : ZMod 30103) from zmul_step (by decide : (26525 * 25041) % 30103 = 19933)]
    rw [show (19933 : ZMod 30103) * (7362 : ZMod 30103) = (24724 : ZMod 30103) from zmul_step (by decide : (19933 * 7362) % 30103 = 24724)]
    rw [show (24724 : ZMod 30103) * (1784 : ZMod 30103) = (6721 : ZMod 30103) from zmul_step (by decide : (24724 * 1784) % 30103 = 6721)]
    rw [show (6721 : ZMod 30103) * (21841 : ZMod 30103) = (11133 : ZMod 30103) from zmul_step (by decide : (6721 * 21841) % 30103 = 11133)]
    exact zmul_step (by decide : (11133 * 17143) % 30103 = 30102)
  intro h; rw [hval] at h
  change ((30102 : ℕ) : ZMod 30103) = ((1 : ℕ) : ZMod 30103) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_37181 : (3 : ZMod 37181) ^ ((37181 - 1) / 2) ≠ 1 := by
  have : NeZero 37181 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 37181) ^ 2 = (9 : ZMod 37181) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 37181 = 9)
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
    rw [show (9 : ZMod 37181) * (81 : ZMod 37181) = (729 : ZMod 37181) from zmul_step (by decide : (9 * 81) % 37181 = 729)]
    rw [show (729 : ZMod 37181) * (6561 : ZMod 37181) = (23801 : ZMod 37181) from zmul_step (by decide : (729 * 6561) % 37181 = 23801)]
    rw [show (23801 : ZMod 37181) * (28304 : ZMod 37181) = (18146 : ZMod 37181) from zmul_step (by decide : (23801 * 28304) % 37181 = 18146)]
    rw [show (18146 : ZMod 37181) * (8574 : ZMod 37181) = (18500 : ZMod 37181) from zmul_step (by decide : (18146 * 8574) % 37181 = 18500)]
    rw [show (18500 : ZMod 37181) * (27608 : ZMod 37181) = (29784 : ZMod 37181) from zmul_step (by decide : (18500 * 27608) % 37181 = 29784)]
    exact zmul_step (by decide : (29784 * 13848) % 37181 = 37180)
  intro h; rw [hval] at h
  change ((37180 : ℕ) : ZMod 37181) = ((1 : ℕ) : ZMod 37181) at h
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

private lemma lo_base1 {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) :
    (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  simpa only [add_assoc, add_comm 1 p] using lo_mono hp he1 (le_refl p)

private lemma close_lo2 {m p1 p2 p3 p4 p5 n1 d1 n2 d2 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5})
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hr_lo : 27 * (d1 * d2 * 1 * 1 * 1) ≤ 26 * (n1 * n2 * 1 * 1 * 1)) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m5 hm0 hp1 hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
  have hl3 : 1 * p3 ^ (2 * m.factorization p3) ≤ 1 * sigma 1 (p3 ^ (2 * m.factorization p3)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp3.ne_zero)
  have hl4 : 1 * p4 ^ (2 * m.factorization p4) ≤ 1 * sigma 1 (p4 ^ (2 * m.factorization p4)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  have hl5 : 1 * p5 ^ (2 * m.factorization p5) ≤ 1 * sigma 1 (p5 ^ (2 * m.factorization p5)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp5.ne_zero)
  have hL := lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5
  rw [← hmsq, ← hs0] at hL
  exact elim_lower27 (by positivity) heq hm0 hL hr_lo

private lemma close_lo3 {m p1 p2 p3 p4 p5 n1 d1 n2 d2 n3 d3 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hr_lo : 27 * (d1 * d2 * d3 * 1 * 1) ≤ 26 * (n1 * n2 * n3 * 1 * 1)) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m5 hm0 hp1 hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
  have hl4 : 1 * p4 ^ (2 * m.factorization p4) ≤ 1 * sigma 1 (p4 ^ (2 * m.factorization p4)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  have hl5 : 1 * p5 ^ (2 * m.factorization p5) ≤ 1 * sigma 1 (p5 ^ (2 * m.factorization p5)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp5.ne_zero)
  have hL := lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5
  rw [← hmsq, ← hs0] at hL
  exact elim_lower27 (by positivity) heq hm0 hL hr_lo

private lemma close_lo5 {m p1 p2 p3 p4 p5 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hl5 : n5 * p5 ^ (2 * m.factorization p5) ≤ d5 * sigma 1 (p5 ^ (2 * m.factorization p5)))
    (hr_lo : 27 * (d1 * d2 * d3 * d4 * d5) ≤ 26 * (n1 * n2 * n3 * n4 * n5)) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m5 hm0 hp1 hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
  have hL := lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5
  rw [← hmsq, ← hs0] at hL
  exact elim_lower27 (by positivity) heq hm0 hL hr_lo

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

private lemma gap_173_179 {q : ℕ} (hq : q.Prime) : q ≤ 173 ∨ 179 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_179_181 {q : ℕ} (hq : q.Prime) : q ≤ 179 ∨ 181 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_181_191 {q : ℕ} (hq : q.Prime) : q ≤ 181 ∨ 191 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_191_193 {q : ℕ} (hq : q.Prime) : q ≤ 191 ∨ 193 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_191_197 {q : ℕ} (hq : q.Prime) : q ≤ 191 ∨ q = 193 ∨ 197 ≤ q := by
  rcases Nat.lt_or_ge 191 q with h1 | h1
  · rcases Nat.lt_or_ge q 197 with h2 | h2
    · interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)
    · exact Or.inr (Or.inr (h2))
  · exact Or.inl h1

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

private lemma gap_281_283 {q : ℕ} (hq : q.Prime) : q ≤ 281 ∨ 283 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_283_293 {q : ℕ} (hq : q.Prime) : q ≤ 283 ∨ 293 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_293_307 {q : ℕ} (hq : q.Prime) : q ≤ 293 ∨ 307 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_311_313 {q : ℕ} (hq : q.Prime) : q ≤ 311 ∨ 313 ≤ q := by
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

private lemma gap_373_379 {q : ℕ} (hq : q.Prime) : q ≤ 373 ∨ 379 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_379_383 {q : ℕ} (hq : q.Prime) : q ≤ 379 ∨ 383 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_389_397 {q : ℕ} (hq : q.Prime) : q ≤ 389 ∨ 397 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_397_401 {q : ℕ} (hq : q.Prime) : q ≤ 397 ∨ 401 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_401_409 {q : ℕ} (hq : q.Prime) : q ≤ 401 ∨ 409 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_409_419 {q : ℕ} (hq : q.Prime) : q ≤ 409 ∨ 419 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_421_431 {q : ℕ} (hq : q.Prime) : q ≤ 421 ∨ 431 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_433_439 {q : ℕ} (hq : q.Prime) : q ≤ 433 ∨ 439 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_443_449 {q : ℕ} (hq : q.Prime) : q ≤ 443 ∨ 449 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_457_461 {q : ℕ} (hq : q.Prime) : q ≤ 457 ∨ 461 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_479_487 {q : ℕ} (hq : q.Prime) : q ≤ 479 ∨ 487 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_491_499 {q : ℕ} (hq : q.Prime) : q ≤ 491 ∨ 499 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_499_503 {q : ℕ} (hq : q.Prime) : q ≤ 499 ∨ 503 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_509_521 {q : ℕ} (hq : q.Prime) : q ≤ 509 ∨ 521 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_523_541 {q : ℕ} (hq : q.Prime) : q ≤ 523 ∨ 541 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_541_547 {q : ℕ} (hq : q.Prime) : q ≤ 541 ∨ 547 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_547_557 {q : ℕ} (hq : q.Prime) : q ≤ 547 ∨ 557 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_557_563 {q : ℕ} (hq : q.Prime) : q ≤ 557 ∨ 563 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_619_631 {q : ℕ} (hq : q.Prime) : q ≤ 619 ∨ 631 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_653_659 {q : ℕ} (hq : q.Prime) : q ≤ 653 ∨ 659 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_661_673 {q : ℕ} (hq : q.Prime) : q ≤ 661 ∨ 673 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_673_677 {q : ℕ} (hq : q.Prime) : q ≤ 673 ∨ 677 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_701_709 {q : ℕ} (hq : q.Prime) : q ≤ 701 ∨ 709 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_757_761 {q : ℕ} (hq : q.Prime) : q ≤ 757 ∨ 761 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_773_787 {q : ℕ} (hq : q.Prime) : q ≤ 773 ∨ 787 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_797_809 {q : ℕ} (hq : q.Prime) : q ≤ 797 ∨ 809 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_863_877 {q : ℕ} (hq : q.Prime) : q ≤ 863 ∨ 877 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1019_1021 {q : ℕ} (hq : q.Prime) : q ≤ 1019 ∨ 1021 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1097_1103 {q : ℕ} (hq : q.Prime) : q ≤ 1097 ∨ 1103 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1327_1361 {q : ℕ} (hq : q.Prime) : q ≤ 1327 ∨ 1361 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3391_3407 {q : ℕ} (hq : q.Prime) : q ≤ 3391 ∨ 3407 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma primes_103_121 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 121) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_122_139 {q : ℕ} (h1 : 122 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_103_139 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  by_cases hm : q ≤ 121
  · have h := primes_103_121 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_122_139 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_105_134 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 134) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_135_163 {q : ℕ} (h1 : 135 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_105_163 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  by_cases hm : q ≤ 134
  · have h := primes_105_134 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_135_163 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_109_133 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 133) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_134_157 {q : ℕ} (h1 : 134 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_109_157 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 133
  · have h := primes_109_133 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_134_157 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_109_139 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_140_169 {q : ℕ} (h1 : 140 ≤ q) (h2 : q ≤ 169) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_109_169 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 169) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  by_cases hm : q ≤ 139
  · have h := primes_109_139 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_140_169 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_170_199 {q : ℕ} (h1 : 170 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_200_229 {q : ℕ} (h1 : 200 ≤ q) (h2 : q ≤ 229) (hq : q.Prime) :
    q ∈ ({211, 223, 227, 229} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_170_229 {q : ℕ} (h1 : 170 ≤ q) (h2 : q ≤ 229) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229} : Finset ℕ) := by
  by_cases hm : q ≤ 199
  · have h := primes_170_199 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_200_229 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_109_229 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 229) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229} : Finset ℕ) := by
  by_cases hm : q ≤ 169
  · have h := primes_109_169 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_170_229 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_111_134 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 134) (hq : q.Prime) :
    q ∈ ({113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_135_157 {q : ℕ} (h1 : 135 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_111_157 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 134
  · have h := primes_111_134 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_135_157 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_111_136 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 136) (hq : q.Prime) :
    q ∈ ({113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_137_161 {q : ℕ} (h1 : 137 ≤ q) (h2 : q ≤ 161) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_111_161 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 161) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 136
  · have h := primes_111_136 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_137_161 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_162_186 {q : ℕ} (h1 : 162 ≤ q) (h2 : q ≤ 186) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_187_211 {q : ℕ} (h1 : 187 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_162_211 {q : ℕ} (h1 : 162 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  by_cases hm : q ≤ 186
  · have h := primes_162_186 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_187_211 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_111_211 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  by_cases hm : q ≤ 161
  · have h := primes_111_161 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_162_211 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_111_139 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_140_167 {q : ℕ} (h1 : 140 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_111_167 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  by_cases hm : q ≤ 139
  · have h := primes_111_139 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_140_167 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_168_195 {q : ℕ} (h1 : 168 ≤ q) (h2 : q ≤ 195) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_196_223 {q : ℕ} (h1 : 196 ≤ q) (h2 : q ≤ 223) (hq : q.Prime) :
    q ∈ ({197, 199, 211, 223} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_168_223 {q : ℕ} (h1 : 168 ≤ q) (h2 : q ≤ 223) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199, 211, 223} : Finset ℕ) := by
  by_cases hm : q ≤ 195
  · have h := primes_168_195 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_196_223 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_111_223 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 223) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223} : Finset ℕ) := by
  by_cases hm : q ≤ 167
  · have h := primes_111_167 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_168_223 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_115_136 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 136) (hq : q.Prime) :
    q ∈ ({127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_137_157 {q : ℕ} (h1 : 137 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_115_157 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 136
  · have h := primes_115_136 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_137_157 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_158_178 {q : ℕ} (h1 : 158 ≤ q) (h2 : q ≤ 178) (hq : q.Prime) :
    q ∈ ({163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_179_199 {q : ℕ} (h1 : 179 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_158_199 {q : ℕ} (h1 : 158 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 178
  · have h := primes_158_178 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_179_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_115_199 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 157
  · have h := primes_115_157 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_158_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_115_139 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_140_163 {q : ℕ} (h1 : 140 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_115_163 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  by_cases hm : q ≤ 139
  · have h := primes_115_139 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_140_163 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_164_187 {q : ℕ} (h1 : 164 ≤ q) (h2 : q ≤ 187) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_188_211 {q : ℕ} (h1 : 188 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_164_211 {q : ℕ} (h1 : 164 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  by_cases hm : q ≤ 187
  · have h := primes_164_187 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_188_211 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_115_211 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  by_cases hm : q ≤ 163
  · have h := primes_115_163 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_164_211 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_129_149 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 149) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_129_155 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 155) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_156_181 {q : ℕ} (h1 : 156 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_129_181 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 155
  · have h := primes_129_155 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_156_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_129_161 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 161) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_162_193 {q : ℕ} (h1 : 162 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181, 191, 193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_129_193 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193} : Finset ℕ) := by
  by_cases hm : q ≤ 161
  · have h := primes_129_161 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_162_193 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_133_139 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_133_163 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_133_153 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 153) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_154_173 {q : ℕ} (h1 : 154 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_133_173 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 153
  · have h := primes_133_153 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_154_173 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_133_157 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_158_181 {q : ℕ} (h1 : 158 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_133_181 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 157
  · have h := primes_133_157 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_158_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_133_162 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 162) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_163_191 {q : ℕ} (h1 : 163 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181, 191} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_133_191 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191} : Finset ℕ) := by
  by_cases hm : q ≤ 162
  · have h := primes_133_162 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_163_191 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_139_139 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 139) (_hq : q.Prime) :
    q ∈ ({139} : Finset ℕ) := by
  rw [Nat.le_antisymm h2 h1]; simp

private lemma primes_139_151 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_139_157 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_139_167 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_139_173 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_139_159 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 159) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_160_179 {q : ℕ} (h1 : 160 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_139_179 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173, 179} : Finset ℕ) := by
  by_cases hm : q ≤ 159
  · have h := primes_139_159 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_160_179 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_139_160 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 160) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_161_181 {q : ℕ} (h1 : 161 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_139_181 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 160
  · have h := primes_139_160 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_161_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_141_149 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 149) (hq : q.Prime) :
    q ∈ ({149} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_151 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_157 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_167 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_173 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_161 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 161) (hq : q.Prime) :
    q ∈ ({149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_162_181 {q : ℕ} (h1 : 162 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_181 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 161
  · have h := primes_141_161 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_162_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_151_151 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 151) (_hq : q.Prime) :
    q ∈ ({151} : Finset ℕ) := by
  rw [Nat.le_antisymm h2 h1]; simp

private lemma primes_151_163 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_151_167 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167} : Finset ℕ) := by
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

private lemma primes_159_163 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_159_167 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_165_167 {q : ℕ} (h1 : 165 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma lo_101_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 101 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1072135352107 * 101 ^ (2 * m.factorization 101) ≤ 1061520150601 * sigma 1 (101 ^ (2 * m.factorization 101)) := by
  have he1 : 1 ≤ m.factorization 101 := ((by norm_num : Nat.Prime 101).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 101 := by
    by_contra hlt
    have heqk : m.factorization 101 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 10303 ∣ sigma 1 (101 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 101), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 10303 (by norm_num) (by norm_num) euler_bad_10303 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 101 := by
    by_contra hlt
    have heqk : m.factorization 101 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (101 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 101), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5 (by norm_num) (by norm_num) (by have : NeZero 5 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 101) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_103_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 103 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    113654321 * 103 ^ (2 * m.factorization 103) ≤ 112550881 * sigma 1 (103 ^ (2 * m.factorization 103)) := by
  have hsq : 103 ^ 2 ∣ m := hm3 103 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 103 := ((by norm_num : Nat.Prime 103).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 103) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_107_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 107 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107)) := by
  have hsq : 107 ^ 2 ∣ m := hm7 107 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 107 := ((by norm_num : Nat.Prime 107).pow_dvd_iff_le_factorization hm0).mp hsq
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
  have he6 : 6 ≤ m.factorization 107 := by
    by_contra hlt
    have heqk : m.factorization 107 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (107 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 67 (by norm_num) (by norm_num) (by have : NeZero 67 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 107) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_109_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 109 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    2838707974206810175409941 * 109 ^ (2 * m.factorization 109) ≤ 2812664781782894485727281 * sigma 1 (109 ^ (2 * m.factorization 109)) := by
  have hsq : 109 ^ 2 ∣ m := hm3 109 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 109 := ((by norm_num : Nat.Prime 109).pow_dvd_iff_le_factorization hm0).mp hsq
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
  have he6 : 6 ≤ m.factorization 109 := by
    by_contra hlt
    have heqk : m.factorization 109 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 9967 ∣ sigma 1 (109 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 9967 (by norm_num) (by norm_num) euler_bad_9967 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 109) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_113_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 113 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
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
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    262209281 * 127 ^ (2 * m.factorization 127) ≤ 260144641 * sigma 1 (127 ^ (2 * m.factorization 127)) := by
  have hsq : 127 ^ 2 ∣ m := hm3 127 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 127 := ((by norm_num : Nat.Prime 127).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 127) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_137_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 137 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    2346320474383711003267 * 137 ^ (2 * m.factorization 137) ≤ 2329194047563391944849 * sigma 1 (137 ^ (2 * m.factorization 137)) := by
  have hsq : 137 ^ 2 ∣ m := hm7 137 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 137 := ((by norm_num : Nat.Prime 137).pow_dvd_iff_le_factorization hm0).mp hsq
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

private lemma lo_139_7 {m : ℕ} (hm0 : m ≠ 0) (hd : 139 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1012378509297502003316986487421 * 139 ^ (2 * m.factorization 139) ≤ 1005095210669462420559310325641 * sigma 1 (139 ^ (2 * m.factorization 139)) := by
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
  have he7 : 7 ≤ m.factorization 139 := by
    by_contra hlt
    have heqk : m.factorization 139 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 6449 ∣ sigma 1 (139 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 6449 (by norm_num) (by norm_num) euler_bad_6449 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 139) he7
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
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

private lemma lo_173_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 173 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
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

private lemma lo_197_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 197 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    3434036198152417405310170981 * 197 ^ (2 * m.factorization 197) ≤ 3416604542324232545384738641 * sigma 1 (197 ^ (2 * m.factorization 197)) := by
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
  have he6 : 6 ≤ m.factorization 197 := by
    by_contra hlt
    have heqk : m.factorization 197 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 17117 ∣ sigma 1 (197 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 17117 (by norm_num) (by norm_num) euler_bad_17117 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 197) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_199_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 199 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1576159601 * 199 ^ (2 * m.factorization 199) ≤ 1568239201 * sigma 1 (199 ^ (2 * m.factorization 199)) := by
  have hsq : 199 ^ 2 ∣ m := hm3 199 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 199 := ((by norm_num : Nat.Prime 199).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 199) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_211_7 {m : ℕ} (hm0 : m ≠ 0) (hd : 211 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    348351379512634183049620961282565 * 211 ^ (2 * m.factorization 211) ≤ 346700425107361035262655933030041 * sigma 1 (211 ^ (2 * m.factorization 211)) := by
  have hsq : 211 ^ 2 ∣ m := hm3 211 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 211 := ((by norm_num : Nat.Prime 211).pow_dvd_iff_le_factorization hm0).mp hsq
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
  have he6 : 6 ≤ m.factorization 211 := by
    by_contra hlt
    have heqk : m.factorization 211 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 2069 ∣ sigma 1 (211 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 2069 (by norm_num) (by norm_num) euler_bad_2069 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 211 := by
    by_contra hlt
    have heqk : m.factorization 211 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 37181 ∣ sigma 1 (211 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 37181 (by norm_num) (by norm_num) euler_bad_37181 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 211) he7
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_223_7 {m : ℕ} (hm0 : m ≠ 0) (hd : 223 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    755474780694158749482954144546273 * 223 ^ (2 * m.factorization 223) ≤ 752087001408534719216214439862209 * sigma 1 (223 ^ (2 * m.factorization 223)) := by
  have hsq : 223 ^ 2 ∣ m := hm3 223 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 223 := ((by norm_num : Nat.Prime 223).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (223 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 41 (by norm_num) (by norm_num) (by have : NeZero 41 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (223 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) (by have : NeZero 29 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (223 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (223 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 67 (by norm_num) (by norm_num) (by have : NeZero 67 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 79 ∣ sigma 1 (223 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 223) he7
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_229_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 229 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    2762120141 * 229 ^ (2 * m.factorization 229) ≤ 2750058481 * sigma 1 (229 ^ (2 * m.factorization 229)) := by
  have hsq : 229 ^ 2 ∣ m := hm3 229 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 229 := ((by norm_num : Nat.Prime 229).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 229) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma elim_101_103_107 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 107 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 103 ∣ m) (h3d : 107 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 103, 107, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 233 ≤ p4
  · have h5_cut : 235 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 109 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 229 := (gap_229_233 hp4).resolve_right h4_cut
    have hp4_list := primes_109_229 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_109_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_lo4 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 hl4 (by norm_num)
    ·
      have hl4 := lo_113_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_lo4 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 hl4 (by norm_num)
    ·
      have hl4 := lo_127_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 1327 1361 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_1327_1361 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 1019 1021 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_1019_1021 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 757 761 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_757_761 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 701 709 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_701_709 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 523 541 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_523_541 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 499 503 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_499_503 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 443 449 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_443_449 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 401 409 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_401_409 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 379 383 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_379_383 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 349 353 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_349_353 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_317_331 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_181_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_317_331 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_193_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_283_293 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_197_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 281 283 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_281_283 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_199_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 277 281 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_277_281 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_211_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_257_263 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_223_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_229_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)

private lemma elim_101_103_109 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 109 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 103 ∣ m) (h3d : 109 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 103, 109, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 227 ≤ p4
  · have h5_cut : 229 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 111 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 223 := (gap_223_227 hp4).resolve_right h4_cut
    have hp4_list := primes_111_223 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_113_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_lo4 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 hl4 (by norm_num)
    ·
      have hl4 := lo_127_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 1097 1103 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_1097_1103 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 863 877 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_863_877 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 661 673 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_661_673 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 619 631 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_619_631 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 479 487 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_479_487 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 457 461 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_457_461 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 409 419 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_409_419 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 373 379 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_373_379 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 353 359 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_353_359 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 331 337 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_331_337 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 311 313 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_311_313 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_181_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 277 281 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_277_281 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_193_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 271 277 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_271_277 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_197_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_263_269 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_199_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_263_269 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_211_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_223_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)

private lemma elim_101_103_113 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 113 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 103 ∣ m) (h3d : 113 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 103, 113, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 223 ≤ p4
  · have h5_cut : 225 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 115 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 211 := (gap_211_223 hp4).resolve_right h4_cut
    have hp4_list := primes_115_211 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_127_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 797 809 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_797_809 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 673 677 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_673_677 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 547 557 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_547_557 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 509 521 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_509_521 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 409 419 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_409_419 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 397 401 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_397_401 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 359 367 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_359_367 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 331 337 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_331_337 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_317_331 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 281 283 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_281_283 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_181_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 277 281 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_277_281 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_257_263 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_193_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_197_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_199_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_211_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 227 229 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_227_229 hp5) (by norm_num) (by norm_num)

private lemma elim_101_103_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 103 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 103, 127, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 197 ≤ p4
  · have h5_cut : 199 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 129 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 193 := (gap_193_197 hp4).resolve_right h4_cut
    have hp4_list := primes_129_193 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 401 409 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_401_409 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 353 359 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_353_359 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 337 347 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_337_347 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_283_293 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_263_269 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_181_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_193_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)

private lemma elim_101_103_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 103 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 103, 131, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_base1 hm0 (by norm_num) h3d
  by_cases h4_cut : 193 ≤ p4
  · have h5_cut : 195 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 191 := (gap_191_193 hp4).resolve_right h4_cut
    have hp4_list := primes_133_191 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_317_331 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_317_331 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 271 277 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_271_277 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_263_269 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_181_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)

private lemma elim_101_103_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 103 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 103, 137, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 181 := (gap_181_191 hp4).resolve_right h4_cut
    have hp4_list := primes_139_181 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_283_293 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_181_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)

private lemma elim_101_103_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 103 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 103, 139, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 181 := (gap_181_191 hp4).resolve_right h4_cut
    have hp4_list := primes_141_181 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 239 241 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_239_241 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_191_193 hp5) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_181_191 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_101_103_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 103 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 103, 149, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 151 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 173 := (gap_173_179 hp4).resolve_right h4_cut
    have hp4_list := primes_151_173 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)

private lemma elim_101_103_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 103 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 103, 151, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 153 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 173 := (gap_173_179 hp4).resolve_right h4_cut
    have hp4_list := primes_153_173 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_191_193 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)

private lemma elim_101_103_157 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 157 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 103 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 103, 157, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 159 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hp4_list := primes_159_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)

private lemma elim_101_103_163 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 163 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 103 ∣ m) (h3d : 163 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 103, 163, p4, p5}) : False := by
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 165 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hp4_list := primes_165_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_167_173 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_101_107_109 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 109 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 107 ∣ m) (h3d : 109 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 107, 109, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_107_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 223 ≤ p4
  · have h5_cut : 225 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 111 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 211 := (gap_211_223 hp4).resolve_right h4_cut
    have hp4_list := primes_111_211 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_113_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 3391 3407 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_3391_3407 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_127_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 773 787 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_773_787 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 653 659 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_653_659 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 523 541 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_523_541 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 509 521 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_509_521 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 401 409 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_401_409 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 389 397 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_389_397 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 353 359 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_353_359 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_317_331 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 313 317 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_313_317 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 277 281 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_277_281 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_181_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 271 277 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_271_277 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_193_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_197_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_199_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_211_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)

private lemma elim_101_107_113 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 113 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 107 ∣ m) (h3d : 113 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 107, 113, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_107_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 211 ≤ p4
  · have h5_cut : 213 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 115 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 199 := (gap_199_211 hp4).resolve_right h4_cut
    have hp4_list := primes_115_199 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_127_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 619 631 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_619_631 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 541 547 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_541_547 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 457 461 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_457_461 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 433 439 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_433_439 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 359 367 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_359_367 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 349 353 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_349_353 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_317_331 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_283_293 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 269 271 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_269_271 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_181_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_193_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_197_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_199_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)

private lemma elim_101_107_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 107 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 107, 127, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_107_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 129 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 181 := (gap_181_191 hp4).resolve_right h4_cut
    have hp4_list := primes_129_181 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 353 359 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_353_359 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 313 317 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_313_317 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_263_269 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_257_263 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_181_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)

private lemma elim_101_107_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 107 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 107, 131, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_107_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_base1 hm0 (by norm_num) h3d
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 181 := (gap_181_191 hp4).resolve_right h4_cut
    have hp4_list := primes_133_181 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_283_293 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_181_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_191_193 hp5) (by norm_num) (by norm_num)

private lemma elim_101_107_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 107 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 107, 137, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_107_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 181 ≤ p4
  · have h5_cut : 183 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 179 := (gap_179_181 hp4).resolve_right h4_cut
    have hp4_list := primes_139_179 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_257_263 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)

private lemma elim_101_107_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 107 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 107, 139, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_107_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 173 := (gap_173_179 hp4).resolve_right h4_cut
    have hp4_list := primes_141_173 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)

private lemma elim_101_107_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 107 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 107, 149, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_107_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 151 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hp4_list := primes_151_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)

private lemma elim_101_107_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 107 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 107, 151, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_107_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 153 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hp4_list := primes_153_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)

private lemma elim_101_107_157 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 157 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 107 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 107, 157, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_107_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 169 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 159 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 163 := (gap_163_167 hp4).resolve_right h4_cut
    have hp4_list := primes_159_163 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
    exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)

private lemma elim_101_109_113 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 113 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 109 ∣ m) (h3d : 113 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 109, 113, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_109_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 211 ≤ p4
  · have h5_cut : 213 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 115 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 199 := (gap_199_211 hp4).resolve_right h4_cut
    have hp4_list := primes_115_199 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_127_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 557 563 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_557_563 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 491 499 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_491_499 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 421 431 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_421_431 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 401 409 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_401_409 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 337 347 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_337_347 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_317_331 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_283_293 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 271 277 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_271_277 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_257_263 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_181_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_193_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_223_227 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_197_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_199_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)

private lemma elim_101_109_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 109 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 109, 127, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_109_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 129 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 181 := (gap_181_191 hp4).resolve_right h4_cut
    have hp4_list := primes_129_181 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 331 337 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_331_337 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_283_293 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_181_6 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)

private lemma elim_101_109_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 109 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 109, 131, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_109_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_base1 hm0 (by norm_num) h3d
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 181 := (gap_181_191 hp4).resolve_right h4_cut
    have hp4_list := primes_133_181 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 277 281 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_277_281 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 271 277 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_271_277 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 239 241 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_239_241 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_181_191 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_101_109_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 109 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 109, 137, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_109_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 173 := (gap_173_179 hp4).resolve_right h4_cut
    have hp4_list := primes_139_173 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_191_193 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)

private lemma elim_101_109_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 109 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 109, 139, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_109_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 173 := (gap_173_179 hp4).resolve_right h4_cut
    have hp4_list := primes_141_173 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_191_193 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)

private lemma elim_101_109_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 109 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 109, 149, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_109_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 151 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hp4_list := primes_151_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      rcases gap_191_197 hp5 with h5lo | rfl | h5up
      · exact close_mono5 191 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
          (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 (Or.inl h5lo) (by norm_num) (by norm_num)
      · have h5d : 193 ∣ m := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
        have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
        exact close_lo5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h45 hpf
          (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 hl4 hl5 (by norm_num)
      · exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5up (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_167_173 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_101_109_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 109 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 109, 151, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_109_6 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 153 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hp4_list := primes_153_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_167_173 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_101_109_157 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 157 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 109 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 109, 157, p4, p5}) : False := by
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 169 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 159 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 163 := (gap_163_167 hp4).resolve_right h4_cut
    have hp4_list := primes_159_163 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_163_167 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_101_113_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 113 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 113, 127, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 129 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 181 := (gap_181_191 hp4).resolve_right h4_cut
    have hp4_list := primes_129_181 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_293_307 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 271 277 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_271_277 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_263_269 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_233_239 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_191_193 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_181_191 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_101_113_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 113 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 113, 131, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_base1 hm0 (by norm_num) h3d
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 173 := (gap_173_179 hp4).resolve_right h4_cut
    have hp4_list := primes_133_173 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_251_257 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_241_251 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_211_223 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_197_199 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_191_193 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_173_2 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)

private lemma elim_101_113_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 113 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 113, 137, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hp4_list := primes_139_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_229_233 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_193_197 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)

private lemma elim_101_113_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 113 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 113, 139, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 175 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 167 := (gap_167_173 hp4).resolve_right h4_cut
    have hp4_list := primes_141_167 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_163_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)

private lemma elim_101_113_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 113 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 113, 149, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 169 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 151 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 163 := (gap_163_167 hp4).resolve_right h4_cut
    have hp4_list := primes_151_163 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_173_179 hp5) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_163_167 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_101_113_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 113 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 113, 151, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 165 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 153 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 157 := (gap_157_163 hp4).resolve_right h4_cut
    have hp4_list := primes_153_157 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
    exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)

private lemma elim_101_113_157 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 157 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 101 ∣ m) (_h2d : 113 ∣ m) (_h3d : 157 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 113, 157, p4, p5}) : False := by
  have h4_cut : 163 ≤ p4 := (gap_157_163 hp4).resolve_left (not_le_of_gt h34)
  have h5_cut : 165 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)

private lemma elim_101_127_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 127 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 127, 131, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_base1 hm0 (by norm_num) h3d
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 169 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 133 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 163 := (gap_163_167 hp4).resolve_right h4_cut
    have hp4_list := primes_133_163 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_137_5 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_199_211 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_157_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_163_167 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_101_127_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 127 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 127, 137, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 165 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 157 := (gap_157_163 hp4).resolve_right h4_cut
    have hp4_list := primes_139_157 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_181_191 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_157_163 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_101_127_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 127 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 127, 139, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 165 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 157 := (gap_157_163 hp4).resolve_right h4_cut
    have hp4_list := primes_141_157 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_167_173 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_157_163 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_101_127_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 127 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 127, 149, p4, p5}) : False := by
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 151 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 151 := (gap_151_157 hp4).resolve_right h4_cut
    have hp4_list := primes_151_151 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ((gap_151_157 hp5).resolve_left (not_le_of_gt h45)) (by norm_num)

private lemma elim_101_131_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 131 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 131, 137, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_base1 hm0 (by norm_num) h2d
  have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 139 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 151 := (gap_151_157 hp4).resolve_right h4_cut
    have hp4_list := primes_139_151 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl | rfl
    ·
      have hl4 := lo_139_7 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_179_181 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_163_167 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_157_163 hp5) (by norm_num) (by norm_num)

private lemma elim_101_131_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 131 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 131, 139, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_base1 hm0 (by norm_num) h2d
  have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 159 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 151 := (gap_151_157 hp4).resolve_right h4_cut
    have hp4_list := primes_141_151 hp4_lo hp4_hi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp4_list
    rcases hp4_list with rfl | rfl
    ·
      have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_157_163 hp5) (by norm_num) (by norm_num)
    ·
      have hl4 := lo_151_3 hm0 h4d hm3 hm7 heq hs_e hs3
      exact close_mono5 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 (gap_157_163 hp5) (by norm_num) (by norm_num)

private lemma elim_101_137_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 137 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 137, 139, p4, p5}) : False := by
  have hl1 := lo_101_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_137_5 hm0 h2d hm3 hm7 heq hs_e hs3
  have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
  by_cases h4_cut : 151 ≤ p4
  · have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hp4_lo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hp4_hi : p4 ≤ 149 := (gap_149_151 hp4).resolve_right h4_cut
    have hp4_list := primes_141_149 hp4_lo hp4_hi hp4
    simp only [Finset.mem_singleton] at hp4_list
    subst hp4_list
    have hl4 := lo_149_3 hm0 h4d hm3 hm7 heq hs_e hs3
    exact close_mono5 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 (by norm_num) (by norm_num) (by norm_num) h45 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 (gap_151_157 hp5) (by norm_num) (by norm_num)

private lemma elim_101_103 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 103 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 103 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 103, p3, p4, p5}) : False := by
  by_cases h3_cut : 167 ≤ p3
  · have h4_cut : 169 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    have h5_cut : 171 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 105 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 163 := (gap_163_167 hp3).resolve_right h3_cut
    have hp3_list := primes_105_163 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_101_103_107 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_103_109 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_103_113 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_103_127 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_103_131 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_103_137 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_103_139 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_103_149 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_103_151 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_103_157 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_103_163 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_101_107 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 107 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 107 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 107, p3, p4, p5}) : False := by
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 165 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    have h5_cut : 167 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 109 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 157 := (gap_157_163 hp3).resolve_right h3_cut
    have hp3_list := primes_109_157 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_101_107_109 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_107_113 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_107_127 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_107_131 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_107_137 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_107_139 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_107_149 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_107_151 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_107_157 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_101_109 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 109 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 109 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 109, p3, p4, p5}) : False := by
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 165 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    have h5_cut : 167 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 111 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 157 := (gap_157_163 hp3).resolve_right h3_cut
    have hp3_list := primes_111_157 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_101_109_113 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_109_127 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_109_131 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_109_137 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_109_139 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_109_149 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_109_151 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_109_157 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_101_113 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 113 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 113 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 113, p3, p4, p5}) : False := by
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 165 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    have h5_cut : 167 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 115 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 157 := (gap_157_163 hp3).resolve_right h3_cut
    have hp3_list := primes_115_157 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_101_113_127 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_113_131 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_113_137 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_113_139 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_113_149 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_113_151 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_113_157 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_101_127 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 127 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 127 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 127, p3, p4, p5}) : False := by
  by_cases h3_cut : 151 ≤ p3
  · have h4_cut : 153 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    have h5_cut : 155 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 129 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 149 := (gap_149_151 hp3).resolve_right h3_cut
    have hp3_list := primes_129_149 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl
    · exact elim_101_127_131 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_127_137 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_127_139 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_127_149 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_101_131 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 131 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 131 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 131, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 133 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 139 := (gap_139_149 hp3).resolve_right h3_cut
    have hp3_list := primes_133_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl
    · exact elim_101_131_137 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_131_139 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_101_137 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 137 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : 137 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 137, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hp3_lo : 139 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 139 := (gap_139_149 hp3).resolve_right h3_cut
    have hp3_list := primes_139_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_singleton] at hp3_list
    subst hp3_list
    exact elim_101_137_139 hm0 hm3 hm7 heq hs_e hs3 h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma elim_101_139 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 139 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (_hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (_h1d : 101 ∣ m) (_h2d : 139 ∣ m) (_h3d : p3 ∣ m) (_h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, 139, p3, p4, p5}) : False := by
  have h3_cut : 149 ≤ p3 := (gap_139_149 hp3).resolve_left (not_le_of_gt h23)
  have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
  have h5_cut : 153 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
  exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)

private lemma elim_p1_101 {m p2 p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 101 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 101 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {101, p2, p3, p4, p5}) : False := by
  by_cases h2_cut : 149 ≤ p2
  · have h3_cut : 151 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_cut h23) (by decide) hp3_o
    have h4_cut : 153 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    have h5_cut : 155 ≤ p5 := odd_ge_of_gt (lt_of_le_of_lt h4_cut h45) (by decide) hp5_o
    exact elim_upper_m5 hm0 heq (by norm_num) hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h2_cut h3_cut h4_cut h5_cut (by norm_num)
  · have hp2_lo : 103 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hp2_hi : p2 ≤ 139 := (gap_139_149 hp2).resolve_right h2_cut
    have hp2_list := primes_103_139 hp2_lo hp2_hi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
    rcases hp2_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_101_103 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_107 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_109 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_113 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_127 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_131 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_137 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf
    · exact elim_101_139 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf

private lemma primes_97_101 {q : ℕ} (h1 : 97 ≤ q) (h2 : q ≤ 101) (hq : q.Prime) :
    q ∈ ({97, 101} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

/-- Subcase `53 ≤ p1 ≤ 71` (`ω(m) = 5`): smallest prime factor in `{53, 59, 61, 67, 71}`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    (∀ p : ℕ, p.Prime → p ∣ m → 53 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 71) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `73 ≤ p1 ≤ 89` (`ω(m) = 5`): smallest prime factor in `{73, 79, 83, 89}`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    (∀ p : ℕ, p.Prime → p ∣ m → 73 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 89) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `p1 = 97` (`ω(m) = 5`): smallest prime factor is `97`. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    (∀ p : ℕ, p.Prime → p ∣ m → 97 ≤ p) →
    97 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 m hodd hc5 hge53 hle101 hm3 hm7 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, h12, h23, h34, h45, hp1, hp2, hp3, hp4, hp5, h1d, h2d, h3d, h4d, h5d, hpf⟩ :=
    omega5_decompose hm0 hc5
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp1_ge : 53 ≤ p1 := hge53 p1 hp1 h1d
  have hp1_le : p1 ≤ 101 := by
    obtain ⟨q, hqp, hqd, hq101⟩ := hle101
    have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl <;> linarith only [h12, h23, h34, h45, hq101]
  have hp1_o := hodd_p hp1 h1d; have hp2_o := hodd_p hp2 h2d; have hp3_o := hodd_p hp3 h3d
  have hp4_o := hodd_p hp4 h4d; have hp5_o := hodd_p hp5 h5d
  by_cases h71 : p1 ≤ 71
  · exact h1 m hodd hc5 hge53 ⟨p1, hp1, h1d, h71⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · have hp1_73 : 73 ≤ p1 := odd_ge_of_gt (Nat.lt_of_not_ge h71) (by decide) hp1_o
    have hge73 : ∀ p : ℕ, p.Prime → p ∣ m → 73 ≤ p := by
      intro p hpp hpd
      have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpd, hm0⟩
      rw [hpf] at hpm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
      rcases hpm with rfl | rfl | rfl | rfl | rfl
      · exact hp1_73
      · linarith only [hp1_73, h12]
      · linarith only [hp1_73, h12, h23]
      · linarith only [hp1_73, h12, h23, h34]
      · linarith only [hp1_73, h12, h23, h34, h45]
    by_cases h89 : p1 ≤ 89
    · exact h2 m hodd hc5 hge73 ⟨p1, hp1, h1d, h89⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
    · have hp1_97 : 97 ≤ p1 := by
        have h91 : 91 ≤ p1 := odd_ge_of_gt (Nat.lt_of_not_ge h89) (by decide) hp1_o
        by_contra hlt; push Not at hlt
        interval_cases p1 <;> first | exact absurd hp1_o (by decide) | exact absurd hp1 (by norm_num)
      have hp1_list := primes_97_101 hp1_97 hp1_le hp1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_list
      rcases hp1_list with h97 | rfl
      · have hge97 : ∀ p : ℕ, p.Prime → p ∣ m → 97 ≤ p := by
          intro p hpp hpd
          have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpd, hm0⟩
          rw [hpf] at hpm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
          rcases hpm with rfl | rfl | rfl | rfl | rfl
          · linarith only [h97]
          · linarith only [h97, h12]
          · linarith only [h97, h12, h23]
          · linarith only [h97, h12, h23, h34]
          · linarith only [h97, h12, h23, h34, h45]
        rw [h97] at h1d
        exact h3 m hodd hc5 hge97 h1d hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact elim_p1_101 hm0 hm3 hm7 heq hs_e hs3 h12 h23 h34 h45 hp2 hp3 hp4 hp5 hp2_o hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

