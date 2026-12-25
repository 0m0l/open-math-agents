import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3` (`ω(m) = 5, p1 = 97`)

Eliminates the entire remaining case `p1 = 97` (`ω(m) = 5`, odd `m`).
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

private lemma lo_std_2_m3 {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) (hp3 : p % 3 = 1)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he2 : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm0).mp (hm3 p hp hd hp3)
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_std_2_m7 {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) (hp7 : p % 7 = 2 ∨ p % 7 = 4)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he2 : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm0).mp (hm7 p hp hd hp7)
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma up_eq1 {m p : ℕ} (hp : p.Prime) (ha : m.factorization p = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) ≤ (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) := by
  rw [ha, mul_one, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  ring_nf; exact le_rfl

private lemma lo_gt1 {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) (hne : m.factorization p ≠ 1) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤
      p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization p := by omega
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma le_p2e_of_lt {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) :
    p - 1 ≤ p ^ (2 * m.factorization p) := by
  have h1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  exact le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by omega) p)

private lemma cm5_g {m p1 p2 p3 p4 p5 n1 d1 n2 d2 n3 d3 n4 d4 : ℕ}
    (Nlo Mup b1 b2 b3 b4 s1 s2 s3 s4 : ℕ)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5})
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hu1 : b1 * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ s1 * p1 ^ (2 * m.factorization p1))
    (hu2 : b2 * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ s2 * p2 ^ (2 * m.factorization p2))
    (hu3 : b3 * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ s3 * p3 ^ (2 * m.factorization p3))
    (hu4 : b4 * sigma 1 (p4 ^ (2 * m.factorization p4)) ≤ s4 * p4 ^ (2 * m.factorization p4))
    (hb1 : b1 ≤ p1 ^ (2 * m.factorization p1))
    (hb2 : b2 ≤ p2 ^ (2 * m.factorization p2))
    (hb3 : b3 ≤ p3 ^ (2 * m.factorization p3))
    (hb4 : b4 ≤ p4 ^ (2 * m.factorization p4))
    (hsplit : p5 ≤ Nlo ∨ Mup ≤ p5)
    (hchk : 0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ 0 < d4 ∧ 1 < Mup ∧
      27 * (d1 * d2 * d3 * d4 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * n4 * (Nlo ^ 2 + Nlo + 1)) ∧
      26 * (s1 * s2 * s3 * s4 * Mup) < 27 * (b1 * b2 * b3 * b4 * (Mup - 1))) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m5 hm0 hp1 hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he5 : 1 ≤ m.factorization p5 := hm_ge hp5 (by rw [hpf]; simp)
  rcases hchk with ⟨hd1, hd2, hd3, hd4, hM1, hr_lo, hr_up⟩
  rcases hsplit with hlo | hup
  · have hl5 := lo_mono hp5 he5 hlo
    have hL := lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5
    rw [← hmsq, ← hs0] at hL
    have hNlo : 0 < Nlo := lt_of_lt_of_le hp5.pos hlo
    exact elim_lower27 (by positivity) heq hm0 hL hr_lo
  · have hu5 := up_mono (e := m.factorization p5) hp5 hM1 hup
    have hU := up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5
    rw [← hmsq, ← hs0] at hU
    have h5l : Mup - 1 < p5 ^ (2 * m.factorization p5) :=
      lt_of_lt_of_le (Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one (le_of_lt hM1)) Nat.zero_lt_one)
        (le_trans hup (Nat.le_self_pow (by omega) p5))
    have h14 : b1 * b2 * b3 * b4 ≤ p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3) hb4
    have hDm : b1 * b2 * b3 * b4 * (Mup - 1) < m ^ 2 := by
      rw [hmsq]
      have h14_pos : 0 < p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
          p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) := by
        have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; positivity
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h14) (Nat.mul_lt_mul_of_pos_left h5l h14_pos)
    exact elim_upper27 heq hm0 hDm hU hr_up

private lemma c4 {m p1 p2 p3 p4 p5 n1 d1 n2 d2 n3 d3 n4 d4 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp5 : p5.Prime)
    (h45 : p4 < p5)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5})
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ 0 < d4 ∧
      27 * (d1 * d2 * d3 * d4 * 1) ≤ 26 * (n1 * n2 * n3 * n4 * 1)) : False :=
  close_lo4 hm0 heq hchk.1 hchk.2.1 hchk.2.2.1 hchk.2.2.2.1 hp5
    hchk.2.2.2.2.1 hchk.2.2.2.2.2.1 hchk.2.2.2.2.2.2.1 h45 hpf
    hchk.2.2.2.2.2.2.2.1 hchk.2.2.2.2.2.2.2.2.1 hchk.2.2.2.2.2.2.2.2.2.1 hchk.2.2.2.2.2.2.2.2.2.2.1
    hl1 hl2 hl3 hl4 hchk.2.2.2.2.2.2.2.2.2.2.2

private lemma cm5 {m p1 p2 p3 p4 p5 n1 d1 n2 d2 n3 d3 n4 d4 : ℕ}
    (Nlo Mup : ℕ)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp5 : p5.Prime) (h45 : p4 < p5)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5})
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hsplit : p5 ≤ Nlo ∨ Mup ≤ p5)
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ 0 < d4 ∧ 1 < p1 ∧ 1 < p2 ∧ 1 < p3 ∧ 1 < p4 ∧ 1 < Mup ∧
      27 * (d1 * d2 * d3 * d4 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * n4 * (Nlo ^ 2 + Nlo + 1)) ∧
      26 * (p1 * p2 * p3 * p4 * Mup) < 27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (Mup - 1))) : False := by
  rcases hchk with ⟨hp1, hp2, hp3, hp4, h12, h23, h34, hd1, hd2, hd3, hd4, h1_1, h2_1, h3_1, h4_1, hM1, hr_lo, hr_up⟩
  exact close_mono5 Nlo Mup hm0 heq hp1 hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf
    hd1 hd2 hd3 hd4 h1_1 h2_1 h3_1 h4_1 hM1 hl1 hl2 hl3 hl4 hsplit hr_lo hr_up

private lemma c_lo3 {m p1 p2 p3 p4 p5 n1 d1 n2 d2 n3 d3 : ℕ}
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

private lemma gp_137_139 {q : ℕ} (hq : q.Prime) : q ≤ 137 ∨ 139 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_139_149 {q : ℕ} (hq : q.Prime) : q ≤ 139 ∨ 149 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_149_151 {q : ℕ} (hq : q.Prime) : q ≤ 149 ∨ 151 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_151_157 {q : ℕ} (hq : q.Prime) : q ≤ 151 ∨ 157 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_157_163 {q : ℕ} (hq : q.Prime) : q ≤ 157 ∨ 163 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_163_167 {q : ℕ} (hq : q.Prime) : q ≤ 163 ∨ 167 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_167_173 {q : ℕ} (hq : q.Prime) : q ≤ 167 ∨ 173 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_173_179 {q : ℕ} (hq : q.Prime) : q ≤ 173 ∨ 179 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_179_181 {q : ℕ} (hq : q.Prime) : q ≤ 179 ∨ 181 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_181_191 {q : ℕ} (hq : q.Prime) : q ≤ 181 ∨ 191 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_191_193 {q : ℕ} (hq : q.Prime) : q ≤ 191 ∨ 193 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_193_197 {q : ℕ} (hq : q.Prime) : q ≤ 193 ∨ 197 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_197_199 {q : ℕ} (hq : q.Prime) : q ≤ 197 ∨ 199 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_199_211 {q : ℕ} (hq : q.Prime) : q ≤ 199 ∨ 211 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_211_223 {q : ℕ} (hq : q.Prime) : q ≤ 211 ∨ 223 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_223_227 {q : ℕ} (hq : q.Prime) : q ≤ 223 ∨ 227 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_227_229 {q : ℕ} (hq : q.Prime) : q ≤ 227 ∨ 229 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_229_233 {q : ℕ} (hq : q.Prime) : q ≤ 229 ∨ 233 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_233_239 {q : ℕ} (hq : q.Prime) : q ≤ 233 ∨ 239 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_239_241 {q : ℕ} (hq : q.Prime) : q ≤ 239 ∨ 241 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_241_251 {q : ℕ} (hq : q.Prime) : q ≤ 241 ∨ 251 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_251_257 {q : ℕ} (hq : q.Prime) : q ≤ 251 ∨ 257 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_257_263 {q : ℕ} (hq : q.Prime) : q ≤ 257 ∨ 263 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_263_269 {q : ℕ} (hq : q.Prime) : q ≤ 263 ∨ 269 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_269_271 {q : ℕ} (hq : q.Prime) : q ≤ 269 ∨ 271 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_271_277 {q : ℕ} (hq : q.Prime) : q ≤ 271 ∨ 277 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_277_281 {q : ℕ} (hq : q.Prime) : q ≤ 277 ∨ 281 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_281_283 {q : ℕ} (hq : q.Prime) : q ≤ 281 ∨ 283 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_283_293 {q : ℕ} (hq : q.Prime) : q ≤ 283 ∨ 293 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_293_307 {q : ℕ} (hq : q.Prime) : q ≤ 293 ∨ 307 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_307_311 {q : ℕ} (hq : q.Prime) : q ≤ 307 ∨ 311 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_311_313 {q : ℕ} (hq : q.Prime) : q ≤ 311 ∨ 313 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_313_317 {q : ℕ} (hq : q.Prime) : q ≤ 313 ∨ 317 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_317_331 {q : ℕ} (hq : q.Prime) : q ≤ 317 ∨ 331 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_331_337 {q : ℕ} (hq : q.Prime) : q ≤ 331 ∨ 337 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_337_347 {q : ℕ} (hq : q.Prime) : q ≤ 337 ∨ 347 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_347_349 {q : ℕ} (hq : q.Prime) : q ≤ 347 ∨ 349 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_349_353 {q : ℕ} (hq : q.Prime) : q ≤ 349 ∨ 353 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_353_359 {q : ℕ} (hq : q.Prime) : q ≤ 353 ∨ 359 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_359_367 {q : ℕ} (hq : q.Prime) : q ≤ 359 ∨ 367 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_367_373 {q : ℕ} (hq : q.Prime) : q ≤ 367 ∨ 373 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_373_379 {q : ℕ} (hq : q.Prime) : q ≤ 373 ∨ 379 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_379_383 {q : ℕ} (hq : q.Prime) : q ≤ 379 ∨ 383 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_383_389 {q : ℕ} (hq : q.Prime) : q ≤ 383 ∨ 389 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_389_397 {q : ℕ} (hq : q.Prime) : q ≤ 389 ∨ 397 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_397_401 {q : ℕ} (hq : q.Prime) : q ≤ 397 ∨ 401 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_401_409 {q : ℕ} (hq : q.Prime) : q ≤ 401 ∨ 409 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_409_419 {q : ℕ} (hq : q.Prime) : q ≤ 409 ∨ 419 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_419_421 {q : ℕ} (hq : q.Prime) : q ≤ 419 ∨ 421 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_421_431 {q : ℕ} (hq : q.Prime) : q ≤ 421 ∨ 431 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_433_439 {q : ℕ} (hq : q.Prime) : q ≤ 433 ∨ 439 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_443_449 {q : ℕ} (hq : q.Prime) : q ≤ 443 ∨ 449 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_449_457 {q : ℕ} (hq : q.Prime) : q ≤ 449 ∨ 457 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_463_467 {q : ℕ} (hq : q.Prime) : q ≤ 463 ∨ 467 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_467_479 {q : ℕ} (hq : q.Prime) : q ≤ 467 ∨ 479 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_479_487 {q : ℕ} (hq : q.Prime) : q ≤ 479 ∨ 487 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_487_491 {q : ℕ} (hq : q.Prime) : q ≤ 487 ∨ 491 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_491_499 {q : ℕ} (hq : q.Prime) : q ≤ 491 ∨ 499 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_499_503 {q : ℕ} (hq : q.Prime) : q ≤ 499 ∨ 503 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_509_521 {q : ℕ} (hq : q.Prime) : q ≤ 509 ∨ 521 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_523_541 {q : ℕ} (hq : q.Prime) : q ≤ 523 ∨ 541 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_541_547 {q : ℕ} (hq : q.Prime) : q ≤ 541 ∨ 547 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_547_557 {q : ℕ} (hq : q.Prime) : q ≤ 547 ∨ 557 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_563_569 {q : ℕ} (hq : q.Prime) : q ≤ 563 ∨ 569 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_599_601 {q : ℕ} (hq : q.Prime) : q ≤ 599 ∨ 601 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_601_607 {q : ℕ} (hq : q.Prime) : q ≤ 601 ∨ 607 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_607_613 {q : ℕ} (hq : q.Prime) : q ≤ 607 ∨ 613 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_619_631 {q : ℕ} (hq : q.Prime) : q ≤ 619 ∨ 631 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_631_641 {q : ℕ} (hq : q.Prime) : q ≤ 631 ∨ 641 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_643_647 {q : ℕ} (hq : q.Prime) : q ≤ 643 ∨ 647 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_659_661 {q : ℕ} (hq : q.Prime) : q ≤ 659 ∨ 661 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_661_673 {q : ℕ} (hq : q.Prime) : q ≤ 661 ∨ 673 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_677_683 {q : ℕ} (hq : q.Prime) : q ≤ 677 ∨ 683 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_691_701 {q : ℕ} (hq : q.Prime) : q ≤ 691 ∨ 701 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_709_719 {q : ℕ} (hq : q.Prime) : q ≤ 709 ∨ 719 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_727_733 {q : ℕ} (hq : q.Prime) : q ≤ 727 ∨ 733 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_757_761 {q : ℕ} (hq : q.Prime) : q ≤ 757 ∨ 761 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_761_769 {q : ℕ} (hq : q.Prime) : q ≤ 761 ∨ 769 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_773_787 {q : ℕ} (hq : q.Prime) : q ≤ 773 ∨ 787 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_823_827 {q : ℕ} (hq : q.Prime) : q ≤ 823 ∨ 827 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_829_839 {q : ℕ} (hq : q.Prime) : q ≤ 829 ∨ 839 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_839_853 {q : ℕ} (hq : q.Prime) : q ≤ 839 ∨ 853 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_887_907 {q : ℕ} (hq : q.Prime) : q ≤ 887 ∨ 907 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_919_929 {q : ℕ} (hq : q.Prime) : q ≤ 919 ∨ 929 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_929_937 {q : ℕ} (hq : q.Prime) : q ≤ 929 ∨ 937 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_971_977 {q : ℕ} (hq : q.Prime) : q ≤ 971 ∨ 977 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_983_991 {q : ℕ} (hq : q.Prime) : q ≤ 983 ∨ 991 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1009_1013 {q : ℕ} (hq : q.Prime) : q ≤ 1009 ∨ 1013 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1063_1069 {q : ℕ} (hq : q.Prime) : q ≤ 1063 ∨ 1069 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1103_1109 {q : ℕ} (hq : q.Prime) : q ≤ 1103 ∨ 1109 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1129_1151 {q : ℕ} (hq : q.Prime) : q ≤ 1129 ∨ 1151 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1153_1163 {q : ℕ} (hq : q.Prime) : q ≤ 1153 ∨ 1163 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1201_1213 {q : ℕ} (hq : q.Prime) : q ≤ 1201 ∨ 1213 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1217_1223 {q : ℕ} (hq : q.Prime) : q ≤ 1217 ∨ 1223 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1223_1229 {q : ℕ} (hq : q.Prime) : q ≤ 1223 ∨ 1229 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1327_1361 {q : ℕ} (hq : q.Prime) : q ≤ 1327 ∨ 1361 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1399_1409 {q : ℕ} (hq : q.Prime) : q ≤ 1399 ∨ 1409 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1571_1579 {q : ℕ} (hq : q.Prime) : q ≤ 1571 ∨ 1579 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1579_1583 {q : ℕ} (hq : q.Prime) : q ≤ 1579 ∨ 1583 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1753_1759 {q : ℕ} (hq : q.Prime) : q ≤ 1753 ∨ 1759 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1811_1823 {q : ℕ} (hq : q.Prime) : q ≤ 1811 ∨ 1823 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1823_1831 {q : ℕ} (hq : q.Prime) : q ≤ 1823 ∨ 1831 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1999_2003 {q : ℕ} (hq : q.Prime) : q ≤ 1999 ∨ 2003 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2213_2221 {q : ℕ} (hq : q.Prime) : q ≤ 2213 ∨ 2221 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2659_2663 {q : ℕ} (hq : q.Prime) : q ≤ 2659 ∨ 2663 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2663_2671 {q : ℕ} (hq : q.Prime) : q ≤ 2663 ∨ 2671 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2887_2897 {q : ℕ} (hq : q.Prime) : q ≤ 2887 ∨ 2897 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2897_2903 {q : ℕ} (hq : q.Prime) : q ≤ 2897 ∨ 2903 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3061_3067 {q : ℕ} (hq : q.Prime) : q ≤ 3061 ∨ 3067 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3259_3271 {q : ℕ} (hq : q.Prime) : q ≤ 3259 ∨ 3271 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3271_3299 {q : ℕ} (hq : q.Prime) : q ≤ 3271 ∨ 3299 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_7499_7507 {q : ℕ} (hq : q.Prime) : q ≤ 7499 ∨ 7507 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_7559_7561 {q : ℕ} (hq : q.Prime) : q ≤ 7559 ∨ 7561 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_104399_104417 {q : ℕ} (hq : q.Prime) : q ≤ 104399 ∨ 104417 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_109481_109507 {q : ℕ} (hq : q.Prime) : q ≤ 109481 ∨ 109507 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_116177_116189 {q : ℕ} (hq : q.Prime) : q ≤ 116177 ∨ 116189 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_122509_122527 {q : ℕ} (hq : q.Prime) : q ≤ 122509 ∨ 122527 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma psl_99_118 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 118) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_119_137 {q : ℕ} (h1 : 119 ≤ q) (h2 : q ≤ 137) (hq : q.Prime) :
    q ∈ ({127, 131, 137} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_99_137 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 137) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113, 127, 131, 137} : Finset ℕ) := by
  by_cases hm : q ≤ 118
  · have h := psl_99_118 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_119_137 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_103_133 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 133) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_134_163 {q : ℕ} (h1 : 134 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_103_163 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  by_cases hm : q ≤ 133
  · have h := psl_103_133 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_134_163 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_105_134 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 134) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_135_163 {q : ℕ} (h1 : 135 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_105_163 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  by_cases hm : q ≤ 134
  · have h := psl_105_134 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_135_163 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_105_124 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 124) (hq : q.Prime) :
    q ∈ ({107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_125_143 {q : ℕ} (h1 : 125 ≤ q) (h2 : q ≤ 143) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_105_143 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 143) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  by_cases hm : q ≤ 124
  · have h := psl_105_124 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_125_143 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_144_162 {q : ℕ} (h1 : 144 ≤ q) (h2 : q ≤ 162) (hq : q.Prime) :
    q ∈ ({149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_163_181 {q : ℕ} (h1 : 163 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_144_181 {q : ℕ} (h1 : 144 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 162
  · have h := psl_144_162 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_163_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_105_181 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 143
  · have h := psl_105_143 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_144_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_182_200 {q : ℕ} (h1 : 182 ≤ q) (h2 : q ≤ 200) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_201_219 {q : ℕ} (h1 : 201 ≤ q) (h2 : q ≤ 219) (hq : q.Prime) :
    q ∈ ({211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_182_219 {q : ℕ} (h1 : 182 ≤ q) (h2 : q ≤ 219) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211} : Finset ℕ) := by
  by_cases hm : q ≤ 200
  · have h := psl_182_200 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_201_219 (by linarith only [hm]) h2 hq; simp only [Finset.mem_singleton] at h; subst h; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_220_238 {q : ℕ} (h1 : 220 ≤ q) (h2 : q ≤ 238) (hq : q.Prime) :
    q ∈ ({223, 227, 229, 233} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_239_257 {q : ℕ} (h1 : 239 ≤ q) (h2 : q ≤ 257) (hq : q.Prime) :
    q ∈ ({239, 241, 251, 257} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_220_257 {q : ℕ} (h1 : 220 ≤ q) (h2 : q ≤ 257) (hq : q.Prime) :
    q ∈ ({223, 227, 229, 233, 239, 241, 251, 257} : Finset ℕ) := by
  by_cases hm : q ≤ 238
  · have h := psl_220_238 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_239_257 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_182_257 {q : ℕ} (h1 : 182 ≤ q) (h2 : q ≤ 257) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257} : Finset ℕ) := by
  by_cases hm : q ≤ 219
  · have h := psl_182_219 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_220_257 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_105_257 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 257) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257} : Finset ℕ) := by
  by_cases hm : q ≤ 181
  · have h := psl_105_181 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_182_257 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_109_133 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 133) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_134_157 {q : ℕ} (h1 : 134 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_109_157 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 133
  · have h := psl_109_133 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_134_157 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_109_141 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 141) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_142_174 {q : ℕ} (h1 : 142 ≤ q) (h2 : q ≤ 174) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_109_174 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 174) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 141
  · have h := psl_109_141 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_142_174 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_175_207 {q : ℕ} (h1 : 175 ≤ q) (h2 : q ≤ 207) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_208_239 {q : ℕ} (h1 : 208 ≤ q) (h2 : q ≤ 239) (hq : q.Prime) :
    q ∈ ({211, 223, 227, 229, 233, 239} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_175_239 {q : ℕ} (h1 : 175 ≤ q) (h2 : q ≤ 239) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ) := by
  by_cases hm : q ≤ 207
  · have h := psl_175_207 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_208_239 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_109_239 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 239) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ) := by
  by_cases hm : q ≤ 174
  · have h := psl_109_174 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_175_239 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_109_142 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 142) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_143_175 {q : ℕ} (h1 : 143 ≤ q) (h2 : q ≤ 175) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_109_175 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 175) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 142
  · have h := psl_109_142 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_143_175 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_176_208 {q : ℕ} (h1 : 176 ≤ q) (h2 : q ≤ 208) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_209_241 {q : ℕ} (h1 : 209 ≤ q) (h2 : q ≤ 241) (hq : q.Prime) :
    q ∈ ({211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_176_241 {q : ℕ} (h1 : 176 ≤ q) (h2 : q ≤ 241) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  by_cases hm : q ≤ 208
  · have h := psl_176_208 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_209_241 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_109_241 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 241) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241} : Finset ℕ) := by
  by_cases hm : q ≤ 175
  · have h := psl_109_175 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_176_241 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_111_134 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 134) (hq : q.Prime) :
    q ∈ ({113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_135_157 {q : ℕ} (h1 : 135 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_111_157 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 134
  · have h := psl_111_134 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_135_157 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_111_140 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 140) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_141_169 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 169) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_111_169 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 169) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  by_cases hm : q ≤ 140
  · have h := psl_111_140 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_141_169 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_170_198 {q : ℕ} (h1 : 170 ≤ q) (h2 : q ≤ 198) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_199_227 {q : ℕ} (h1 : 199 ≤ q) (h2 : q ≤ 227) (hq : q.Prime) :
    q ∈ ({199, 211, 223, 227} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_170_227 {q : ℕ} (h1 : 170 ≤ q) (h2 : q ≤ 227) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199, 211, 223, 227} : Finset ℕ) := by
  by_cases hm : q ≤ 198
  · have h := psl_170_198 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_199_227 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_111_227 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 227) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227} : Finset ℕ) := by
  by_cases hm : q ≤ 169
  · have h := psl_111_169 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_170_227 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_111_141 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 141) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_142_172 {q : ℕ} (h1 : 142 ≤ q) (h2 : q ≤ 172) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_111_172 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 172) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  by_cases hm : q ≤ 141
  · have h := psl_111_141 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_142_172 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_173_203 {q : ℕ} (h1 : 173 ≤ q) (h2 : q ≤ 203) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_204_233 {q : ℕ} (h1 : 204 ≤ q) (h2 : q ≤ 233) (hq : q.Prime) :
    q ∈ ({211, 223, 227, 229, 233} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_173_233 {q : ℕ} (h1 : 173 ≤ q) (h2 : q ≤ 233) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233} : Finset ℕ) := by
  by_cases hm : q ≤ 203
  · have h := psl_173_203 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_204_233 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_111_233 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 233) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233} : Finset ℕ) := by
  by_cases hm : q ≤ 172
  · have h := psl_111_172 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_173_233 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_111_143 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 143) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_144_175 {q : ℕ} (h1 : 144 ≤ q) (h2 : q ≤ 175) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_111_175 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 175) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 143
  · have h := psl_111_143 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_144_175 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_176_207 {q : ℕ} (h1 : 176 ≤ q) (h2 : q ≤ 207) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_176_239 {q : ℕ} (h1 : 176 ≤ q) (h2 : q ≤ 239) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ) := by
  by_cases hm : q ≤ 207
  · have h := psl_176_207 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_208_239 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_111_239 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 239) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ) := by
  by_cases hm : q ≤ 175
  · have h := psl_111_175 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_176_239 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_115_136 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 136) (hq : q.Prime) :
    q ∈ ({127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_137_157 {q : ℕ} (h1 : 137 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_115_157 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 136
  · have h := psl_115_136 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_137_157 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_158_178 {q : ℕ} (h1 : 158 ≤ q) (h2 : q ≤ 178) (hq : q.Prime) :
    q ∈ ({163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_179_199 {q : ℕ} (h1 : 179 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_158_199 {q : ℕ} (h1 : 158 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 178
  · have h := psl_158_178 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_179_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_115_199 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 157
  · have h := psl_115_157 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_158_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_115_139 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_140_163 {q : ℕ} (h1 : 140 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_115_163 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  by_cases hm : q ≤ 139
  · have h := psl_115_139 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_140_163 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_164_187 {q : ℕ} (h1 : 164 ≤ q) (h2 : q ≤ 187) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_188_211 {q : ℕ} (h1 : 188 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_164_211 {q : ℕ} (h1 : 164 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  by_cases hm : q ≤ 187
  · have h := psl_164_187 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_188_211 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_115_211 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  by_cases hm : q ≤ 163
  · have h := psl_115_163 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_164_211 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_115_143 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 143) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_144_171 {q : ℕ} (h1 : 144 ≤ q) (h2 : q ≤ 171) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_115_171 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 171) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  by_cases hm : q ≤ 143
  · have h := psl_115_143 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_144_171 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_172_199 {q : ℕ} (h1 : 172 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_200_227 {q : ℕ} (h1 : 200 ≤ q) (h2 : q ≤ 227) (hq : q.Prime) :
    q ∈ ({211, 223, 227} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_172_227 {q : ℕ} (h1 : 172 ≤ q) (h2 : q ≤ 227) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199, 211, 223, 227} : Finset ℕ) := by
  by_cases hm : q ≤ 199
  · have h := psl_172_199 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_200_227 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_115_227 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 227) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227} : Finset ℕ) := by
  by_cases hm : q ≤ 171
  · have h := psl_115_171 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_172_227 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_144_172 {q : ℕ} (h1 : 144 ≤ q) (h2 : q ≤ 172) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_115_172 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 172) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  by_cases hm : q ≤ 143
  · have h := psl_115_143 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_144_172 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_173_201 {q : ℕ} (h1 : 173 ≤ q) (h2 : q ≤ 201) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_202_229 {q : ℕ} (h1 : 202 ≤ q) (h2 : q ≤ 229) (hq : q.Prime) :
    q ∈ ({211, 223, 227, 229} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_173_229 {q : ℕ} (h1 : 173 ≤ q) (h2 : q ≤ 229) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229} : Finset ℕ) := by
  by_cases hm : q ≤ 201
  · have h := psl_173_201 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_202_229 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_115_229 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 229) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229} : Finset ℕ) := by
  by_cases hm : q ≤ 172
  · have h := psl_115_172 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_173_229 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_129_149 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 149) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_129_155 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 155) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_156_181 {q : ℕ} (h1 : 156 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_129_181 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 155
  · have h := psl_129_155 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_156_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_129_161 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 161) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_162_193 {q : ℕ} (h1 : 162 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181, 191, 193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_129_193 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193} : Finset ℕ) := by
  by_cases hm : q ≤ 161
  · have h := psl_129_161 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_162_193 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_129_163 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_164_197 {q : ℕ} (h1 : 164 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181, 191, 193, 197} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_129_197 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197} : Finset ℕ) := by
  by_cases hm : q ≤ 163
  · have h := psl_129_163 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_164_197 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_129_164 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 164) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_165_199 {q : ℕ} (h1 : 165 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_129_199 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 164
  · have h := psl_129_164 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_165_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_133_149 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 149) (hq : q.Prime) :
    q ∈ ({137, 139, 149} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_133_163 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_133_156 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 156) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_157_179 {q : ℕ} (h1 : 157 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_133_179 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179} : Finset ℕ) := by
  by_cases hm : q ≤ 156
  · have h := psl_133_156 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_157_179 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_133_157 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_158_181 {q : ℕ} (h1 : 158 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_133_181 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 157
  · have h := psl_133_157 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_158_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_133_162 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 162) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_163_191 {q : ℕ} (h1 : 163 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181, 191} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_133_191 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191} : Finset ℕ) := by
  by_cases hm : q ≤ 162
  · have h := psl_133_162 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_163_191 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_133_165 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 165) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_166_197 {q : ℕ} (h1 : 166 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181, 191, 193, 197} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_133_197 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197} : Finset ℕ) := by
  by_cases hm : q ≤ 165
  · have h := psl_133_165 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_166_197 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_133_166 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 166) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_167_199 {q : ℕ} (h1 : 167 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_133_199 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 166
  · have h := psl_133_166 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_167_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_139_139 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 139) (_hq : q.Prime) :
    q ∈ ({139} : Finset ℕ) := by
  rw [Nat.le_antisymm h2 h1]; simp

private lemma psl_139_157 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_139_163 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_139_173 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_139_159 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 159) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_160_179 {q : ℕ} (h1 : 160 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_139_179 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173, 179} : Finset ℕ) := by
  by_cases hm : q ≤ 159
  · have h := psl_139_159 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_160_179 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_139_160 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 160) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_161_181 {q : ℕ} (h1 : 161 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_139_181 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 160
  · have h := psl_139_160 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_161_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_139_165 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 165) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_166_191 {q : ℕ} (h1 : 166 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181, 191} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_139_191 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173, 179, 181, 191} : Finset ℕ) := by
  by_cases hm : q ≤ 165
  · have h := psl_139_165 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_166_191 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_139_168 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 168) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_169_197 {q : ℕ} (h1 : 169 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_139_197 {q : ℕ} (h1 : 139 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197} : Finset ℕ) := by
  by_cases hm : q ≤ 168
  · have h := psl_139_168 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_169_197 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_141_151 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_141_157 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_141_173 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_141_160 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 160) (hq : q.Prime) :
    q ∈ ({149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_161_179 {q : ℕ} (h1 : 161 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_141_179 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173, 179} : Finset ℕ) := by
  by_cases hm : q ≤ 160
  · have h := psl_141_160 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_161_179 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_141_161 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 161) (hq : q.Prime) :
    q ∈ ({149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_162_181 {q : ℕ} (h1 : 162 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_141_181 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 161
  · have h := psl_141_161 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_162_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_141_166 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 166) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_167_191 {q : ℕ} (h1 : 167 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({167, 173, 179, 181, 191} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_141_191 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173, 179, 181, 191} : Finset ℕ) := by
  by_cases hm : q ≤ 166
  · have h := psl_141_166 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_167_191 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_141_167 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_168_193 {q : ℕ} (h1 : 168 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_141_193 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173, 179, 181, 191, 193} : Finset ℕ) := by
  by_cases hm : q ≤ 167
  · have h := psl_141_167 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := psl_168_193 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma psl_151_151 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 151) (_hq : q.Prime) :
    q ∈ ({151} : Finset ℕ) := by
  rw [Nat.le_antisymm h2 h1]; simp

private lemma psl_151_167 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_151_173 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_151_179 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167, 173, 179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_151_181 {q : ℕ} (h1 : 151 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_153_163 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({157, 163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_153_167 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_153_173 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_153_179 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_153_181 {q : ℕ} (h1 : 153 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_159_163 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 163) (hq : q.Prime) :
    q ∈ ({163} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_159_167 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_159_173 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_159_179 {q : ℕ} (h1 : 159 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_165_167 {q : ℕ} (h1 : 165 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_165_173 {q : ℕ} (h1 : 165 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private abbrev HBads (m : ℕ) : Prop :=
  ¬ 3 ∣ sigma 1 (m ^ 2) ∧ ¬ 5 ∣ sigma 1 (m ^ 2) ∧ ¬ 7 ∣ sigma 1 (m ^ 2) ∧ ¬ 17 ∣ sigma 1 (m ^ 2) ∧ ¬ 19 ∣ sigma 1 (m ^ 2) ∧ ¬ 29 ∣ sigma 1 (m ^ 2) ∧ ¬ 31 ∣ sigma 1 (m ^ 2) ∧ ¬ 41 ∣ sigma 1 (m ^ 2) ∧ ¬ 43 ∣ sigma 1 (m ^ 2) ∧ ¬ 53 ∣ sigma 1 (m ^ 2) ∧ ¬ 67 ∣ sigma 1 (m ^ 2)

private lemma lo_97_8 {m : ℕ} (hm0 : m ≠ 0) (hd : 97 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97)) := by
  have hsq : 97 ^ 2 ∣ m := hm3 97 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 97 := ((by norm_num : Nat.Prime 97).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 97 := by
    by_contra hlt
    have heqk : m.factorization 97 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (97 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 97 := by
    by_contra hlt
    have heqk : m.factorization 97 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (97 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 97 := by
    by_contra hlt
    have heqk : m.factorization 97 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (97 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 97 := by
    by_contra hlt
    have heqk : m.factorization 97 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 89 ∣ sigma 1 (97 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 89 (by norm_num) (by norm_num) euler_bad_89 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 97 := by
    by_contra hlt
    have heqk : m.factorization 97 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 53 ∣ sigma 1 (97 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 97 := by
    by_contra hlt
    have heqk : m.factorization 97 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 3 ∣ sigma 1 (97 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 97) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_107_6 {m : ℕ} (hm0 : m ≠ 0) (hd : 107 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107)) := by
  have hsq : 107 ^ 2 ∣ m := hm7 107 (by norm_num) hd (by decide)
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
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 107 := by
    by_contra hlt
    have heqk : m.factorization 107 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (107 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 107 := by
    by_contra hlt
    have heqk : m.factorization 107 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (107 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 107) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_109_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 109 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109)) := by
  have hsq : 109 ^ 2 ∣ m := hm3 109 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 109 := ((by norm_num : Nat.Prime 109).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 109 := by
    by_contra hlt
    have heqk : m.factorization 109 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (109 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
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
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 109) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_137_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 137 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hbads : HBads m) :
    6660472840687 * 137 ^ (2 * m.factorization 137) ≤ 6611856250609 * sigma 1 (137 ^ (2 * m.factorization 137)) := by
  have hsq : 137 ^ 2 ∣ m := hm7 137 (by norm_num) hd (by decide)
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
    (hbads : HBads m) :
    52397831856399875954504761 * 139 ^ (2 * m.factorization 139) ≤ 52020869037289085480011921 * sigma 1 (139 ^ (2 * m.factorization 139)) := by
  have hsq : 139 ^ 2 ∣ m := hm3 139 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 139 := ((by norm_num : Nat.Prime 139).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 139 := by
    by_contra hlt
    have heqk : m.factorization 139 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (139 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 139 := by
    by_contra hlt
    have heqk : m.factorization 139 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (139 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 139 := by
    by_contra hlt
    have heqk : m.factorization 139 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (139 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 139 := by
    by_contra hlt
    have heqk : m.factorization 139 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 199 ∣ sigma 1 (139 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 199 (by norm_num) (by norm_num) euler_bad_199 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 139) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_151_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 151 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    11932937665657 * 151 ^ (2 * m.factorization 151) ≤ 11853911588401 * sigma 1 (151 ^ (2 * m.factorization 151)) := by
  have hsq : 151 ^ 2 ∣ m := hm3 151 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 151 := ((by norm_num : Nat.Prime 151).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 151 := by
    by_contra hlt
    have heqk : m.factorization 151 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (151 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 151) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_157_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 157 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    15072072291907 * 157 ^ (2 * m.factorization 157) ≤ 14976071831449 * sigma 1 (157 ^ (2 * m.factorization 157)) := by
  have hsq : 157 ^ 2 ∣ m := hm3 157 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 157 := ((by norm_num : Nat.Prime 157).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 157 := by
    by_contra hlt
    have heqk : m.factorization 157 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (157 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 157), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 157) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_163_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 163 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    18871143464293 * 163 ^ (2 * m.factorization 163) ≤ 18755369578009 * sigma 1 (163 ^ (2 * m.factorization 163)) := by
  have hsq : 163 ^ 2 ∣ m := hm3 163 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 163 := ((by norm_num : Nat.Prime 163).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 163 := by
    by_contra hlt
    have heqk : m.factorization 163 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (163 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 163), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 163) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_181_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 181 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    37948255718327680635911 * 181 ^ (2 * m.factorization 181) ≤ 37738596846955704499801 * sigma 1 (181 ^ (2 * m.factorization 181)) := by
  have hsq : 181 ^ 2 ∣ m := hm3 181 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 181 := ((by norm_num : Nat.Prime 181).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 181 := by
    by_contra hlt
    have heqk : m.factorization 181 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (181 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 181 := by
    by_contra hlt
    have heqk : m.factorization 181 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (181 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 181 := by
    by_contra hlt
    have heqk : m.factorization 181 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (181 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 181) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_191_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 191 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    64955127378814706256961 * 191 ^ (2 * m.factorization 191) ≤ 64615048177878503606401 * sigma 1 (191 ^ (2 * m.factorization 191)) := by
  have hsq : 191 ^ 2 ∣ m := hm7 191 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 191 := ((by norm_num : Nat.Prime 191).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 191 := by
    by_contra hlt
    have heqk : m.factorization 191 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (191 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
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
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 191) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_197_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 197 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    1513822861 * 197 ^ (2 * m.factorization 197) ≤ 1506138481 * sigma 1 (197 ^ (2 * m.factorization 197)) := by
  have he1 : 1 ≤ m.factorization 197 := ((by norm_num : Nat.Prime 197).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 197 := by
    by_contra hlt
    have heqk : m.factorization 197 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (197 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 197) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_211_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 211 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    175746916309386111838061 * 211 ^ (2 * m.factorization 211) ≤ 174913992535407978606601 * sigma 1 (211 ^ (2 * m.factorization 211)) := by
  have hsq : 211 ^ 2 ∣ m := hm3 211 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 211 := ((by norm_num : Nat.Prime 211).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 211 := by
    by_contra hlt
    have heqk : m.factorization 211 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (211 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 211 := by
    by_contra hlt
    have heqk : m.factorization 211 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (211 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 211 := by
    by_contra hlt
    have heqk : m.factorization 211 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (211 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 211) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_223_8 {m : ℕ} (hm0 : m ≠ 0) (hd : 223 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    37569005369139820453037826654141610241 * 223 ^ (2 * m.factorization 223) ≤ 37400534493045023051903127879907791361 * sigma 1 (223 ^ (2 * m.factorization 223)) := by
  have hsq : 223 ^ 2 ∣ m := hm3 223 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 223 := ((by norm_num : Nat.Prime 223).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (223 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (223 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (223 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (223 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 79 ∣ sigma 1 (223 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 3 ∣ sigma 1 (223 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 223) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_233_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 233 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    473616851514269191862563 * 233 ^ (2 * m.factorization 233) ≤ 471584161164422542970449 * sigma 1 (233 ^ (2 * m.factorization 233)) := by
  have hsq : 233 ^ 2 ∣ m := hm7 233 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 233 := ((by norm_num : Nat.Prime 233).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 233 := by
    by_contra hlt
    have heqk : m.factorization 233 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (233 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 233), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 233 := by
    by_contra hlt
    have heqk : m.factorization 233 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 197 ∣ sigma 1 (233 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 233), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 197 (by norm_num) (by norm_num) euler_bad_197 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 233 := by
    by_contra hlt
    have heqk : m.factorization 233 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (233 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 233), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 233) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_239_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 239 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    3276517921 * 239 ^ (2 * m.factorization 239) ≤ 3262808641 * sigma 1 (239 ^ (2 * m.factorization 239)) := by
  have he1 : 1 ≤ m.factorization 239 := ((by norm_num : Nat.Prime 239).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 239 := by
    by_contra hlt
    have heqk : m.factorization 239 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (239 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 239), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 239) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_241_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 241 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    196746971621047 * 241 ^ (2 * m.factorization 241) ≤ 195930594145441 * sigma 1 (241 ^ (2 * m.factorization 241)) := by
  have hsq : 241 ^ 2 ∣ m := hm3 241 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 241 := ((by norm_num : Nat.Prime 241).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 241 := by
    by_contra hlt
    have heqk : m.factorization 241 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (241 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 241), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 241) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_251_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 251 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m) :
    251059142817757 * 251 ^ (2 * m.factorization 251) ≤ 250058907189001 * sigma 1 (251 ^ (2 * m.factorization 251)) := by
  have he1 : 1 ≤ m.factorization 251 := ((by norm_num : Nat.Prime 251).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 251 := by
    by_contra hlt
    have heqk : m.factorization 251 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 43 ∣ sigma 1 (251 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 251), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 251 := by
    by_contra hlt
    have heqk : m.factorization 251 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (251 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 251), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 251) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma elim_97_101_103 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 103 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : 103 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (101^2+101+1) * 101 ^ (2 * m.factorization 101) ≤ (101^2) * sigma 1 (101 ^ (2 * m.factorization 101))) (hl3 : (103^4+103^3+103^2+103+1) * 103 ^ (2 * m.factorization 103) ≤ (103^4) * sigma 1 (103 ^ (2 * m.factorization 103)))
    (hpf : m.primeFactors = {97, 101, 103, p4, p5}) : False := by
  by_cases h4_cut : 263 ≤ p4
  · have h5_cut : 269 ≤ p5 := (gp_263_269 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 105 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 257 := (gp_257_263 hp4).resolve_right h4_cut
    have hlist := psl_105_257 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c4 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_107_6 hm0 h4d hm3 hm7 heq hs_e hbads) (by norm_num)
    · exact c4 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_109_5 hm0 h4d hm3 hm7 heq hs_e hbads) (by norm_num)
    · exact c4 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (by norm_num)
    · exact c4 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      by_cases ha_0_1 : m.factorization 101 = 1
      ·
        by_cases ha_1_3 : m.factorization 131 = 1
        ·
          exact cm5_g 104399 104417 (97 - 1) (101^2) (103 - 1) (131^2) 97 (101^2+101+1) 103 (131^2+131+1) hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
            (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hl2 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_0_1) (up_mono (e := m.factorization 103) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_1_3) (le_p2e_of_lt hm0 (by norm_num) h1d) (by rw [ha_0_1, mul_one]) (le_p2e_of_lt hm0 (by norm_num) h3d) (by rw [ha_1_3, mul_one]) (gp_104399_104417 hp5) (by norm_num)
        · have hlb_1_3 := lo_gt1 hm0 (by norm_num) h4d ha_1_3
          exact cm5_g 109481 109507 (97 - 1) (101^2) (103 - 1) (131 - 1) 97 (101^2+101+1) 103 131 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
            (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hl2 hl3 hlb_1_3 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_0_1) (up_mono (e := m.factorization 103) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 131) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (by rw [ha_0_1, mul_one]) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_109481_109507 hp5) (by norm_num)
      · have hlb_0_1 := lo_gt1 hm0 (by norm_num) h2d ha_0_1
        by_cases ha_100_3 : m.factorization 131 = 1
        ·
          exact cm5_g 116177 116189 (97 - 1) (101 - 1) (103 - 1) (131^2) 97 101 103 (131^2+131+1) hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
            (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hlb_0_1 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 101) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 103) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_100_3) (le_p2e_of_lt hm0 (by norm_num) h1d) (le_p2e_of_lt hm0 (by norm_num) h2d) (le_p2e_of_lt hm0 (by norm_num) h3d) (by rw [ha_100_3, mul_one]) (gp_116177_116189 hp5) (by norm_num)
        · have hlb_100_3 := lo_gt1 hm0 (by norm_num) h4d ha_100_3
          exact cm5_g 122509 122527 (97 - 1) (101 - 1) (103 - 1) (131 - 1) 97 101 103 131 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
            (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hlb_0_1 hl3 hlb_100_3 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 101) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 103) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 131) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (le_p2e_of_lt hm0 (by norm_num) h2d) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_122509_122527 hp5) (by norm_num)
    ·
      have hl4 := lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads
      by_cases ha_0_1 : m.factorization 101 = 1
      ·
        exact cm5_g 2887 2897 (97 - 1) (101^2) (103 - 1) (137 - 1) 97 (101^2+101+1) 103 137 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hl2 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_0_1) (up_mono (e := m.factorization 103) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 137) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (by rw [ha_0_1, mul_one]) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_2887_2897 hp5) (by norm_num)
      · have hlb_0_1 := lo_gt1 hm0 (by norm_num) h2d ha_0_1
        exact cm5_g 2897 2903 (97 - 1) (101 - 1) (103 - 1) (137 - 1) 97 101 103 137 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hlb_0_1 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 101) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 103) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 137) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (le_p2e_of_lt hm0 (by norm_num) h2d) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_2897_2903 hp5) (by norm_num)
    · exact cm5 2213 2221 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_2213_2221 hp5) (by norm_num)
    · exact cm5 1063 1069 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_1063_1069 hp5) (by norm_num)
    · exact cm5 971 977 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_971_977 hp5) (by norm_num)
    · exact cm5 773 787 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_773_787 hp5) (by norm_num)
    · exact cm5 659 661 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_659_661 hp5) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      by_cases ha_0_1 : m.factorization 101 = 1
      ·
        exact cm5_g 599 601 (97 - 1) (101^2) (103 - 1) (167 - 1) 97 (101^2+101+1) 103 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hl2 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_0_1) (up_mono (e := m.factorization 103) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 167) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (by rw [ha_0_1, mul_one]) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_599_601 hp5) (by norm_num)
      · have hlb_0_1 := lo_gt1 hm0 (by norm_num) h2d ha_0_1
        exact cm5_g 601 607 (97 - 1) (101 - 1) (103 - 1) (167 - 1) 97 101 103 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hlb_0_1 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 101) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 103) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 167) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (le_p2e_of_lt hm0 (by norm_num) h2d) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_601_607 hp5) (by norm_num)
    · exact cm5 523 541 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_523_541 hp5) (by norm_num)
    · exact cm5 479 487 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_479_487 hp5) (by norm_num)
    · exact cm5 467 479 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_467_479 hp5) (by norm_num)
    · exact cm5 409 419 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_409_419 hp5) (by norm_num)
    · exact cm5 401 409 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_401_409 hp5) (by norm_num)
    · exact cm5 383 389 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_383_389 hp5) (by norm_num)
    · exact cm5 379 383 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_379_383 hp5) (by norm_num)
    · exact cm5 337 347 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_211_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_337_347 hp5) (by norm_num)
    · exact cm5 313 317 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_223_8 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_313_317 hp5) (by norm_num)
    · exact cm5 307 311 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_307_311 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_293_307 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_233_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_293_307 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_239_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_283_293 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_241_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_283_293 hp5) (by norm_num)
    · exact cm5 271 277 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_251_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_271_277 hp5) (by norm_num)
    · exact cm5 263 269 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_263_269 hp5) (by norm_num)

private lemma elim_97_101_107 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 107 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : 107 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (101^2+101+1) * 101 ^ (2 * m.factorization 101) ≤ (101^2) * sigma 1 (101 ^ (2 * m.factorization 101))) (hl3 : 2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107)))
    (hpf : m.primeFactors = {97, 101, 107, p4, p5}) : False := by
  by_cases h4_cut : 251 ≤ p4
  · have h5_cut : 257 ≤ p5 := (gp_251_257 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 109 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 241 := (gp_241_251 hp4).resolve_right h4_cut
    have hlist := psl_109_241 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c4 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_109_5 hm0 h4d hm3 hm7 heq hs_e hbads) (by norm_num)
    · exact c4 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (by norm_num)
    ·
      have hl4 := lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3
      by_cases ha_0_1 : m.factorization 101 = 1
      ·
        exact cm5_g 7499 7507 (97 - 1) (101^2) (107 - 1) (127 - 1) 97 (101^2+101+1) 107 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hl2 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_0_1) (up_mono (e := m.factorization 107) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 127) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (by rw [ha_0_1, mul_one]) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_7499_7507 hp5) (by norm_num)
      · have hlb_0_1 := lo_gt1 hm0 (by norm_num) h2d ha_0_1
        exact cm5_g 7559 7561 (97 - 1) (101 - 1) (107 - 1) (127 - 1) 97 101 107 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hlb_0_1 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 101) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 107) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 127) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (le_p2e_of_lt hm0 (by norm_num) h2d) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_7559_7561 hp5) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      by_cases ha_0_1 : m.factorization 101 = 1
      ·
        by_cases ha_1_3 : m.factorization 131 = 1
        ·
          exact cm5_g 2659 2663 (97 - 1) (101^2) (107 - 1) (131^2) 97 (101^2+101+1) 107 (131^2+131+1) hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
            (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hl2 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_0_1) (up_mono (e := m.factorization 107) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_1_3) (le_p2e_of_lt hm0 (by norm_num) h1d) (by rw [ha_0_1, mul_one]) (le_p2e_of_lt hm0 (by norm_num) h3d) (by rw [ha_1_3, mul_one]) (gp_2659_2663 hp5) (by norm_num)
        · have hlb_1_3 := lo_gt1 hm0 (by norm_num) h4d ha_1_3
          exact cm5_g 2663 2671 (97 - 1) (101^2) (107 - 1) (131 - 1) 97 (101^2+101+1) 107 131 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
            (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hl2 hl3 hlb_1_3 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_0_1) (up_mono (e := m.factorization 107) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 131) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (by rw [ha_0_1, mul_one]) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_2663_2671 hp5) (by norm_num)
      · have hlb_0_1 := lo_gt1 hm0 (by norm_num) h2d ha_0_1
        exact cm5_g 2663 2671 (97 - 1) (101 - 1) (107 - 1) (131 - 1) 97 101 107 131 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hlb_0_1 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 101) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 107) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 131) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (le_p2e_of_lt hm0 (by norm_num) h2d) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_2663_2671 hp5) (by norm_num)
    · exact cm5 1399 1409 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_1399_1409 hp5) (by norm_num)
    ·
      have hl4 := lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads
      by_cases ha_0_1 : m.factorization 101 = 1
      ·
        exact cm5_g 1217 1223 (97 - 1) (101^2) (107 - 1) (139 - 1) 97 (101^2+101+1) 107 139 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hl2 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_0_1) (up_mono (e := m.factorization 107) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 139) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (by rw [ha_0_1, mul_one]) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_1217_1223 hp5) (by norm_num)
      · have hlb_0_1 := lo_gt1 hm0 (by norm_num) h2d ha_0_1
        exact cm5_g 1223 1229 (97 - 1) (101 - 1) (107 - 1) (139 - 1) 97 101 107 139 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hlb_0_1 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 101) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 107) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 139) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (le_p2e_of_lt hm0 (by norm_num) h2d) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_1223_1229 hp5) (by norm_num)
    · exact cm5 761 769 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_761_769 hp5) (by norm_num)
    · exact cm5 709 719 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_709_719 hp5) (by norm_num)
    · exact cm5 607 613 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_607_613 hp5) (by norm_num)
    · exact cm5 523 541 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_523_541 hp5) (by norm_num)
    · exact cm5 491 499 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_491_499 hp5) (by norm_num)
    · exact cm5 443 449 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_443_449 hp5) (by norm_num)
    · exact cm5 409 419 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_409_419 hp5) (by norm_num)
    · exact cm5 397 401 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_397_401 hp5) (by norm_num)
    · exact cm5 359 367 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_359_367 hp5) (by norm_num)
    · exact cm5 349 353 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_349_353 hp5) (by norm_num)
    · exact cm5 337 347 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_337_347 hp5) (by norm_num)
    · exact cm5 331 337 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_331_337 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_211_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_293_307 hp5) (by norm_num)
    · exact cm5 281 283 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_223_8 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_281_283 hp5) (by norm_num)
    · exact cm5 271 277 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_271_277 hp5) (by norm_num)
    · exact cm5 271 277 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_271_277 hp5) (by norm_num)
    · exact cm5 263 269 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_233_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_263_269 hp5) (by norm_num)
    · exact cm5 257 263 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_239_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_257_263 hp5) (by norm_num)
    · exact cm5 257 263 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_241_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_257_263 hp5) (by norm_num)

private lemma elim_97_101_109 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 109 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : 109 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (101^2+101+1) * 101 ^ (2 * m.factorization 101) ≤ (101^2) * sigma 1 (101 ^ (2 * m.factorization 101))) (hl3 : 238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109)))
    (hpf : m.primeFactors = {97, 101, 109, p4, p5}) : False := by
  by_cases h4_cut : 241 ≤ p4
  · have h5_cut : 251 ≤ p5 := (gp_241_251 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 111 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 239 := (gp_239_241 hp4).resolve_right h4_cut
    have hlist := psl_111_239 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c4 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (by norm_num)
    ·
      have hl4 := lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3
      by_cases ha_0_1 : m.factorization 101 = 1
      ·
        exact cm5_g 3259 3271 (97 - 1) (101^2) (109 - 1) (127 - 1) 97 (101^2+101+1) 109 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hl2 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_0_1) (up_mono (e := m.factorization 109) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 127) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (by rw [ha_0_1, mul_one]) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_3259_3271 hp5) (by norm_num)
      · have hlb_0_1 := lo_gt1 hm0 (by norm_num) h2d ha_0_1
        exact cm5_g 3271 3299 (97 - 1) (101 - 1) (109 - 1) (127 - 1) 97 101 109 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hlb_0_1 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 101) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 109) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 127) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (le_p2e_of_lt hm0 (by norm_num) h2d) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_3271_3299 hp5) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      by_cases ha_0_1 : m.factorization 101 = 1
      ·
        by_cases ha_1_3 : m.factorization 131 = 1
        ·
          exact cm5_g 1811 1823 (97 - 1) (101^2) (109 - 1) (131^2) 97 (101^2+101+1) 109 (131^2+131+1) hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
            (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hl2 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_0_1) (up_mono (e := m.factorization 109) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_1_3) (le_p2e_of_lt hm0 (by norm_num) h1d) (by rw [ha_0_1, mul_one]) (le_p2e_of_lt hm0 (by norm_num) h3d) (by rw [ha_1_3, mul_one]) (gp_1811_1823 hp5) (by norm_num)
        · have hlb_1_3 := lo_gt1 hm0 (by norm_num) h4d ha_1_3
          exact cm5_g 1823 1831 (97 - 1) (101^2) (109 - 1) (131 - 1) 97 (101^2+101+1) 109 131 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
            (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hl2 hl3 hlb_1_3 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_0_1) (up_mono (e := m.factorization 109) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 131) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (by rw [ha_0_1, mul_one]) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_1823_1831 hp5) (by norm_num)
      · have hlb_0_1 := lo_gt1 hm0 (by norm_num) h2d ha_0_1
        exact cm5_g 1823 1831 (97 - 1) (101 - 1) (109 - 1) (131 - 1) 97 101 109 131 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hlb_0_1 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 101) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 109) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 131) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (le_p2e_of_lt hm0 (by norm_num) h2d) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_1823_1831 hp5) (by norm_num)
    · exact cm5 1129 1151 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_1129_1151 hp5) (by norm_num)
    · exact cm5 1009 1013 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_1009_1013 hp5) (by norm_num)
    · exact cm5 677 683 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_677_683 hp5) (by norm_num)
    · exact cm5 631 641 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_631_641 hp5) (by norm_num)
    · exact cm5 547 557 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_547_557 hp5) (by norm_num)
    · exact cm5 479 487 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_479_487 hp5) (by norm_num)
    · exact cm5 449 457 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_449_457 hp5) (by norm_num)
    · exact cm5 409 419 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_409_419 hp5) (by norm_num)
    · exact cm5 383 389 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_383_389 hp5) (by norm_num)
    · exact cm5 373 379 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_373_379 hp5) (by norm_num)
    · exact cm5 337 347 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_337_347 hp5) (by norm_num)
    · exact cm5 331 337 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_331_337 hp5) (by norm_num)
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_317_331 hp5) (by norm_num)
    · exact cm5 313 317 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_313_317 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_211_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_283_293 hp5) (by norm_num)
    · exact cm5 269 271 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_223_8 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_269_271 hp5) (by norm_num)
    · exact cm5 263 269 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_263_269 hp5) (by norm_num)
    · exact cm5 257 263 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_257_263 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_233_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_251_257 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_239_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)

private lemma elim_97_101_113 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 113 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : 113 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (101^2+101+1) * 101 ^ (2 * m.factorization 101) ≤ (101^2) * sigma 1 (101 ^ (2 * m.factorization 101))) (hl3 : (113^2+113+1) * 113 ^ (2 * m.factorization 113) ≤ (113^2) * sigma 1 (113 ^ (2 * m.factorization 113)))
    (hpf : m.primeFactors = {97, 101, 113, p4, p5}) : False := by
  by_cases h4_cut : 233 ≤ p4
  · have h5_cut : 239 ≤ p5 := (gp_233_239 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 115 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 229 := (gp_229_233 hp4).resolve_right h4_cut
    have hlist := psl_115_229 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl4 := lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3
      by_cases ha_0_1 : m.factorization 101 = 1
      ·
        exact cm5_g 1571 1579 (97 - 1) (101^2) (113 - 1) (127 - 1) 97 (101^2+101+1) 113 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hl2 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_0_1) (up_mono (e := m.factorization 113) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 127) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (by rw [ha_0_1, mul_one]) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_1571_1579 hp5) (by norm_num)
      · have hlb_0_1 := lo_gt1 hm0 (by norm_num) h2d ha_0_1
        by_cases ha_100_2 : m.factorization 113 = 1
        ·
          exact cm5_g 1571 1579 (97 - 1) (101 - 1) (113^2) (127 - 1) 97 101 (113^2+113+1) 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
            (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hlb_0_1 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 101) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_100_2) (up_mono (e := m.factorization 127) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (le_p2e_of_lt hm0 (by norm_num) h2d) (by rw [ha_100_2, mul_one]) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_1571_1579 hp5) (by norm_num)
        · have hlb_100_2 := lo_gt1 hm0 (by norm_num) h3d ha_100_2
          exact cm5_g 1579 1583 (97 - 1) (101 - 1) (113 - 1) (127 - 1) 97 101 113 127 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
            (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hlb_0_1 hlb_100_2 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 101) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 113) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 127) (by norm_num) (by norm_num) le_rfl) (le_p2e_of_lt hm0 (by norm_num) h1d) (le_p2e_of_lt hm0 (by norm_num) h2d) (le_p2e_of_lt hm0 (by norm_num) h3d) (le_p2e_of_lt hm0 (by norm_num) h4d) (gp_1579_1583 hp5) (by norm_num)
    · exact cm5 1129 1151 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_1129_1151 hp5) (by norm_num)
    · exact cm5 823 827 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_823_827 hp5) (by norm_num)
    · exact cm5 757 761 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_757_761 hp5) (by norm_num)
    · exact cm5 547 557 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_547_557 hp5) (by norm_num)
    · exact cm5 523 541 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_523_541 hp5) (by norm_num)
    · exact cm5 463 467 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_463_467 hp5) (by norm_num)
    · exact cm5 419 421 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_419_421 hp5) (by norm_num)
    · exact cm5 389 397 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_389_397 hp5) (by norm_num)
    · exact cm5 359 367 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_359_367 hp5) (by norm_num)
    · exact cm5 337 347 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_337_347 hp5) (by norm_num)
    · exact cm5 331 337 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_331_337 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_293_307 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_293_307 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_283_293 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_283_293 hp5) (by norm_num)
    · exact cm5 263 269 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_211_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_263_269 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_223_8 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_241_251 hp5) (by norm_num)
    · exact cm5 239 241 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_239_241 hp5) (by norm_num)

private lemma elim_97_101_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (101^2+101+1) * 101 ^ (2 * m.factorization 101) ≤ (101^2) * sigma 1 (101 ^ (2 * m.factorization 101))) (hl3 : (127^4+127^3+127^2+127+1) * 127 ^ (2 * m.factorization 127) ≤ (127^4) * sigma 1 (127 ^ (2 * m.factorization 127)))
    (hpf : m.primeFactors = {97, 101, 127, p4, p5}) : False := by
  by_cases h4_cut : 211 ≤ p4
  · have h5_cut : 223 ≤ p5 := (gp_211_223 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 129 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 199 := (gp_199_211 hp4).resolve_right h4_cut
    have hlist := psl_129_199 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 523 541 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_523_541 hp5) (by norm_num)
    · exact cm5 449 457 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_449_457 hp5) (by norm_num)
    · exact cm5 433 439 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_433_439 hp5) (by norm_num)
    · exact cm5 359 367 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_359_367 hp5) (by norm_num)
    · exact cm5 347 349 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_347_349 hp5) (by norm_num)
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_317_331 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_293_307 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_283_293 hp5) (by norm_num)
    · exact cm5 263 269 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_263_269 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_251_257 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_251_257 hp5) (by norm_num)
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_233_239 hp5) (by norm_num)
    · exact cm5 229 233 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_229_233 hp5) (by norm_num)
    · exact cm5 223 227 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_223_227 hp5) (by norm_num)
    · exact cm5 223 227 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_223_227 hp5) (by norm_num)

private lemma elim_97_101_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (101^2+101+1) * 101 ^ (2 * m.factorization 101) ≤ (101^2) * sigma 1 (101 ^ (2 * m.factorization 101))) (hl3 : (131^2+131+1) * 131 ^ (2 * m.factorization 131) ≤ (131^2) * sigma 1 (131 ^ (2 * m.factorization 131)))
    (hpf : m.primeFactors = {97, 101, 131, p4, p5}) : False := by
  by_cases h4_cut : 211 ≤ p4
  · have h5_cut : 223 ≤ p5 := (gp_211_223 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 133 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 199 := (gp_199_211 hp4).resolve_right h4_cut
    have hlist := psl_133_199 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 409 419 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_409_419 hp5) (by norm_num)
    · exact cm5 389 397 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_389_397 hp5) (by norm_num)
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_317_331 hp5) (by norm_num)
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_317_331 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_293_307 hp5) (by norm_num)
    · exact cm5 277 281 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_277_281 hp5) (by norm_num)
    · exact cm5 263 269 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_263_269 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_251_257 hp5) (by norm_num)
    · exact cm5 239 241 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_239_241 hp5) (by norm_num)
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_233_239 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_211_223 hp5) (by norm_num)

private lemma elim_97_101_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (101^2+101+1) * 101 ^ (2 * m.factorization 101) ≤ (101^2) * sigma 1 (101 ^ (2 * m.factorization 101))) (hl3 : 6660472840687 * 137 ^ (2 * m.factorization 137) ≤ 6611856250609 * sigma 1 (137 ^ (2 * m.factorization 137)))
    (hpf : m.primeFactors = {97, 101, 137, p4, p5}) : False := by
  by_cases h4_cut : 199 ≤ p4
  · have h5_cut : 211 ≤ p5 := (gp_199_211 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 139 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 197 := (gp_197_199 hp4).resolve_right h4_cut
    have hlist := psl_139_197 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 347 349 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_347_349 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_293_307 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_283_293 hp5) (by norm_num)
    · exact cm5 269 271 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_269_271 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_251_257 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_241_251 hp5) (by norm_num)
    · exact cm5 229 233 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_229_233 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)

private lemma elim_97_101_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (101^2+101+1) * 101 ^ (2 * m.factorization 101) ≤ (101^2) * sigma 1 (101 ^ (2 * m.factorization 101))) (hl3 : 52397831856399875954504761 * 139 ^ (2 * m.factorization 139) ≤ 52020869037289085480011921 * sigma 1 (139 ^ (2 * m.factorization 139)))
    (hpf : m.primeFactors = {97, 101, 139, p4, p5}) : False := by
  by_cases h4_cut : 197 ≤ p4
  · have h5_cut : 199 ≤ p5 := (gp_197_199 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 193 := (gp_193_197 hp4).resolve_right h4_cut
    have hlist := psl_141_193 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_283_293 hp5) (by norm_num)
    · exact cm5 281 283 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_281_283 hp5) (by norm_num)
    · exact cm5 257 263 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_257_263 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_233_239 hp5) (by norm_num)
    · exact cm5 227 229 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_227_229 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_199_211 hp5) (by norm_num)

private lemma elim_97_101_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (101^2+101+1) * 101 ^ (2 * m.factorization 101) ≤ (101^2) * sigma 1 (101 ^ (2 * m.factorization 101))) (hl3 : (149^4+149^3+149^2+149+1) * 149 ^ (2 * m.factorization 149) ≤ (149^4) * sigma 1 (149 ^ (2 * m.factorization 149)))
    (hpf : m.primeFactors = {97, 101, 149, p4, p5}) : False := by
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := (gp_191_193 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 151 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 181 := (gp_181_191 hp4).resolve_right h4_cut
    have hlist := psl_151_181 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)
    · exact cm5 229 233 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_229_233 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_193_197 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_193_197 hp5) (by norm_num)

private lemma elim_97_101_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (101^2+101+1) * 101 ^ (2 * m.factorization 101) ≤ (101^2) * sigma 1 (101 ^ (2 * m.factorization 101))) (hl3 : 11932937665657 * 151 ^ (2 * m.factorization 151) ≤ 11853911588401 * sigma 1 (151 ^ (2 * m.factorization 151)))
    (hpf : m.primeFactors = {97, 101, 151, p4, p5}) : False := by
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := (gp_191_193 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 153 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 181 := (gp_181_191 hp4).resolve_right h4_cut
    have hlist := psl_153_181 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 227 229 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_227_229 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_193_197 hp5) (by norm_num)
    · exact cm5 191 193 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_191_193 hp5) (by norm_num)

private lemma elim_97_101_157 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 157 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (101^2+101+1) * 101 ^ (2 * m.factorization 101) ≤ (101^2) * sigma 1 (101 ^ (2 * m.factorization 101))) (hl3 : 15072072291907 * 157 ^ (2 * m.factorization 157) ≤ 14976071831449 * sigma 1 (157 ^ (2 * m.factorization 157)))
    (hpf : m.primeFactors = {97, 101, 157, p4, p5}) : False := by
  by_cases h4_cut : 181 ≤ p4
  · have h5_cut : 191 ≤ p5 := (gp_181_191 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 159 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 179 := (gp_179_181 hp4).resolve_right h4_cut
    have hlist := psl_159_179 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    · exact cm5 191 193 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_191_193 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_181_191 hp5) (by norm_num)

private lemma elim_97_101_163 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 163 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : 163 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (101^2+101+1) * 101 ^ (2 * m.factorization 101) ≤ (101^2) * sigma 1 (101 ^ (2 * m.factorization 101))) (hl3 : 18871143464293 * 163 ^ (2 * m.factorization 163) ≤ 18755369578009 * sigma 1 (163 ^ (2 * m.factorization 163)))
    (hpf : m.primeFactors = {97, 101, 163, p4, p5}) : False := by
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := (gp_179_181 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 165 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 173 := (gp_173_179 hp4).resolve_right h4_cut
    have hlist := psl_165_173 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_181_191 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_181_191 hp5) (by norm_num)

private lemma elim_97_101 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h23 : 101 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 101 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (101^2+101+1) * 101 ^ (2 * m.factorization 101) ≤ (101^2) * sigma 1 (101 ^ (2 * m.factorization 101)))
    (hpf : m.primeFactors = {97, 101, p3, p4, p5}) : False := by
  by_cases h3_cut : 167 ≤ p3
  · have h4_cut : 173 ≤ p4 := (gp_167_173 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 179 ≤ p5 := (gp_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hlo : 103 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 163 := (gp_163_167 hp3).resolve_right h3_cut
    have hlist := psl_103_163 hlo hhi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_97_101_103 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3) hpf
    · exact elim_97_101_107 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_107_6 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_101_109 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_109_5 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_101_113 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_base1 hm0 (by norm_num) h3d) hpf
    · exact elim_97_101_127 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3) hpf
    · exact elim_97_101_131 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_base1 hm0 (by norm_num) h3d) hpf
    · exact elim_97_101_137 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_137_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_101_139 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_139_6 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_101_149 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7) hpf
    · exact elim_97_101_151 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_151_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_101_157 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_157_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_101_163 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_163_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf

private lemma elim_97_103_107 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 107 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 103 ∣ m) (h3d : 107 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (103^4+103^3+103^2+103+1) * 103 ^ (2 * m.factorization 103) ≤ (103^4) * sigma 1 (103 ^ (2 * m.factorization 103))) (hl3 : 2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107)))
    (hpf : m.primeFactors = {97, 103, 107, p4, p5}) : False := by
  by_cases h4_cut : 241 ≤ p4
  · have h5_cut : 251 ≤ p5 := (gp_241_251 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 109 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 239 := (gp_239_241 hp4).resolve_right h4_cut
    have hlist := psl_109_239 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c4 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_109_5 hm0 h4d hm3 hm7 heq hs_e hbads) (by norm_num)
    · exact c4 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (by norm_num)
    · exact cm5 3061 3067 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_3061_3067 hp5) (by norm_num)
    · exact cm5 1753 1759 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_1753_1759 hp5) (by norm_num)
    · exact cm5 1103 1109 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_1103_1109 hp5) (by norm_num)
    · exact cm5 983 991 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_983_991 hp5) (by norm_num)
    · exact cm5 661 673 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_661_673 hp5) (by norm_num)
    · exact cm5 619 631 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_619_631 hp5) (by norm_num)
    · exact cm5 541 547 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_541_547 hp5) (by norm_num)
    · exact cm5 479 487 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_479_487 hp5) (by norm_num)
    · exact cm5 449 457 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_449_457 hp5) (by norm_num)
    · exact cm5 409 419 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_409_419 hp5) (by norm_num)
    · exact cm5 379 383 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_379_383 hp5) (by norm_num)
    · exact cm5 367 373 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_367_373 hp5) (by norm_num)
    · exact cm5 331 337 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_331_337 hp5) (by norm_num)
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_317_331 hp5) (by norm_num)
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_317_331 hp5) (by norm_num)
    · exact cm5 313 317 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_313_317 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_211_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_283_293 hp5) (by norm_num)
    · exact cm5 263 269 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_223_8 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_263_269 hp5) (by norm_num)
    · exact cm5 257 263 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_257_263 hp5) (by norm_num)
    · exact cm5 257 263 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_257_263 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_233_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_251_257 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_239_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)

private lemma elim_97_103_109 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 109 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 103 ∣ m) (h3d : 109 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (103^4+103^3+103^2+103+1) * 103 ^ (2 * m.factorization 103) ≤ (103^4) * sigma 1 (103 ^ (2 * m.factorization 103))) (hl3 : 238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109)))
    (hpf : m.primeFactors = {97, 103, 109, p4, p5}) : False := by
  by_cases h4_cut : 239 ≤ p4
  · have h5_cut : 241 ≤ p5 := (gp_239_241 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 111 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 233 := (gp_233_239 hp4).resolve_right h4_cut
    have hlist := psl_111_233 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c4 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (by norm_num)
    · exact cm5 1999 2003 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_1999_2003 hp5) (by norm_num)
    · exact cm5 1327 1361 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_1327_1361 hp5) (by norm_num)
    · exact cm5 919 929 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_919_929 hp5) (by norm_num)
    · exact cm5 839 853 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_839_853 hp5) (by norm_num)
    · exact cm5 599 601 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_599_601 hp5) (by norm_num)
    · exact cm5 563 569 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_563_569 hp5) (by norm_num)
    · exact cm5 491 499 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_491_499 hp5) (by norm_num)
    · exact cm5 443 449 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_443_449 hp5) (by norm_num)
    · exact cm5 409 419 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_409_419 hp5) (by norm_num)
    · exact cm5 383 389 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_383_389 hp5) (by norm_num)
    · exact cm5 353 359 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_353_359 hp5) (by norm_num)
    · exact cm5 349 353 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_349_353 hp5) (by norm_num)
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_317_331 hp5) (by norm_num)
    · exact cm5 311 313 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_311_313 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_293_307 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_293_307 hp5) (by norm_num)
    · exact cm5 271 277 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_211_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_271_277 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_223_8 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_251_257 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_251_257 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_241_251 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_233_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)

private lemma elim_97_103_113 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 113 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 103 ∣ m) (h3d : 113 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (103^4+103^3+103^2+103+1) * 103 ^ (2 * m.factorization 103) ≤ (103^4) * sigma 1 (103 ^ (2 * m.factorization 103))) (hl3 : (113^2+113+1) * 113 ^ (2 * m.factorization 113) ≤ (113^2) * sigma 1 (113 ^ (2 * m.factorization 113)))
    (hpf : m.primeFactors = {97, 103, 113, p4, p5}) : False := by
  by_cases h4_cut : 229 ≤ p4
  · have h5_cut : 233 ≤ p5 := (gp_229_233 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 115 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 227 := (gp_227_229 hp4).resolve_right h4_cut
    have hlist := psl_115_227 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 1201 1213 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_1201_1213 hp5) (by norm_num)
    · exact cm5 929 937 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_929_937 hp5) (by norm_num)
    · exact cm5 709 719 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_709_719 hp5) (by norm_num)
    · exact cm5 661 673 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_661_673 hp5) (by norm_num)
    · exact cm5 499 503 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_499_503 hp5) (by norm_num)
    · exact cm5 479 487 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_479_487 hp5) (by norm_num)
    · exact cm5 421 431 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_421_431 hp5) (by norm_num)
    · exact cm5 383 389 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_383_389 hp5) (by norm_num)
    · exact cm5 367 373 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_367_373 hp5) (by norm_num)
    · exact cm5 337 347 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_337_347 hp5) (by norm_num)
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_317_331 hp5) (by norm_num)
    · exact cm5 313 317 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_313_317 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_283_293 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_283_293 hp5) (by norm_num)
    · exact cm5 271 277 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_271_277 hp5) (by norm_num)
    · exact cm5 271 277 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_271_277 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_211_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_251_257 hp5) (by norm_num)
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_223_8 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_233_239 hp5) (by norm_num)
    · exact cm5 229 233 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_229_233 hp5) (by norm_num)

private lemma elim_97_103_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 103 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (103^4+103^3+103^2+103+1) * 103 ^ (2 * m.factorization 103) ≤ (103^4) * sigma 1 (103 ^ (2 * m.factorization 103))) (hl3 : (127^4+127^3+127^2+127+1) * 127 ^ (2 * m.factorization 127) ≤ (127^4) * sigma 1 (127 ^ (2 * m.factorization 127)))
    (hpf : m.primeFactors = {97, 103, 127, p4, p5}) : False := by
  by_cases h4_cut : 211 ≤ p4
  · have h5_cut : 223 ≤ p5 := (gp_211_223 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 129 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 199 := (gp_199_211 hp4).resolve_right h4_cut
    have hlist := psl_129_199 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 487 491 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_487_491 hp5) (by norm_num)
    · exact cm5 409 419 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_409_419 hp5) (by norm_num)
    · exact cm5 401 409 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_401_409 hp5) (by norm_num)
    · exact cm5 331 337 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_331_337 hp5) (by norm_num)
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_317_331 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_293_307 hp5) (by norm_num)
    · exact cm5 281 283 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_281_283 hp5) (by norm_num)
    · exact cm5 269 271 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_269_271 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_251_257 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_241_251 hp5) (by norm_num)
    · exact cm5 239 241 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_239_241 hp5) (by norm_num)
    · exact cm5 223 227 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_223_227 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_211_223 hp5) (by norm_num)

private lemma elim_97_103_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 103 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (103^4+103^3+103^2+103+1) * 103 ^ (2 * m.factorization 103) ≤ (103^4) * sigma 1 (103 ^ (2 * m.factorization 103))) (hl3 : (131^2+131+1) * 131 ^ (2 * m.factorization 131) ≤ (131^2) * sigma 1 (131 ^ (2 * m.factorization 131)))
    (hpf : m.primeFactors = {97, 103, 131, p4, p5}) : False := by
  by_cases h4_cut : 199 ≤ p4
  · have h5_cut : 211 ≤ p5 := (gp_199_211 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 133 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 197 := (gp_197_199 hp4).resolve_right h4_cut
    have hlist := psl_133_197 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 379 383 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_379_383 hp5) (by norm_num)
    · exact cm5 359 367 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_359_367 hp5) (by norm_num)
    · exact cm5 307 311 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_307_311 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_293_307 hp5) (by norm_num)
    · exact cm5 277 281 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_277_281 hp5) (by norm_num)
    · exact cm5 263 269 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_263_269 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_251_257 hp5) (by norm_num)
    · exact cm5 239 241 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_239_241 hp5) (by norm_num)
    · exact cm5 229 233 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_229_233 hp5) (by norm_num)
    · exact cm5 223 227 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_223_227 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)

private lemma elim_97_103_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 103 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (103^4+103^3+103^2+103+1) * 103 ^ (2 * m.factorization 103) ≤ (103^4) * sigma 1 (103 ^ (2 * m.factorization 103))) (hl3 : 6660472840687 * 137 ^ (2 * m.factorization 137) ≤ 6611856250609 * sigma 1 (137 ^ (2 * m.factorization 137)))
    (hpf : m.primeFactors = {97, 103, 137, p4, p5}) : False := by
  by_cases h4_cut : 193 ≤ p4
  · have h5_cut : 197 ≤ p5 := (gp_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 139 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 191 := (gp_191_193 hp4).resolve_right h4_cut
    have hlist := psl_139_191 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_317_331 hp5) (by norm_num)
    · exact cm5 281 283 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_281_283 hp5) (by norm_num)
    · exact cm5 271 277 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_271_277 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_251_257 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_233_239 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 197 199 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_197_199 hp5) (by norm_num)

private lemma elim_97_103_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 103 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (103^4+103^3+103^2+103+1) * 103 ^ (2 * m.factorization 103) ≤ (103^4) * sigma 1 (103 ^ (2 * m.factorization 103))) (hl3 : 52397831856399875954504761 * 139 ^ (2 * m.factorization 139) ≤ 52020869037289085480011921 * sigma 1 (139 ^ (2 * m.factorization 139)))
    (hpf : m.primeFactors = {97, 103, 139, p4, p5}) : False := by
  by_cases h4_cut : 193 ≤ p4
  · have h5_cut : 197 ≤ p5 := (gp_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 191 := (gp_191_193 hp4).resolve_right h4_cut
    have hlist := psl_141_191 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 271 277 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_271_277 hp5) (by norm_num)
    · exact cm5 263 269 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_263_269 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_233_239 hp5) (by norm_num)
    · exact cm5 227 229 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_227_229 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_193_197 hp5) (by norm_num)

private lemma elim_97_103_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 103 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (103^4+103^3+103^2+103+1) * 103 ^ (2 * m.factorization 103) ≤ (103^4) * sigma 1 (103 ^ (2 * m.factorization 103))) (hl3 : (149^4+149^3+149^2+149+1) * 149 ^ (2 * m.factorization 149) ≤ (149^4) * sigma 1 (149 ^ (2 * m.factorization 149)))
    (hpf : m.primeFactors = {97, 103, 149, p4, p5}) : False := by
  by_cases h4_cut : 181 ≤ p4
  · have h5_cut : 191 ≤ p5 := (gp_181_191 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 151 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 179 := (gp_179_181 hp4).resolve_right h4_cut
    have hlist := psl_151_179 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_233_239 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_193_197 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_181_191 hp5) (by norm_num)

private lemma elim_97_103_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 103 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (103^4+103^3+103^2+103+1) * 103 ^ (2 * m.factorization 103) ≤ (103^4) * sigma 1 (103 ^ (2 * m.factorization 103))) (hl3 : 11932937665657 * 151 ^ (2 * m.factorization 151) ≤ 11853911588401 * sigma 1 (151 ^ (2 * m.factorization 151)))
    (hpf : m.primeFactors = {97, 103, 151, p4, p5}) : False := by
  by_cases h4_cut : 181 ≤ p4
  · have h5_cut : 191 ≤ p5 := (gp_181_191 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 153 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 179 := (gp_179_181 hp4).resolve_right h4_cut
    have hlist := psl_153_179 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_193_197 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_181_191 hp5) (by norm_num)

private lemma elim_97_103_157 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 157 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 103 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (103^4+103^3+103^2+103+1) * 103 ^ (2 * m.factorization 103) ≤ (103^4) * sigma 1 (103 ^ (2 * m.factorization 103))) (hl3 : 15072072291907 * 157 ^ (2 * m.factorization 157) ≤ 14976071831449 * sigma 1 (157 ^ (2 * m.factorization 157)))
    (hpf : m.primeFactors = {97, 103, 157, p4, p5}) : False := by
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := (gp_179_181 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 159 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 173 := (gp_173_179 hp4).resolve_right h4_cut
    have hlist := psl_159_173 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact cm5 197 199 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_197_199 hp5) (by norm_num)
    · exact cm5 191 193 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_191_193 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_181_191 hp5) (by norm_num)

private lemma elim_97_103_163 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 163 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 103 ∣ m) (h3d : 163 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (103^4+103^3+103^2+103+1) * 103 ^ (2 * m.factorization 103) ≤ (103^4) * sigma 1 (103 ^ (2 * m.factorization 103))) (hl3 : 18871143464293 * 163 ^ (2 * m.factorization 163) ≤ 18755369578009 * sigma 1 (163 ^ (2 * m.factorization 163)))
    (hpf : m.primeFactors = {97, 103, 163, p4, p5}) : False := by
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 179 ≤ p5 := (gp_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 165 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 167 := (gp_167_173 hp4).resolve_right h4_cut
    have hlist := psl_165_167 hlo hhi hp4
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_181_191 hp5) (by norm_num)

private lemma elim_97_103 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h23 : 103 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 103 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (103^4+103^3+103^2+103+1) * 103 ^ (2 * m.factorization 103) ≤ (103^4) * sigma 1 (103 ^ (2 * m.factorization 103)))
    (hpf : m.primeFactors = {97, 103, p3, p4, p5}) : False := by
  by_cases h3_cut : 167 ≤ p3
  · have h4_cut : 173 ≤ p4 := (gp_167_173 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 179 ≤ p5 := (gp_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hlo : 105 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 163 := (gp_163_167 hp3).resolve_right h3_cut
    have hlist := psl_105_163 hlo hhi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_97_103_107 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_107_6 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_103_109 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_109_5 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_103_113 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_base1 hm0 (by norm_num) h3d) hpf
    · exact elim_97_103_127 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3) hpf
    · exact elim_97_103_131 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_base1 hm0 (by norm_num) h3d) hpf
    · exact elim_97_103_137 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_137_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_103_139 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_139_6 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_103_149 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7) hpf
    · exact elim_97_103_151 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_151_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_103_157 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_157_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_103_163 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_163_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf

private lemma elim_97_107_109 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 109 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 107 ∣ m) (h3d : 109 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107))) (hl3 : 238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109)))
    (hpf : m.primeFactors = {97, 107, 109, p4, p5}) : False := by
  by_cases h4_cut : 229 ≤ p4
  · have h5_cut : 233 ≤ p5 := (gp_229_233 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 111 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 227 := (gp_227_229 hp4).resolve_right h4_cut
    have hlist := psl_111_227 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c4 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (by norm_num)
    · exact cm5 1153 1163 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_1153_1163 hp5) (by norm_num)
    · exact cm5 887 907 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_887_907 hp5) (by norm_num)
    · exact cm5 691 701 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_691_701 hp5) (by norm_num)
    · exact cm5 643 647 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_643_647 hp5) (by norm_num)
    · exact cm5 491 499 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_491_499 hp5) (by norm_num)
    · exact cm5 467 479 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_467_479 hp5) (by norm_num)
    · exact cm5 419 421 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_419_421 hp5) (by norm_num)
    · exact cm5 379 383 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_379_383 hp5) (by norm_num)
    · exact cm5 359 367 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_359_367 hp5) (by norm_num)
    · exact cm5 331 337 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_331_337 hp5) (by norm_num)
    · exact cm5 313 317 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_313_317 hp5) (by norm_num)
    · exact cm5 307 311 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_307_311 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_283_293 hp5) (by norm_num)
    · exact cm5 277 281 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_277_281 hp5) (by norm_num)
    · exact cm5 271 277 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_271_277 hp5) (by norm_num)
    · exact cm5 263 269 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_263_269 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_211_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_223_8 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_233_239 hp5) (by norm_num)
    · exact cm5 229 233 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_229_233 hp5) (by norm_num)

private lemma elim_97_107_113 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 113 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 107 ∣ m) (h3d : 113 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107))) (hl3 : (113^2+113+1) * 113 ^ (2 * m.factorization 113) ≤ (113^2) * sigma 1 (113 ^ (2 * m.factorization 113)))
    (hpf : m.primeFactors = {97, 107, 113, p4, p5}) : False := by
  by_cases h4_cut : 223 ≤ p4
  · have h5_cut : 227 ≤ p5 := (gp_223_227 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 115 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 211 := (gp_211_223 hp4).resolve_right h4_cut
    have hlist := psl_115_211 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 829 839 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_829_839 hp5) (by norm_num)
    · exact cm5 691 701 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_691_701 hp5) (by norm_num)
    · exact cm5 563 569 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_563_569 hp5) (by norm_num)
    · exact cm5 523 541 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_523_541 hp5) (by norm_num)
    · exact cm5 421 431 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_421_431 hp5) (by norm_num)
    · exact cm5 401 409 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_401_409 hp5) (by norm_num)
    · exact cm5 367 373 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_367_373 hp5) (by norm_num)
    · exact cm5 337 347 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_337_347 hp5) (by norm_num)
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_317_331 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_293_307 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_283_293 hp5) (by norm_num)
    · exact cm5 281 283 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_281_283 hp5) (by norm_num)
    · exact cm5 257 263 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_257_263 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_251_257 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_241_251 hp5) (by norm_num)
    · exact cm5 229 233 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_211_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_229_233 hp5) (by norm_num)

private lemma elim_97_107_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 107 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107))) (hl3 : (127^4+127^3+127^2+127+1) * 127 ^ (2 * m.factorization 127) ≤ (127^4) * sigma 1 (127 ^ (2 * m.factorization 127)))
    (hpf : m.primeFactors = {97, 107, 127, p4, p5}) : False := by
  by_cases h4_cut : 199 ≤ p4
  · have h5_cut : 211 ≤ p5 := (gp_199_211 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 129 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 197 := (gp_197_199 hp4).resolve_right h4_cut
    have hlist := psl_129_197 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 409 419 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_409_419 hp5) (by norm_num)
    · exact cm5 359 367 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_359_367 hp5) (by norm_num)
    · exact cm5 349 353 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_349_353 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_293_307 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_283_293 hp5) (by norm_num)
    · exact cm5 271 277 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_271_277 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_251_257 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_241_251 hp5) (by norm_num)
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_233_239 hp5) (by norm_num)
    · exact cm5 223 227 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_223_227 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)

private lemma elim_97_107_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 107 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107))) (hl3 : (131^2+131+1) * 131 ^ (2 * m.factorization 131) ≤ (131^2) * sigma 1 (131 ^ (2 * m.factorization 131)))
    (hpf : m.primeFactors = {97, 107, 131, p4, p5}) : False := by
  by_cases h4_cut : 193 ≤ p4
  · have h5_cut : 197 ≤ p5 := (gp_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 133 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 191 := (gp_191_193 hp4).resolve_right h4_cut
    have hlist := psl_133_191 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 331 337 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_331_337 hp5) (by norm_num)
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_317_331 hp5) (by norm_num)
    · exact cm5 277 281 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_277_281 hp5) (by norm_num)
    · exact cm5 271 277 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_271_277 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_251_257 hp5) (by norm_num)
    · exact cm5 239 241 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_239_241 hp5) (by norm_num)
    · exact cm5 229 233 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_229_233 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 197 199 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_197_199 hp5) (by norm_num)

private lemma elim_97_107_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 107 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107))) (hl3 : 6660472840687 * 137 ^ (2 * m.factorization 137) ≤ 6611856250609 * sigma 1 (137 ^ (2 * m.factorization 137)))
    (hpf : m.primeFactors = {97, 107, 137, p4, p5}) : False := by
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := (gp_191_193 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 139 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 181 := (gp_181_191 hp4).resolve_right h4_cut
    have hlist := psl_139_181 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_283_293 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_251_257 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_233_239 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    · exact cm5 197 199 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_197_199 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_193_197 hp5) (by norm_num)

private lemma elim_97_107_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 107 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107))) (hl3 : 52397831856399875954504761 * 139 ^ (2 * m.factorization 139) ≤ 52020869037289085480011921 * sigma 1 (139 ^ (2 * m.factorization 139)))
    (hpf : m.primeFactors = {97, 107, 139, p4, p5}) : False := by
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := (gp_191_193 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 181 := (gp_181_191 hp4).resolve_right h4_cut
    have hlist := psl_141_181 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_241_251 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)
    · exact cm5 227 229 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_227_229 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_193_197 hp5) (by norm_num)
    · exact cm5 191 193 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_191_193 hp5) (by norm_num)

private lemma elim_97_107_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 107 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107))) (hl3 : (149^4+149^3+149^2+149+1) * 149 ^ (2 * m.factorization 149) ≤ (149^4) * sigma 1 (149 ^ (2 * m.factorization 149)))
    (hpf : m.primeFactors = {97, 107, 149, p4, p5}) : False := by
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := (gp_179_181 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 151 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 173 := (gp_173_179 hp4).resolve_right h4_cut
    have hlist := psl_151_173 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_193_197 hp5) (by norm_num)
    · exact cm5 191 193 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_191_193 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_181_191 hp5) (by norm_num)

private lemma elim_97_107_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 107 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107))) (hl3 : 11932937665657 * 151 ^ (2 * m.factorization 151) ≤ 11853911588401 * sigma 1 (151 ^ (2 * m.factorization 151)))
    (hpf : m.primeFactors = {97, 107, 151, p4, p5}) : False := by
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := (gp_179_181 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 153 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 173 := (gp_173_179 hp4).resolve_right h4_cut
    have hlist := psl_153_173 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_193_197 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_181_191 hp5) (by norm_num)
    · exact cm5 179 181 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_179_181 hp5) (by norm_num)

private lemma elim_97_107_157 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 157 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 107 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107))) (hl3 : 15072072291907 * 157 ^ (2 * m.factorization 157) ≤ 14976071831449 * sigma 1 (157 ^ (2 * m.factorization 157)))
    (hpf : m.primeFactors = {97, 107, 157, p4, p5}) : False := by
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 179 ≤ p5 := (gp_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 159 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 167 := (gp_167_173 hp4).resolve_right h4_cut
    have hlist := psl_159_167 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_181_191 hp5) (by norm_num)
    · exact cm5 179 181 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_179_181 hp5) (by norm_num)

private lemma elim_97_107 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h23 : 107 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 107 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 2273438679422717897508601 * 107 ^ (2 * m.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * m.factorization 107)))
    (hpf : m.primeFactors = {97, 107, p3, p4, p5}) : False := by
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 167 ≤ p4 := (gp_163_167 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 173 ≤ p5 := (gp_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hlo : 109 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 157 := (gp_157_163 hp3).resolve_right h3_cut
    have hlist := psl_109_157 hlo hhi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_97_107_109 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_109_5 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_107_113 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_base1 hm0 (by norm_num) h3d) hpf
    · exact elim_97_107_127 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3) hpf
    · exact elim_97_107_131 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_base1 hm0 (by norm_num) h3d) hpf
    · exact elim_97_107_137 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_137_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_107_139 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_139_6 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_107_149 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7) hpf
    · exact elim_97_107_151 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_151_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_107_157 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_157_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf

private lemma elim_97_109_113 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 113 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 109 ∣ m) (h3d : 113 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109))) (hl3 : (113^2+113+1) * 113 ^ (2 * m.factorization 113) ≤ (113^2) * sigma 1 (113 ^ (2 * m.factorization 113)))
    (hpf : m.primeFactors = {97, 109, 113, p4, p5}) : False := by
  by_cases h4_cut : 211 ≤ p4
  · have h5_cut : 223 ≤ p5 := (gp_211_223 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 115 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 199 := (gp_199_211 hp4).resolve_right h4_cut
    have hlist := psl_115_199 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 727 733 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_727_733 hp5) (by norm_num)
    · exact cm5 619 631 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_619_631 hp5) (by norm_num)
    · exact cm5 509 521 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_509_521 hp5) (by norm_num)
    · exact cm5 487 491 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_487_491 hp5) (by norm_num)
    · exact cm5 389 397 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_389_397 hp5) (by norm_num)
    · exact cm5 379 383 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_379_383 hp5) (by norm_num)
    · exact cm5 347 349 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_347_349 hp5) (by norm_num)
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_317_331 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_293_307 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_283_293 hp5) (by norm_num)
    · exact cm5 271 277 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_271_277 hp5) (by norm_num)
    · exact cm5 263 269 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_263_269 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_241_251 hp5) (by norm_num)
    · exact cm5 239 241 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_197_2 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_239_241 hp5) (by norm_num)
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_233_239 hp5) (by norm_num)

private lemma elim_97_109_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 109 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109))) (hl3 : (127^4+127^3+127^2+127+1) * 127 ^ (2 * m.factorization 127) ≤ (127^4) * sigma 1 (127 ^ (2 * m.factorization 127)))
    (hpf : m.primeFactors = {97, 109, 127, p4, p5}) : False := by
  by_cases h4_cut : 197 ≤ p4
  · have h5_cut : 199 ≤ p5 := (gp_197_199 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 129 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 193 := (gp_193_197 hp4).resolve_right h4_cut
    have hlist := psl_129_193 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 383 389 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_383_389 hp5) (by norm_num)
    · exact cm5 337 347 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_337_347 hp5) (by norm_num)
    · exact cm5 317 331 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_317_331 hp5) (by norm_num)
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_283_293 hp5) (by norm_num)
    · exact cm5 277 281 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_277_281 hp5) (by norm_num)
    · exact cm5 257 263 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_257_263 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_233_239 hp5) (by norm_num)
    · exact cm5 223 227 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_223_227 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_191_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 197 199 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m3 hm0 (by norm_num) h4d (by norm_num) hm3) (gp_197_199 hp5) (by norm_num)

private lemma elim_97_109_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 109 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109))) (hl3 : (131^2+131+1) * 131 ^ (2 * m.factorization 131) ≤ (131^2) * sigma 1 (131 ^ (2 * m.factorization 131)))
    (hpf : m.primeFactors = {97, 109, 131, p4, p5}) : False := by
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := (gp_191_193 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 133 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 181 := (gp_181_191 hp4).resolve_right h4_cut
    have hlist := psl_133_181 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 313 317 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_313_317 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_293_307 hp5) (by norm_num)
    · exact cm5 263 269 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_263_269 hp5) (by norm_num)
    · exact cm5 257 263 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_257_263 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_241_251 hp5) (by norm_num)
    · exact cm5 229 233 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_229_233 hp5) (by norm_num)
    · exact cm5 223 227 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_223_227 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)

private lemma elim_97_109_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 109 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109))) (hl3 : 6660472840687 * 137 ^ (2 * m.factorization 137) ≤ 6611856250609 * sigma 1 (137 ^ (2 * m.factorization 137)))
    (hpf : m.primeFactors = {97, 109, 137, p4, p5}) : False := by
  by_cases h4_cut : 181 ≤ p4
  · have h5_cut : 191 ≤ p5 := (gp_181_191 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 139 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 179 := (gp_179_181 hp4).resolve_right h4_cut
    have hlist := psl_139_179 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 277 281 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_277_281 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_241_251 hp5) (by norm_num)
    · exact cm5 239 241 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_239_241 hp5) (by norm_num)
    · exact cm5 223 227 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_223_227 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    ·
      have hl4 := lo_base1 hm0 (by norm_num) h4d
      by_cases ha_0_3 : m.factorization 173 = 1
      ·
        exact cm5_g 197 199 (97 - 1) (109 - 1) (137 - 1) (173^2) 97 109 137 (173^2+173+1) hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5
          (by norm_num) (by norm_num) (by norm_num) h45 hpf hl1 hl2 hl3 hl4 (up_mono (e := m.factorization 97) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 109) (by norm_num) (by norm_num) le_rfl) (up_mono (e := m.factorization 137) (by norm_num) (by norm_num) le_rfl) (up_eq1 (by norm_num) ha_0_3) (le_p2e_of_lt hm0 (by norm_num) h1d) (le_p2e_of_lt hm0 (by norm_num) h2d) (le_p2e_of_lt hm0 (by norm_num) h3d) (by rw [ha_0_3, mul_one]) (gp_197_199 hp5) (by norm_num)
      · have hlb_0_3 := lo_gt1 hm0 (by norm_num) h4d ha_0_3
        rcases gp_199_211 hp5 with h5_199 | h5_211
        · rcases gp_197_199 hp5 with h5_197 | h5_lo
          · exact cm5 197 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 hlb_0_3 (Or.inl h5_197) (by norm_num)
          · have heq5 : p5 = 199 := le_antisymm h5_199 h5_lo
            subst heq5
            have h5d : 199 ∣ m := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
            have hl5 := lo_std_2_m3 hm0 (by norm_num) h5d (by norm_num) hm3
            exact close_lo5 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) h45 hpf (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
              hl1 hl2 hl3 hlb_0_3 hl5 (by norm_num)
        · exact cm5 197 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 hlb_0_3 (Or.inr h5_211) (by norm_num)
    · exact cm5 191 193 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_191_193 hp5) (by norm_num)

private lemma elim_97_109_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 109 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109))) (hl3 : 52397831856399875954504761 * 139 ^ (2 * m.factorization 139) ≤ 52020869037289085480011921 * sigma 1 (139 ^ (2 * m.factorization 139)))
    (hpf : m.primeFactors = {97, 109, 139, p4, p5}) : False := by
  by_cases h4_cut : 181 ≤ p4
  · have h5_cut : 191 ≤ p5 := (gp_181_191 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 179 := (gp_179_181 hp4).resolve_right h4_cut
    have hlist := psl_141_179 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_233_239 hp5) (by norm_num)
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_233_239 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_193_197 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_181_191 hp5) (by norm_num)

private lemma elim_97_109_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 109 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109))) (hl3 : (149^4+149^3+149^2+149+1) * 149 ^ (2 * m.factorization 149) ≤ (149^4) * sigma 1 (149 ^ (2 * m.factorization 149)))
    (hpf : m.primeFactors = {97, 109, 149, p4, p5}) : False := by
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 179 ≤ p5 := (gp_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 151 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 167 := (gp_167_173 hp4).resolve_right h4_cut
    have hlist := psl_151_167 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_181_191 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_181_191 hp5) (by norm_num)

private lemma elim_97_109_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 109 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109))) (hl3 : 11932937665657 * 151 ^ (2 * m.factorization 151) ≤ 11853911588401 * sigma 1 (151 ^ (2 * m.factorization 151)))
    (hpf : m.primeFactors = {97, 109, 151, p4, p5}) : False := by
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 179 ≤ p5 := (gp_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 153 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 167 := (gp_167_173 hp4).resolve_right h4_cut
    have hlist := psl_153_167 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_193_197 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_181_191 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_181_191 hp5) (by norm_num)

private lemma elim_97_109_157 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 157 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 109 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109))) (hl3 : 15072072291907 * 157 ^ (2 * m.factorization 157) ≤ 14976071831449 * sigma 1 (157 ^ (2 * m.factorization 157)))
    (hpf : m.primeFactors = {97, 109, 157, p4, p5}) : False := by
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 179 ≤ p5 := (gp_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 159 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 167 := (gp_167_173 hp4).resolve_right h4_cut
    have hlist := psl_159_167 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact cm5 173 179 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_173_179 hp5) (by norm_num)
    · exact cm5 173 179 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_173_179 hp5) (by norm_num)

private lemma elim_97_109 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h23 : 109 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 109 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 238928370861611831951 * 109 ^ (2 * m.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * m.factorization 109)))
    (hpf : m.primeFactors = {97, 109, p3, p4, p5}) : False := by
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 167 ≤ p4 := (gp_163_167 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 173 ≤ p5 := (gp_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hlo : 111 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 157 := (gp_157_163 hp3).resolve_right h3_cut
    have hlist := psl_111_157 hlo hhi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_97_109_113 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_base1 hm0 (by norm_num) h3d) hpf
    · exact elim_97_109_127 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3) hpf
    · exact elim_97_109_131 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_base1 hm0 (by norm_num) h3d) hpf
    · exact elim_97_109_137 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_137_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_109_139 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_139_6 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_109_149 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7) hpf
    · exact elim_97_109_151 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_151_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_109_157 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_157_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf

private lemma elim_97_113_127 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 127 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 113 ∣ m) (h3d : 127 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (113^2+113+1) * 113 ^ (2 * m.factorization 113) ≤ (113^2) * sigma 1 (113 ^ (2 * m.factorization 113))) (hl3 : (127^4+127^3+127^2+127+1) * 127 ^ (2 * m.factorization 127) ≤ (127^4) * sigma 1 (127 ^ (2 * m.factorization 127)))
    (hpf : m.primeFactors = {97, 113, 127, p4, p5}) : False := by
  by_cases h4_cut : 191 ≤ p4
  · have h5_cut : 193 ≤ p5 := (gp_191_193 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 129 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 181 := (gp_181_191 hp4).resolve_right h4_cut
    have hlist := psl_129_181 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 337 347 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_337_347 hp5) (by norm_num)
    · exact cm5 307 311 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_307_311 hp5) (by norm_num)
    · exact cm5 293 307 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_293_307 hp5) (by norm_num)
    · exact cm5 257 263 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_257_263 hp5) (by norm_num)
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_251_257 hp5) (by norm_num)
    · exact cm5 233 239 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_233_239 hp5) (by norm_num)
    · exact cm5 223 227 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_223_227 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_199_211 hp5) (by norm_num)
    · exact cm5 197 199 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_181_5 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_197_199 hp5) (by norm_num)

private lemma elim_97_113_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 113 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (113^2+113+1) * 113 ^ (2 * m.factorization 113) ≤ (113^2) * sigma 1 (113 ^ (2 * m.factorization 113))) (hl3 : (131^2+131+1) * 131 ^ (2 * m.factorization 131) ≤ (131^2) * sigma 1 (131 ^ (2 * m.factorization 131)))
    (hpf : m.primeFactors = {97, 113, 131, p4, p5}) : False := by
  by_cases h4_cut : 181 ≤ p4
  · have h5_cut : 191 ≤ p5 := (gp_181_191 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 133 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 179 := (gp_179_181 hp4).resolve_right h4_cut
    have hlist := psl_133_179 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 283 293 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_283_293 hp5) (by norm_num)
    · exact cm5 277 281 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_277_281 hp5) (by norm_num)
    · exact cm5 241 251 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_241_251 hp5) (by norm_num)
    · exact cm5 239 241 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_239_241 hp5) (by norm_num)
    · exact cm5 223 227 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_223_227 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_199_211 hp5) (by norm_num)
    · exact cm5 191 193 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_191_193 hp5) (by norm_num)

private lemma elim_97_113_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 113 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (113^2+113+1) * 113 ^ (2 * m.factorization 113) ≤ (113^2) * sigma 1 (113 ^ (2 * m.factorization 113))) (hl3 : 6660472840687 * 137 ^ (2 * m.factorization 137) ≤ 6611856250609 * sigma 1 (137 ^ (2 * m.factorization 137)))
    (hpf : m.primeFactors = {97, 113, 137, p4, p5}) : False := by
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := (gp_179_181 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 139 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 173 := (gp_173_179 hp4).resolve_right h4_cut
    have hlist := psl_139_173 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 251 257 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_251_257 hp5) (by norm_num)
    · exact cm5 223 227 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_223_227 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_193_197 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_181_191 hp5) (by norm_num)

private lemma elim_97_113_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 113 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (113^2+113+1) * 113 ^ (2 * m.factorization 113) ≤ (113^2) * sigma 1 (113 ^ (2 * m.factorization 113))) (hl3 : 52397831856399875954504761 * 139 ^ (2 * m.factorization 139) ≤ 52020869037289085480011921 * sigma 1 (139 ^ (2 * m.factorization 139)))
    (hpf : m.primeFactors = {97, 113, 139, p4, p5}) : False := by
  by_cases h4_cut : 179 ≤ p4
  · have h5_cut : 181 ≤ p5 := (gp_179_181 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 173 := (gp_173_179 hp4).resolve_right h4_cut
    have hlist := psl_141_173 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_211_223 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_193_197 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_181_191 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_181_191 hp5) (by norm_num)

private lemma elim_97_113_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 113 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (113^2+113+1) * 113 ^ (2 * m.factorization 113) ≤ (113^2) * sigma 1 (113 ^ (2 * m.factorization 113))) (hl3 : (149^4+149^3+149^2+149+1) * 149 ^ (2 * m.factorization 149) ≤ (149^4) * sigma 1 (149 ^ (2 * m.factorization 149)))
    (hpf : m.primeFactors = {97, 113, 149, p4, p5}) : False := by
  by_cases h4_cut : 173 ≤ p4
  · have h5_cut : 179 ≤ p5 := (gp_173_179 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 151 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 167 := (gp_167_173 hp4).resolve_right h4_cut
    have hlist := psl_151_167 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_193_197 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_181_191 hp5) (by norm_num)
    · exact cm5 179 181 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_179_181 hp5) (by norm_num)
    · exact cm5 173 179 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_base1 hm0 (by norm_num) h4d) (gp_173_179 hp5) (by norm_num)

private lemma elim_97_113_151 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 151 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 113 ∣ m) (h3d : 151 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (113^2+113+1) * 113 ^ (2 * m.factorization 113) ≤ (113^2) * sigma 1 (113 ^ (2 * m.factorization 113))) (hl3 : 11932937665657 * 151 ^ (2 * m.factorization 151) ≤ 11853911588401 * sigma 1 (151 ^ (2 * m.factorization 151)))
    (hpf : m.primeFactors = {97, 113, 151, p4, p5}) : False := by
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 173 ≤ p5 := (gp_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 153 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 163 := (gp_163_167 hp4).resolve_right h4_cut
    have hlist := psl_153_163 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_181_191 hp5) (by norm_num)
    · exact cm5 173 179 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_173_179 hp5) (by norm_num)

private lemma elim_97_113_157 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 157 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 113 ∣ m) (h3d : 157 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (113^2+113+1) * 113 ^ (2 * m.factorization 113) ≤ (113^2) * sigma 1 (113 ^ (2 * m.factorization 113))) (hl3 : 15072072291907 * 157 ^ (2 * m.factorization 157) ≤ 14976071831449 * sigma 1 (157 ^ (2 * m.factorization 157)))
    (hpf : m.primeFactors = {97, 113, 157, p4, p5}) : False := by
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 173 ≤ p5 := (gp_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 159 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 163 := (gp_163_167 hp4).resolve_right h4_cut
    have hlist := psl_159_163 hlo hhi hp4
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact cm5 167 173 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_167_173 hp5) (by norm_num)

private lemma elim_97_113 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h23 : 113 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 113 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (113^2+113+1) * 113 ^ (2 * m.factorization 113) ≤ (113^2) * sigma 1 (113 ^ (2 * m.factorization 113)))
    (hpf : m.primeFactors = {97, 113, p3, p4, p5}) : False := by
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 167 ≤ p4 := (gp_163_167 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 173 ≤ p5 := (gp_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hlo : 115 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 157 := (gp_157_163 hp3).resolve_right h3_cut
    have hlist := psl_115_157 hlo hhi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_97_113_127 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_std_2_m3 hm0 (by norm_num) h3d (by norm_num) hm3) hpf
    · exact elim_97_113_131 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_base1 hm0 (by norm_num) h3d) hpf
    · exact elim_97_113_137 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_137_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_113_139 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_139_6 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_113_149 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7) hpf
    · exact elim_97_113_151 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_151_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_113_157 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_157_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf

private lemma elim_97_127_131 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 131 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 127 ∣ m) (h3d : 131 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (127^4+127^3+127^2+127+1) * 127 ^ (2 * m.factorization 127) ≤ (127^4) * sigma 1 (127 ^ (2 * m.factorization 127))) (hl3 : (131^2+131+1) * 131 ^ (2 * m.factorization 131) ≤ (131^2) * sigma 1 (131 ^ (2 * m.factorization 131)))
    (hpf : m.primeFactors = {97, 127, 131, p4, p5}) : False := by
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 173 ≤ p5 := (gp_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 133 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 163 := (gp_163_167 hp4).resolve_right h4_cut
    have hlist := psl_133_163 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cm5 223 227 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_137_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_223_227 hp5) (by norm_num)
    · exact cm5 211 223 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_211_223 hp5) (by norm_num)
    · exact cm5 197 199 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_197_199 hp5) (by norm_num)
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_193_197 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_181_191 hp5) (by norm_num)
    · exact cm5 173 179 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_173_179 hp5) (by norm_num)

private lemma elim_97_127_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 127 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (127^4+127^3+127^2+127+1) * 127 ^ (2 * m.factorization 127) ≤ (127^4) * sigma 1 (127 ^ (2 * m.factorization 127))) (hl3 : 6660472840687 * 137 ^ (2 * m.factorization 137) ≤ 6611856250609 * sigma 1 (137 ^ (2 * m.factorization 137)))
    (hpf : m.primeFactors = {97, 127, 137, p4, p5}) : False := by
  by_cases h4_cut : 167 ≤ p4
  · have h5_cut : 173 ≤ p5 := (gp_167_173 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 139 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 163 := (gp_163_167 hp4).resolve_right h4_cut
    have hlist := psl_139_163 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl
    · exact cm5 199 211 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_199_211 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_181_191 hp5) (by norm_num)
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_181_191 hp5) (by norm_num)
    · exact cm5 173 179 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_173_179 hp5) (by norm_num)
    · exact cm5 167 173 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_163_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_167_173 hp5) (by norm_num)

private lemma elim_97_127_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 127 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (127^4+127^3+127^2+127+1) * 127 ^ (2 * m.factorization 127) ≤ (127^4) * sigma 1 (127 ^ (2 * m.factorization 127))) (hl3 : 52397831856399875954504761 * 139 ^ (2 * m.factorization 139) ≤ 52020869037289085480011921 * sigma 1 (139 ^ (2 * m.factorization 139)))
    (hpf : m.primeFactors = {97, 127, 139, p4, p5}) : False := by
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 167 ≤ p5 := (gp_163_167 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 157 := (gp_157_163 hp4).resolve_right h4_cut
    have hlist := psl_141_157 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact cm5 181 191 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_181_191 hp5) (by norm_num)
    · exact cm5 173 179 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_173_179 hp5) (by norm_num)
    · exact cm5 167 173 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_167_173 hp5) (by norm_num)

private lemma elim_97_127_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 127 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (127^4+127^3+127^2+127+1) * 127 ^ (2 * m.factorization 127) ≤ (127^4) * sigma 1 (127 ^ (2 * m.factorization 127))) (hl3 : (149^4+149^3+149^2+149+1) * 149 ^ (2 * m.factorization 149) ≤ (149^4) * sigma 1 (149 ^ (2 * m.factorization 149)))
    (hpf : m.primeFactors = {97, 127, 149, p4, p5}) : False := by
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 163 ≤ p5 := (gp_157_163 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 151 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 151 := (gp_151_157 hp4).resolve_right h4_cut
    have hlist := psl_151_151 hlo hhi hp4
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact cm5 163 167 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_163_167 hp5) (by norm_num)

private lemma elim_97_127 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h23 : 127 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 127 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (127^4+127^3+127^2+127+1) * 127 ^ (2 * m.factorization 127) ≤ (127^4) * sigma 1 (127 ^ (2 * m.factorization 127)))
    (hpf : m.primeFactors = {97, 127, p3, p4, p5}) : False := by
  by_cases h3_cut : 151 ≤ p3
  · have h4_cut : 157 ≤ p4 := (gp_151_157 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 163 ≤ p5 := (gp_157_163 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hlo : 129 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 149 := (gp_149_151 hp3).resolve_right h3_cut
    have hlist := psl_129_149 hlo hhi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    · exact elim_97_127_131 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_base1 hm0 (by norm_num) h3d) hpf
    · exact elim_97_127_137 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_137_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_127_139 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_139_6 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_127_149 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7) hpf

private lemma elim_97_131_137 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 137 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 131 ∣ m) (h3d : 137 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (131^2+131+1) * 131 ^ (2 * m.factorization 131) ≤ (131^2) * sigma 1 (131 ^ (2 * m.factorization 131))) (hl3 : 6660472840687 * 137 ^ (2 * m.factorization 137) ≤ 6611856250609 * sigma 1 (137 ^ (2 * m.factorization 137)))
    (hpf : m.primeFactors = {97, 131, 137, p4, p5}) : False := by
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 167 ≤ p5 := (gp_163_167 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 139 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 157 := (gp_157_163 hp4).resolve_right h4_cut
    have hlist := psl_139_157 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    · exact cm5 193 197 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_139_6 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_193_197 hp5) (by norm_num)
    · exact cm5 173 179 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_173_179 hp5) (by norm_num)
    · exact cm5 173 179 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_173_179 hp5) (by norm_num)
    · exact cm5 167 173 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_167_173 hp5) (by norm_num)

private lemma elim_97_131_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 131 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (131^2+131+1) * 131 ^ (2 * m.factorization 131) ≤ (131^2) * sigma 1 (131 ^ (2 * m.factorization 131))) (hl3 : 52397831856399875954504761 * 139 ^ (2 * m.factorization 139) ≤ 52020869037289085480011921 * sigma 1 (139 ^ (2 * m.factorization 139)))
    (hpf : m.primeFactors = {97, 131, 139, p4, p5}) : False := by
  by_cases h4_cut : 163 ≤ p4
  · have h5_cut : 167 ≤ p5 := (gp_163_167 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 157 := (gp_157_163 hp4).resolve_right h4_cut
    have hlist := psl_141_157 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact cm5 173 179 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_173_179 hp5) (by norm_num)
    · exact cm5 167 173 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_167_173 hp5) (by norm_num)
    · exact cm5 163 167 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_157_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_163_167 hp5) (by norm_num)

private lemma elim_97_131_149 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 149 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 131 ∣ m) (h3d : 149 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (131^2+131+1) * 131 ^ (2 * m.factorization 131) ≤ (131^2) * sigma 1 (131 ^ (2 * m.factorization 131))) (hl3 : (149^4+149^3+149^2+149+1) * 149 ^ (2 * m.factorization 149) ≤ (149^4) * sigma 1 (149 ^ (2 * m.factorization 149)))
    (hpf : m.primeFactors = {97, 131, 149, p4, p5}) : False := by
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 163 ≤ p5 := (gp_157_163 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 151 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 151 := (gp_151_157 hp4).resolve_right h4_cut
    have hlist := psl_151_151 hlo hhi hp4
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact cm5 157 163 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_157_163 hp5) (by norm_num)

private lemma elim_97_131 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h23 : 131 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 131 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : (131^2+131+1) * 131 ^ (2 * m.factorization 131) ≤ (131^2) * sigma 1 (131 ^ (2 * m.factorization 131)))
    (hpf : m.primeFactors = {97, 131, p3, p4, p5}) : False := by
  by_cases h3_cut : 151 ≤ p3
  · have h4_cut : 157 ≤ p4 := (gp_151_157 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 163 ≤ p5 := (gp_157_163 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hlo : 133 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 149 := (gp_149_151 hp3).resolve_right h3_cut
    have hlist := psl_133_149 hlo hhi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact elim_97_131_137 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_137_3 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_131_139 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_139_6 hm0 h3d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_131_149 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_std_2_m7 hm0 (by norm_num) h3d (by decide) hm7) hpf

private lemma elim_97_137_139 {m p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h34 : 139 < p4) (h45 : p4 < p5)
    (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 137 ∣ m) (h3d : 139 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 6660472840687 * 137 ^ (2 * m.factorization 137) ≤ 6611856250609 * sigma 1 (137 ^ (2 * m.factorization 137))) (hl3 : 52397831856399875954504761 * 139 ^ (2 * m.factorization 139) ≤ 52020869037289085480011921 * sigma 1 (139 ^ (2 * m.factorization 139)))
    (hpf : m.primeFactors = {97, 137, 139, p4, p5}) : False := by
  by_cases h4_cut : 157 ≤ p4
  · have h5_cut : 163 ≤ p5 := (gp_157_163 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 (by norm_num) (by norm_num) h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut (by norm_num)
  · have hlo : 141 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 151 := (gp_151_157 hp4).resolve_right h4_cut
    have hlist := psl_141_151 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact cm5 163 167 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_std_2_m7 hm0 (by norm_num) h4d (by decide) hm7) (gp_163_167 hp5) (by norm_num)
    · exact cm5 157 163 hm0 heq hp5 h45 hpf hl1 hl2 hl3 (lo_151_3 hm0 h4d hm3 hm7 heq hs_e hbads) (gp_157_163 hp5) (by norm_num)

private lemma elim_97_137 {m p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h23 : 137 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : 137 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hl1 : 62065212901958868055012327674641 * 97 ^ (2 * m.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * m.factorization 97))) (hl2 : 6660472840687 * 137 ^ (2 * m.factorization 137) ≤ 6611856250609 * sigma 1 (137 ^ (2 * m.factorization 137)))
    (hpf : m.primeFactors = {97, 137, p3, p4, p5}) : False := by
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := (gp_149_151 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 157 ≤ p5 := (gp_151_157 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 (by norm_num) h23 h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut (by norm_num)
  · have hlo : 139 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 139 := (gp_139_149 hp3).resolve_right h3_cut
    have hlist := psl_139_139 hlo hhi hp3
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_97_137_139 hm0 hm3 hm7 heq hs_e hbads h34 h45 hp4 hp5 hp4_o hp5_o h1d h2d h3d h4d hl1 hl2 (lo_139_6 hm0 h3d hm3 hm7 heq hs_e hbads) hpf

private lemma elim_97 {m p2 p3 p4 p5 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hbads : HBads m)
    (h12 : 97 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1)
    (h1d : 97 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m)
    (hpf : m.primeFactors = {97, p2, p3, p4, p5}) : False := by
  have hl1 := lo_97_8 hm0 h1d hm3 hm7 heq hs_e hbads
  by_cases h2_cut : 139 ≤ p2
  · have h3_cut : 149 ≤ p3 := (gp_139_149 hp3).resolve_left (not_le_of_gt (lt_of_le_of_lt h2_cut h23))
    have h4_cut : 151 ≤ p4 := (gp_149_151 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 157 ≤ p5 := (gp_151_157 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    exact elim_upper_m5 hm0 heq (by norm_num) hp2 hp3 hp4 hp5 h12 h23 h34 h45 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl h2_cut h3_cut h4_cut h5_cut (by norm_num)
  · have hlo : 99 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hhi : p2 ≤ 137 := (gp_137_139 hp2).resolve_right h2_cut
    have hlist := psl_99_137 hlo hhi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_97_101 hm0 hm3 hm7 heq hs_e hbads h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hl1 (lo_base1 hm0 (by norm_num) h2d) hpf
    · exact elim_97_103 hm0 hm3 hm7 heq hs_e hbads h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hl1 (lo_std_2_m3 hm0 (by norm_num) h2d (by norm_num) hm3) hpf
    · exact elim_97_107 hm0 hm3 hm7 heq hs_e hbads h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hl1 (lo_107_6 hm0 h2d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_109 hm0 hm3 hm7 heq hs_e hbads h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hl1 (lo_109_5 hm0 h2d hm3 hm7 heq hs_e hbads) hpf
    · exact elim_97_113 hm0 hm3 hm7 heq hs_e hbads h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hl1 (lo_base1 hm0 (by norm_num) h2d) hpf
    · exact elim_97_127 hm0 hm3 hm7 heq hs_e hbads h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hl1 (lo_std_2_m3 hm0 (by norm_num) h2d (by norm_num) hm3) hpf
    · exact elim_97_131 hm0 hm3 hm7 heq hs_e hbads h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hl1 (lo_base1 hm0 (by norm_num) h2d) hpf
    · exact elim_97_137 hm0 hm3 hm7 heq hs_e hbads h23 h34 h45 hp3 hp4 hp5 hp3_o hp4_o hp5_o h1d h2d h3d h4d hl1 (lo_137_3 hm0 h2d hm3 hm7 heq hs_e hbads) hpf

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro m hodd hc5 hge97 h97d hm3 hm7 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, h12, h23, h34, h45, hp1, hp2, hp3, hp4, hp5, h1d, h2d, h3d, h4d, h5d, hpf⟩ :=
    omega5_decompose hm0 hc5
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp2_o := hodd_p hp2 h2d; have hp3_o := hodd_p hp3 h3d
  have hp4_o := hodd_p hp4 h4d; have hp5_o := hodd_p hp5 h5d
  have hp1_eq : p1 = 97 := by
    have hmem : 97 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h97d, hm0⟩
    rw [hpf] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hle : p1 ≤ 97 := by rcases hmem with rfl | rfl | rfl | rfl | rfl <;> linarith only [h12, h23, h34, h45]
    exact Nat.le_antisymm hle (hge97 p1 hp1 h1d)
  subst hp1_eq
  have hbads : HBads m := ⟨hs3, hs5, hs7, hs17, hs19, hs29, hs31, hs41, hs43, hs53, hs67⟩
  exact elim_97 hm0 hm3 hm7 heq hs_e hbads h12 h23 h34 h45 hp2 hp3 hp4 hp5 hp2_o hp3_o hp4_o hp5_o h1d h2d h3d h4d hpf

