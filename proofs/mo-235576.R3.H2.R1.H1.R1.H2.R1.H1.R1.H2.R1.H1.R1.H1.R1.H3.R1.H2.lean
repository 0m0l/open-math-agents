import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2` (`ω(m) = 4, p1 = 29, 853 ≤ p2 ≤ 907`)

Eliminates the sub-band `853 ≤ p2 ≤ 907` completely.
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

private abbrev HBads (m : ℕ) : Prop :=
  ¬ 3 ∣ sigma 1 (m ^ 2) ∧ ¬ 5 ∣ sigma 1 (m ^ 2) ∧ ¬ 7 ∣ sigma 1 (m ^ 2) ∧ ¬ 17 ∣ sigma 1 (m ^ 2) ∧ ¬ 19 ∣ sigma 1 (m ^ 2) ∧ ¬ 29 ∣ sigma 1 (m ^ 2) ∧ ¬ 31 ∣ sigma 1 (m ^ 2) ∧ ¬ 41 ∣ sigma 1 (m ^ 2) ∧ ¬ 43 ∣ sigma 1 (m ^ 2) ∧ ¬ 53 ∣ sigma 1 (m ^ 2) ∧ ¬ 67 ∣ sigma 1 (m ^ 2)

private structure Ctx (m : ℕ) : Prop where
  hm0 : m ≠ 0
  hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m
  hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m
  heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1
  hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)
  hb : HBads m
  h841 : 841 ∣ m

private lemma lb1 {m p : ℕ} (hx : Ctx m) (hp : p.Prime) (hd : p ∣ m) :
    (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hx.hm0).mp hd
  have h := sigma_p2e_lower hp he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lm3 {m p : ℕ} (hx : Ctx m) (hp : p.Prime) (hd : p ∣ m) (hp3 : p % 3 = 1) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he2 : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hx.hm0).mp (hx.hm3 p hp hd hp3)
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lm7 {m p : ℕ} (hx : Ctx m) (hp : p.Prime) (hd : p ∣ m) (hp7 : p % 7 = 2 ∨ p % 7 = 4) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he2 : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hx.hm0).mp (hx.hm7 p hp hd hp7)
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma c3 {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 : ℕ}
    (hx : Ctx m) (hp4 : p4.Prime) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p1 < p2 ∧ p2 < p3 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧
      27 * (d1 * d2 * d3 * 1) ≤ 26 * (n1 * n2 * n3 * 1)) : False := by
  rcases hchk with ⟨hp1, hp2, hp3, h12, h23, hd1, hd2, hd3, hr⟩
  exact close_lo3 hx.hm0 hx.heq hp1 hp2 hp3 hp4 h12 h23 h34 hpf hd1 hd2 hd3 hl1 hl2 hl3 hr

private lemma cm4 {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 : ℕ}
    (Nlo Mup : ℕ) (hx : Ctx m) (hp4 : p4.Prime) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p1 < p2 ∧ p2 < p3 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ 1 < p1 ∧ 1 < p2 ∧ 1 < p3 ∧ 1 < Mup ∧
      27 * (d1 * d2 * d3 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * (Nlo ^ 2 + Nlo + 1)) ∧
      26 * (p1 * p2 * p3 * Mup) < 27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (Mup - 1))) : False := by
  rcases hchk with ⟨hp1, hp2, hp3, h12, h23, hd1, hd2, hd3, h11, h21, h31, hM1, hr_lo, hr_up⟩
  exact close_mono4 Nlo Mup hx.hm0 hx.heq hp1 hp2 hp3 hp4 h12 h23 h34 hpf hd1 hd2 hd3 h11 h21 h31 hM1 hl1 hl2 hl3 hsplit hr_lo hr_up

private lemma cm4u {m p1 p2 p3 p4 n1 d1 n2 d2 n3 d3 un1 ud1 un2 ud2 un3 ud3 : ℕ}
    (Nlo Mup : ℕ) (hx : Ctx m) (hp4 : p4.Prime) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hu1 : ud1 * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ un1 * p1 ^ (2 * m.factorization p1) ∧ ud1 ≤ p1 ^ (2 * m.factorization p1))
    (hu2 : ud2 * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ un2 * p2 ^ (2 * m.factorization p2) ∧ ud2 ≤ p2 ^ (2 * m.factorization p2))
    (hu3 : ud3 * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ un3 * p3 ^ (2 * m.factorization p3) ∧ ud3 ≤ p3 ^ (2 * m.factorization p3))
    (hsplit : p4 ≤ Nlo ∨ Mup ≤ p4)
    (hchk : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p1 < p2 ∧ p2 < p3 ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ 1 < Mup ∧
      27 * (d1 * d2 * d3 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * (Nlo ^ 2 + Nlo + 1)) ∧
      26 * (un1 * un2 * un3 * Mup) < 27 * (ud1 * ud2 * ud3 * (Mup - 1))) : False := by
  rcases hchk with ⟨hp1, hp2, hp3, h12, h23, hd1, hd2, hd3, hM1, hr_lo, hr_up⟩
  exact close_mono4_u Nlo Mup hx.hm0 hx.heq hp1 hp2 hp3 hp4 h12 h23 h34 hpf hd1 hd2 hd3 hM1 hl1 hl2 hl3 hu1.1 hu2.1 hu3.1 hu1.2 hu2.2 hu3.2 hsplit hr_lo hr_up

private lemma up_29_2 {m : ℕ} (ha : m.factorization 29 = 2) :
    707281 * sigma 1 (29 ^ (2 * m.factorization 29)) ≤ 732541 * 29 ^ (2 * m.factorization 29) ∧
    707281 ≤ 29 ^ (2 * m.factorization 29) := by
  rw [ha, show 2 * 2 = 4 by rfl, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private lemma up_eq1 {m p : ℕ} (hp : p.Prime) (ha : m.factorization p = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) ≤ (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ∧
    p ^ 2 ≤ p ^ (2 * m.factorization p) := by
  rw [ha, mul_one, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  constructor
  · ring_nf; exact le_rfl
  · exact le_rfl

private lemma lo_gt1 {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) (hne : m.factorization p ≠ 1) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤
      p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization p := by omega
  have h := sigma_p2e_lower hp he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma gp_1291_1297 {q : ℕ} (hq : q.Prime) : q ≤ 1291 ∨ 1297 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1297_1301 {q : ℕ} (hq : q.Prime) : q ≤ 1297 ∨ 1301 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1303_1307 {q : ℕ} (hq : q.Prime) : q ≤ 1303 ∨ 1307 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1307_1319 {q : ℕ} (hq : q.Prime) : q ≤ 1307 ∨ 1319 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1319_1321 {q : ℕ} (hq : q.Prime) : q ≤ 1319 ∨ 1321 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1321_1327 {q : ℕ} (hq : q.Prime) : q ≤ 1321 ∨ 1327 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1327_1361 {q : ℕ} (hq : q.Prime) : q ≤ 1327 ∨ 1361 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1361_1367 {q : ℕ} (hq : q.Prime) : q ≤ 1361 ∨ 1367 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1367_1373 {q : ℕ} (hq : q.Prime) : q ≤ 1367 ∨ 1373 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1373_1381 {q : ℕ} (hq : q.Prime) : q ≤ 1373 ∨ 1381 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1381_1399 {q : ℕ} (hq : q.Prime) : q ≤ 1381 ∨ 1399 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1399_1409 {q : ℕ} (hq : q.Prime) : q ≤ 1399 ∨ 1409 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1409_1423 {q : ℕ} (hq : q.Prime) : q ≤ 1409 ∨ 1423 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1423_1427 {q : ℕ} (hq : q.Prime) : q ≤ 1423 ∨ 1427 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1427_1429 {q : ℕ} (hq : q.Prime) : q ≤ 1427 ∨ 1429 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1429_1433 {q : ℕ} (hq : q.Prime) : q ≤ 1429 ∨ 1433 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1433_1439 {q : ℕ} (hq : q.Prime) : q ≤ 1433 ∨ 1439 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1439_1447 {q : ℕ} (hq : q.Prime) : q ≤ 1439 ∨ 1447 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1447_1451 {q : ℕ} (hq : q.Prime) : q ≤ 1447 ∨ 1451 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1451_1453 {q : ℕ} (hq : q.Prime) : q ≤ 1451 ∨ 1453 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1453_1459 {q : ℕ} (hq : q.Prime) : q ≤ 1453 ∨ 1459 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1459_1471 {q : ℕ} (hq : q.Prime) : q ≤ 1459 ∨ 1471 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1471_1481 {q : ℕ} (hq : q.Prime) : q ≤ 1471 ∨ 1481 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1481_1483 {q : ℕ} (hq : q.Prime) : q ≤ 1481 ∨ 1483 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1483_1487 {q : ℕ} (hq : q.Prime) : q ≤ 1483 ∨ 1487 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1489_1493 {q : ℕ} (hq : q.Prime) : q ≤ 1489 ∨ 1493 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1493_1499 {q : ℕ} (hq : q.Prime) : q ≤ 1493 ∨ 1499 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1499_1511 {q : ℕ} (hq : q.Prime) : q ≤ 1499 ∨ 1511 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1511_1523 {q : ℕ} (hq : q.Prime) : q ≤ 1511 ∨ 1523 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1523_1531 {q : ℕ} (hq : q.Prime) : q ≤ 1523 ∨ 1531 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1531_1543 {q : ℕ} (hq : q.Prime) : q ≤ 1531 ∨ 1543 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1543_1549 {q : ℕ} (hq : q.Prime) : q ≤ 1543 ∨ 1549 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1549_1553 {q : ℕ} (hq : q.Prime) : q ≤ 1549 ∨ 1553 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1553_1559 {q : ℕ} (hq : q.Prime) : q ≤ 1553 ∨ 1559 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1559_1567 {q : ℕ} (hq : q.Prime) : q ≤ 1559 ∨ 1567 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1567_1571 {q : ℕ} (hq : q.Prime) : q ≤ 1567 ∨ 1571 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1571_1579 {q : ℕ} (hq : q.Prime) : q ≤ 1571 ∨ 1579 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1579_1583 {q : ℕ} (hq : q.Prime) : q ≤ 1579 ∨ 1583 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1583_1597 {q : ℕ} (hq : q.Prime) : q ≤ 1583 ∨ 1597 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1597_1601 {q : ℕ} (hq : q.Prime) : q ≤ 1597 ∨ 1601 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1601_1607 {q : ℕ} (hq : q.Prime) : q ≤ 1601 ∨ 1607 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1607_1609 {q : ℕ} (hq : q.Prime) : q ≤ 1607 ∨ 1609 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1609_1613 {q : ℕ} (hq : q.Prime) : q ≤ 1609 ∨ 1613 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1613_1619 {q : ℕ} (hq : q.Prime) : q ≤ 1613 ∨ 1619 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1619_1621 {q : ℕ} (hq : q.Prime) : q ≤ 1619 ∨ 1621 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1621_1627 {q : ℕ} (hq : q.Prime) : q ≤ 1621 ∨ 1627 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1627_1637 {q : ℕ} (hq : q.Prime) : q ≤ 1627 ∨ 1637 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1637_1657 {q : ℕ} (hq : q.Prime) : q ≤ 1637 ∨ 1657 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1657_1663 {q : ℕ} (hq : q.Prime) : q ≤ 1657 ∨ 1663 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1663_1667 {q : ℕ} (hq : q.Prime) : q ≤ 1663 ∨ 1667 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1669_1693 {q : ℕ} (hq : q.Prime) : q ≤ 1669 ∨ 1693 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1693_1697 {q : ℕ} (hq : q.Prime) : q ≤ 1693 ∨ 1697 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1699_1709 {q : ℕ} (hq : q.Prime) : q ≤ 1699 ∨ 1709 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1709_1721 {q : ℕ} (hq : q.Prime) : q ≤ 1709 ∨ 1721 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1723_1733 {q : ℕ} (hq : q.Prime) : q ≤ 1723 ∨ 1733 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1733_1741 {q : ℕ} (hq : q.Prime) : q ≤ 1733 ∨ 1741 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1741_1747 {q : ℕ} (hq : q.Prime) : q ≤ 1741 ∨ 1747 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1747_1753 {q : ℕ} (hq : q.Prime) : q ≤ 1747 ∨ 1753 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1753_1759 {q : ℕ} (hq : q.Prime) : q ≤ 1753 ∨ 1759 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1759_1777 {q : ℕ} (hq : q.Prime) : q ≤ 1759 ∨ 1777 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1777_1783 {q : ℕ} (hq : q.Prime) : q ≤ 1777 ∨ 1783 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1783_1787 {q : ℕ} (hq : q.Prime) : q ≤ 1783 ∨ 1787 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1787_1789 {q : ℕ} (hq : q.Prime) : q ≤ 1787 ∨ 1789 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1789_1801 {q : ℕ} (hq : q.Prime) : q ≤ 1789 ∨ 1801 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1801_1811 {q : ℕ} (hq : q.Prime) : q ≤ 1801 ∨ 1811 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1811_1823 {q : ℕ} (hq : q.Prime) : q ≤ 1811 ∨ 1823 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1823_1831 {q : ℕ} (hq : q.Prime) : q ≤ 1823 ∨ 1831 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1831_1847 {q : ℕ} (hq : q.Prime) : q ≤ 1831 ∨ 1847 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1847_1861 {q : ℕ} (hq : q.Prime) : q ≤ 1847 ∨ 1861 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1861_1867 {q : ℕ} (hq : q.Prime) : q ≤ 1861 ∨ 1867 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1867_1871 {q : ℕ} (hq : q.Prime) : q ≤ 1867 ∨ 1871 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1871_1873 {q : ℕ} (hq : q.Prime) : q ≤ 1871 ∨ 1873 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1873_1877 {q : ℕ} (hq : q.Prime) : q ≤ 1873 ∨ 1877 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1879_1889 {q : ℕ} (hq : q.Prime) : q ≤ 1879 ∨ 1889 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1889_1901 {q : ℕ} (hq : q.Prime) : q ≤ 1889 ∨ 1901 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1901_1907 {q : ℕ} (hq : q.Prime) : q ≤ 1901 ∨ 1907 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1907_1913 {q : ℕ} (hq : q.Prime) : q ≤ 1907 ∨ 1913 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1913_1931 {q : ℕ} (hq : q.Prime) : q ≤ 1913 ∨ 1931 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1931_1933 {q : ℕ} (hq : q.Prime) : q ≤ 1931 ∨ 1933 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1933_1949 {q : ℕ} (hq : q.Prime) : q ≤ 1933 ∨ 1949 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1949_1951 {q : ℕ} (hq : q.Prime) : q ≤ 1949 ∨ 1951 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1951_1973 {q : ℕ} (hq : q.Prime) : q ≤ 1951 ∨ 1973 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1973_1979 {q : ℕ} (hq : q.Prime) : q ≤ 1973 ∨ 1979 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1979_1987 {q : ℕ} (hq : q.Prime) : q ≤ 1979 ∨ 1987 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1987_1993 {q : ℕ} (hq : q.Prime) : q ≤ 1987 ∨ 1993 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1993_1997 {q : ℕ} (hq : q.Prime) : q ≤ 1993 ∨ 1997 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_1999_2003 {q : ℕ} (hq : q.Prime) : q ≤ 1999 ∨ 2003 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2003_2011 {q : ℕ} (hq : q.Prime) : q ≤ 2003 ∨ 2011 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2011_2017 {q : ℕ} (hq : q.Prime) : q ≤ 2011 ∨ 2017 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2017_2027 {q : ℕ} (hq : q.Prime) : q ≤ 2017 ∨ 2027 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2029_2039 {q : ℕ} (hq : q.Prime) : q ≤ 2029 ∨ 2039 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2039_2053 {q : ℕ} (hq : q.Prime) : q ≤ 2039 ∨ 2053 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2053_2063 {q : ℕ} (hq : q.Prime) : q ≤ 2053 ∨ 2063 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2063_2069 {q : ℕ} (hq : q.Prime) : q ≤ 2063 ∨ 2069 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2069_2081 {q : ℕ} (hq : q.Prime) : q ≤ 2069 ∨ 2081 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2083_2087 {q : ℕ} (hq : q.Prime) : q ≤ 2083 ∨ 2087 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2089_2099 {q : ℕ} (hq : q.Prime) : q ≤ 2089 ∨ 2099 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2099_2111 {q : ℕ} (hq : q.Prime) : q ≤ 2099 ∨ 2111 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2111_2113 {q : ℕ} (hq : q.Prime) : q ≤ 2111 ∨ 2113 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2113_2129 {q : ℕ} (hq : q.Prime) : q ≤ 2113 ∨ 2129 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2131_2137 {q : ℕ} (hq : q.Prime) : q ≤ 2131 ∨ 2137 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2143_2153 {q : ℕ} (hq : q.Prime) : q ≤ 2143 ∨ 2153 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2153_2161 {q : ℕ} (hq : q.Prime) : q ≤ 2153 ∨ 2161 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2161_2179 {q : ℕ} (hq : q.Prime) : q ≤ 2161 ∨ 2179 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2179_2203 {q : ℕ} (hq : q.Prime) : q ≤ 2179 ∨ 2203 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2203_2207 {q : ℕ} (hq : q.Prime) : q ≤ 2203 ∨ 2207 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2207_2213 {q : ℕ} (hq : q.Prime) : q ≤ 2207 ∨ 2213 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2213_2221 {q : ℕ} (hq : q.Prime) : q ≤ 2213 ∨ 2221 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2221_2237 {q : ℕ} (hq : q.Prime) : q ≤ 2221 ∨ 2237 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2237_2239 {q : ℕ} (hq : q.Prime) : q ≤ 2237 ∨ 2239 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2243_2251 {q : ℕ} (hq : q.Prime) : q ≤ 2243 ∨ 2251 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2251_2267 {q : ℕ} (hq : q.Prime) : q ≤ 2251 ∨ 2267 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2269_2273 {q : ℕ} (hq : q.Prime) : q ≤ 2269 ∨ 2273 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2273_2281 {q : ℕ} (hq : q.Prime) : q ≤ 2273 ∨ 2281 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2287_2293 {q : ℕ} (hq : q.Prime) : q ≤ 2287 ∨ 2293 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2297_2309 {q : ℕ} (hq : q.Prime) : q ≤ 2297 ∨ 2309 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2309_2311 {q : ℕ} (hq : q.Prime) : q ≤ 2309 ∨ 2311 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2311_2333 {q : ℕ} (hq : q.Prime) : q ≤ 2311 ∨ 2333 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2333_2339 {q : ℕ} (hq : q.Prime) : q ≤ 2333 ∨ 2339 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2341_2347 {q : ℕ} (hq : q.Prime) : q ≤ 2341 ∨ 2347 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2347_2351 {q : ℕ} (hq : q.Prime) : q ≤ 2347 ∨ 2351 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2351_2357 {q : ℕ} (hq : q.Prime) : q ≤ 2351 ∨ 2357 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2357_2371 {q : ℕ} (hq : q.Prime) : q ≤ 2357 ∨ 2371 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2371_2377 {q : ℕ} (hq : q.Prime) : q ≤ 2371 ∨ 2377 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2383_2389 {q : ℕ} (hq : q.Prime) : q ≤ 2383 ∨ 2389 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2389_2393 {q : ℕ} (hq : q.Prime) : q ≤ 2389 ∨ 2393 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2393_2399 {q : ℕ} (hq : q.Prime) : q ≤ 2393 ∨ 2399 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2399_2411 {q : ℕ} (hq : q.Prime) : q ≤ 2399 ∨ 2411 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2417_2423 {q : ℕ} (hq : q.Prime) : q ≤ 2417 ∨ 2423 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2423_2437 {q : ℕ} (hq : q.Prime) : q ≤ 2423 ∨ 2437 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2437_2441 {q : ℕ} (hq : q.Prime) : q ≤ 2437 ∨ 2441 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2447_2459 {q : ℕ} (hq : q.Prime) : q ≤ 2447 ∨ 2459 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2467_2473 {q : ℕ} (hq : q.Prime) : q ≤ 2467 ∨ 2473 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2477_2503 {q : ℕ} (hq : q.Prime) : q ≤ 2477 ∨ 2503 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2503_2521 {q : ℕ} (hq : q.Prime) : q ≤ 2503 ∨ 2521 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2521_2531 {q : ℕ} (hq : q.Prime) : q ≤ 2521 ∨ 2531 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2543_2549 {q : ℕ} (hq : q.Prime) : q ≤ 2543 ∨ 2549 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2551_2557 {q : ℕ} (hq : q.Prime) : q ≤ 2551 ∨ 2557 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2557_2579 {q : ℕ} (hq : q.Prime) : q ≤ 2557 ∨ 2579 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2579_2591 {q : ℕ} (hq : q.Prime) : q ≤ 2579 ∨ 2591 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2591_2593 {q : ℕ} (hq : q.Prime) : q ≤ 2591 ∨ 2593 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2593_2609 {q : ℕ} (hq : q.Prime) : q ≤ 2593 ∨ 2609 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2609_2617 {q : ℕ} (hq : q.Prime) : q ≤ 2609 ∨ 2617 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2621_2633 {q : ℕ} (hq : q.Prime) : q ≤ 2621 ∨ 2633 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2633_2647 {q : ℕ} (hq : q.Prime) : q ≤ 2633 ∨ 2647 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2647_2657 {q : ℕ} (hq : q.Prime) : q ≤ 2647 ∨ 2657 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2663_2671 {q : ℕ} (hq : q.Prime) : q ≤ 2663 ∨ 2671 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2677_2683 {q : ℕ} (hq : q.Prime) : q ≤ 2677 ∨ 2683 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2683_2687 {q : ℕ} (hq : q.Prime) : q ≤ 2683 ∨ 2687 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2753_2767 {q : ℕ} (hq : q.Prime) : q ≤ 2753 ∨ 2767 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2803_2819 {q : ℕ} (hq : q.Prime) : q ≤ 2803 ∨ 2819 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2819_2833 {q : ℕ} (hq : q.Prime) : q ≤ 2819 ∨ 2833 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2843_2851 {q : ℕ} (hq : q.Prime) : q ≤ 2843 ∨ 2851 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2861_2879 {q : ℕ} (hq : q.Prime) : q ≤ 2861 ∨ 2879 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2887_2897 {q : ℕ} (hq : q.Prime) : q ≤ 2887 ∨ 2897 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2909_2917 {q : ℕ} (hq : q.Prime) : q ≤ 2909 ∨ 2917 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2917_2927 {q : ℕ} (hq : q.Prime) : q ≤ 2917 ∨ 2927 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2927_2939 {q : ℕ} (hq : q.Prime) : q ≤ 2927 ∨ 2939 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2939_2953 {q : ℕ} (hq : q.Prime) : q ≤ 2939 ∨ 2953 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_2971_2999 {q : ℕ} (hq : q.Prime) : q ≤ 2971 ∨ 2999 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3079_3083 {q : ℕ} (hq : q.Prime) : q ≤ 3079 ∨ 3083 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3089_3109 {q : ℕ} (hq : q.Prime) : q ≤ 3089 ∨ 3109 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3137_3163 {q : ℕ} (hq : q.Prime) : q ≤ 3137 ∨ 3163 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3209_3217 {q : ℕ} (hq : q.Prime) : q ≤ 3209 ∨ 3217 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_3229_3251 {q : ℕ} (hq : q.Prime) : q ≤ 3229 ∨ 3251 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma psl_853_907 {q : ℕ} (h1 : 853 ≤ q) (h2 : q ≤ 907) (hq : q.Prime) :
    q ∈ ({853, 857, 859, 863, 877, 881, 883, 887, 907} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_855_914 {q : ℕ} (h1 : 855 ≤ q) (h2 : q ≤ 914) (hq : q.Prime) :
    q ∈ ({857, 859, 863, 877, 881, 883, 887, 907, 911} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_915_973 {q : ℕ} (h1 : 915 ≤ q) (h2 : q ≤ 973) (hq : q.Prime) :
    q ∈ ({919, 929, 937, 941, 947, 953, 967, 971} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_855_973 {q : ℕ} (h1 : 855 ≤ q) (h2 : q ≤ 973) (hq : q.Prime) :
    q ∈ ({857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971} : Finset ℕ) := by
  by_cases hm : q ≤ 914
  · have h := psl_855_914 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_915_973 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_974_1032 {q : ℕ} (h1 : 974 ≤ q) (h2 : q ≤ 1032) (hq : q.Prime) :
    q ∈ ({977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1033_1091 {q : ℕ} (h1 : 1033 ≤ q) (h2 : q ≤ 1091) (hq : q.Prime) :
    q ∈ ({1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_974_1091 {q : ℕ} (h1 : 974 ≤ q) (h2 : q ≤ 1091) (hq : q.Prime) :
    q ∈ ({977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091} : Finset ℕ) := by
  by_cases hm : q ≤ 1032
  · have h := psl_974_1032 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1033_1091 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_855_1091 {q : ℕ} (h1 : 855 ≤ q) (h2 : q ≤ 1091) (hq : q.Prime) :
    q ∈ ({857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091} : Finset ℕ) := by
  by_cases hm : q ≤ 973
  · have h := psl_855_973 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_974_1091 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1092_1150 {q : ℕ} (h1 : 1092 ≤ q) (h2 : q ≤ 1150) (hq : q.Prime) :
    q ∈ ({1093, 1097, 1103, 1109, 1117, 1123, 1129} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1151_1209 {q : ℕ} (h1 : 1151 ≤ q) (h2 : q ≤ 1209) (hq : q.Prime) :
    q ∈ ({1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1092_1209 {q : ℕ} (h1 : 1092 ≤ q) (h2 : q ≤ 1209) (hq : q.Prime) :
    q ∈ ({1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  by_cases hm : q ≤ 1150
  · have h := psl_1092_1150 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1151_1209 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1210_1268 {q : ℕ} (h1 : 1210 ≤ q) (h2 : q ≤ 1268) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1269_1327 {q : ℕ} (h1 : 1269 ≤ q) (h2 : q ≤ 1327) (hq : q.Prime) :
    q ∈ ({1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1210_1327 {q : ℕ} (h1 : 1210 ≤ q) (h2 : q ≤ 1327) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327} : Finset ℕ) := by
  by_cases hm : q ≤ 1268
  · have h := psl_1210_1268 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1269_1327 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1092_1327 {q : ℕ} (h1 : 1092 ≤ q) (h2 : q ≤ 1327) (hq : q.Prime) :
    q ∈ ({1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327} : Finset ℕ) := by
  by_cases hm : q ≤ 1209
  · have h := psl_1092_1209 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1210_1327 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_855_1327 {q : ℕ} (h1 : 855 ≤ q) (h2 : q ≤ 1327) (hq : q.Prime) :
    q ∈ ({857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327} : Finset ℕ) := by
  by_cases hm : q ≤ 1091
  · have h := psl_855_1091 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1092_1327 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_859_917 {q : ℕ} (h1 : 859 ≤ q) (h2 : q ≤ 917) (hq : q.Prime) :
    q ∈ ({859, 863, 877, 881, 883, 887, 907, 911} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_918_976 {q : ℕ} (h1 : 918 ≤ q) (h2 : q ≤ 976) (hq : q.Prime) :
    q ∈ ({919, 929, 937, 941, 947, 953, 967, 971} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_859_976 {q : ℕ} (h1 : 859 ≤ q) (h2 : q ≤ 976) (hq : q.Prime) :
    q ∈ ({859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971} : Finset ℕ) := by
  by_cases hm : q ≤ 917
  · have h := psl_859_917 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_918_976 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_977_1035 {q : ℕ} (h1 : 977 ≤ q) (h2 : q ≤ 1035) (hq : q.Prime) :
    q ∈ ({977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1036_1093 {q : ℕ} (h1 : 1036 ≤ q) (h2 : q ≤ 1093) (hq : q.Prime) :
    q ∈ ({1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_977_1093 {q : ℕ} (h1 : 977 ≤ q) (h2 : q ≤ 1093) (hq : q.Prime) :
    q ∈ ({977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  by_cases hm : q ≤ 1035
  · have h := psl_977_1035 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1036_1093 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_859_1093 {q : ℕ} (h1 : 859 ≤ q) (h2 : q ≤ 1093) (hq : q.Prime) :
    q ∈ ({859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  by_cases hm : q ≤ 976
  · have h := psl_859_976 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_977_1093 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1094_1152 {q : ℕ} (h1 : 1094 ≤ q) (h2 : q ≤ 1152) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129, 1151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1153_1210 {q : ℕ} (h1 : 1153 ≤ q) (h2 : q ≤ 1210) (hq : q.Prime) :
    q ∈ ({1153, 1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1094_1210 {q : ℕ} (h1 : 1094 ≤ q) (h2 : q ≤ 1210) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  by_cases hm : q ≤ 1152
  · have h := psl_1094_1152 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1153_1210 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1211_1269 {q : ℕ} (h1 : 1211 ≤ q) (h2 : q ≤ 1269) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1270_1327 {q : ℕ} (h1 : 1270 ≤ q) (h2 : q ≤ 1327) (hq : q.Prime) :
    q ∈ ({1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1211_1327 {q : ℕ} (h1 : 1211 ≤ q) (h2 : q ≤ 1327) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327} : Finset ℕ) := by
  by_cases hm : q ≤ 1269
  · have h := psl_1211_1269 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1270_1327 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1094_1327 {q : ℕ} (h1 : 1094 ≤ q) (h2 : q ≤ 1327) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327} : Finset ℕ) := by
  by_cases hm : q ≤ 1210
  · have h := psl_1094_1210 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1211_1327 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_859_1327 {q : ℕ} (h1 : 859 ≤ q) (h2 : q ≤ 1327) (hq : q.Prime) :
    q ∈ ({859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327} : Finset ℕ) := by
  by_cases hm : q ≤ 1093
  · have h := psl_859_1093 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1094_1327 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_861_919 {q : ℕ} (h1 : 861 ≤ q) (h2 : q ≤ 919) (hq : q.Prime) :
    q ∈ ({863, 877, 881, 883, 887, 907, 911, 919} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_920_977 {q : ℕ} (h1 : 920 ≤ q) (h2 : q ≤ 977) (hq : q.Prime) :
    q ∈ ({929, 937, 941, 947, 953, 967, 971, 977} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_861_977 {q : ℕ} (h1 : 861 ≤ q) (h2 : q ≤ 977) (hq : q.Prime) :
    q ∈ ({863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977} : Finset ℕ) := by
  by_cases hm : q ≤ 919
  · have h := psl_861_919 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_920_977 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_978_1036 {q : ℕ} (h1 : 978 ≤ q) (h2 : q ≤ 1036) (hq : q.Prime) :
    q ∈ ({983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1037_1094 {q : ℕ} (h1 : 1037 ≤ q) (h2 : q ≤ 1094) (hq : q.Prime) :
    q ∈ ({1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_978_1094 {q : ℕ} (h1 : 978 ≤ q) (h2 : q ≤ 1094) (hq : q.Prime) :
    q ∈ ({983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  by_cases hm : q ≤ 1036
  · have h := psl_978_1036 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1037_1094 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_861_1094 {q : ℕ} (h1 : 861 ≤ q) (h2 : q ≤ 1094) (hq : q.Prime) :
    q ∈ ({863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  by_cases hm : q ≤ 977
  · have h := psl_861_977 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_978_1094 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1095_1153 {q : ℕ} (h1 : 1095 ≤ q) (h2 : q ≤ 1153) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1154_1211 {q : ℕ} (h1 : 1154 ≤ q) (h2 : q ≤ 1211) (hq : q.Prime) :
    q ∈ ({1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1095_1211 {q : ℕ} (h1 : 1095 ≤ q) (h2 : q ≤ 1211) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  by_cases hm : q ≤ 1153
  · have h := psl_1095_1153 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1154_1211 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1212_1269 {q : ℕ} (h1 : 1212 ≤ q) (h2 : q ≤ 1269) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1212_1327 {q : ℕ} (h1 : 1212 ≤ q) (h2 : q ≤ 1327) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327} : Finset ℕ) := by
  by_cases hm : q ≤ 1269
  · have h := psl_1212_1269 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1270_1327 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1095_1327 {q : ℕ} (h1 : 1095 ≤ q) (h2 : q ≤ 1327) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327} : Finset ℕ) := by
  by_cases hm : q ≤ 1211
  · have h := psl_1095_1211 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1212_1327 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_861_1327 {q : ℕ} (h1 : 861 ≤ q) (h2 : q ≤ 1327) (hq : q.Prime) :
    q ∈ ({863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327} : Finset ℕ) := by
  by_cases hm : q ≤ 1094
  · have h := psl_861_1094 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1095_1327 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_865_922 {q : ℕ} (h1 : 865 ≤ q) (h2 : q ≤ 922) (hq : q.Prime) :
    q ∈ ({877, 881, 883, 887, 907, 911, 919} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_923_979 {q : ℕ} (h1 : 923 ≤ q) (h2 : q ≤ 979) (hq : q.Prime) :
    q ∈ ({929, 937, 941, 947, 953, 967, 971, 977} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_865_979 {q : ℕ} (h1 : 865 ≤ q) (h2 : q ≤ 979) (hq : q.Prime) :
    q ∈ ({877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977} : Finset ℕ) := by
  by_cases hm : q ≤ 922
  · have h := psl_865_922 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_923_979 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_980_1036 {q : ℕ} (h1 : 980 ≤ q) (h2 : q ≤ 1036) (hq : q.Prime) :
    q ∈ ({983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1037_1093 {q : ℕ} (h1 : 1037 ≤ q) (h2 : q ≤ 1093) (hq : q.Prime) :
    q ∈ ({1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_980_1093 {q : ℕ} (h1 : 980 ≤ q) (h2 : q ≤ 1093) (hq : q.Prime) :
    q ∈ ({983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  by_cases hm : q ≤ 1036
  · have h := psl_980_1036 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1037_1093 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_865_1093 {q : ℕ} (h1 : 865 ≤ q) (h2 : q ≤ 1093) (hq : q.Prime) :
    q ∈ ({877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  by_cases hm : q ≤ 979
  · have h := psl_865_979 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_980_1093 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1094_1150 {q : ℕ} (h1 : 1094 ≤ q) (h2 : q ≤ 1150) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1151_1207 {q : ℕ} (h1 : 1151 ≤ q) (h2 : q ≤ 1207) (hq : q.Prime) :
    q ∈ ({1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1094_1207 {q : ℕ} (h1 : 1094 ≤ q) (h2 : q ≤ 1207) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  by_cases hm : q ≤ 1150
  · have h := psl_1094_1150 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1151_1207 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1208_1264 {q : ℕ} (h1 : 1208 ≤ q) (h2 : q ≤ 1264) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1265_1321 {q : ℕ} (h1 : 1265 ≤ q) (h2 : q ≤ 1321) (hq : q.Prime) :
    q ∈ ({1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1208_1321 {q : ℕ} (h1 : 1208 ≤ q) (h2 : q ≤ 1321) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321} : Finset ℕ) := by
  by_cases hm : q ≤ 1264
  · have h := psl_1208_1264 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1265_1321 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1094_1321 {q : ℕ} (h1 : 1094 ≤ q) (h2 : q ≤ 1321) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321} : Finset ℕ) := by
  by_cases hm : q ≤ 1207
  · have h := psl_1094_1207 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1208_1321 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_865_1321 {q : ℕ} (h1 : 865 ≤ q) (h2 : q ≤ 1321) (hq : q.Prime) :
    q ∈ ({877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321} : Finset ℕ) := by
  by_cases hm : q ≤ 1093
  · have h := psl_865_1093 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1094_1321 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_879_934 {q : ℕ} (h1 : 879 ≤ q) (h2 : q ≤ 934) (hq : q.Prime) :
    q ∈ ({881, 883, 887, 907, 911, 919, 929} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_935_989 {q : ℕ} (h1 : 935 ≤ q) (h2 : q ≤ 989) (hq : q.Prime) :
    q ∈ ({937, 941, 947, 953, 967, 971, 977, 983} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_879_989 {q : ℕ} (h1 : 879 ≤ q) (h2 : q ≤ 989) (hq : q.Prime) :
    q ∈ ({881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983} : Finset ℕ) := by
  by_cases hm : q ≤ 934
  · have h := psl_879_934 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_935_989 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_990_1045 {q : ℕ} (h1 : 990 ≤ q) (h2 : q ≤ 1045) (hq : q.Prime) :
    q ∈ ({991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1046_1100 {q : ℕ} (h1 : 1046 ≤ q) (h2 : q ≤ 1100) (hq : q.Prime) :
    q ∈ ({1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_990_1100 {q : ℕ} (h1 : 990 ≤ q) (h2 : q ≤ 1100) (hq : q.Prime) :
    q ∈ ({991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 1045
  · have h := psl_990_1045 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1046_1100 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_879_1100 {q : ℕ} (h1 : 879 ≤ q) (h2 : q ≤ 1100) (hq : q.Prime) :
    q ∈ ({881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 989
  · have h := psl_879_989 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_990_1100 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1101_1156 {q : ℕ} (h1 : 1101 ≤ q) (h2 : q ≤ 1156) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1157_1211 {q : ℕ} (h1 : 1157 ≤ q) (h2 : q ≤ 1211) (hq : q.Prime) :
    q ∈ ({1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1101_1211 {q : ℕ} (h1 : 1101 ≤ q) (h2 : q ≤ 1211) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  by_cases hm : q ≤ 1156
  · have h := psl_1101_1156 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1157_1211 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1212_1266 {q : ℕ} (h1 : 1212 ≤ q) (h2 : q ≤ 1266) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1267_1321 {q : ℕ} (h1 : 1267 ≤ q) (h2 : q ≤ 1321) (hq : q.Prime) :
    q ∈ ({1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1212_1321 {q : ℕ} (h1 : 1212 ≤ q) (h2 : q ≤ 1321) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321} : Finset ℕ) := by
  by_cases hm : q ≤ 1266
  · have h := psl_1212_1266 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1267_1321 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1101_1321 {q : ℕ} (h1 : 1101 ≤ q) (h2 : q ≤ 1321) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321} : Finset ℕ) := by
  by_cases hm : q ≤ 1211
  · have h := psl_1101_1211 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1212_1321 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_879_1321 {q : ℕ} (h1 : 879 ≤ q) (h2 : q ≤ 1321) (hq : q.Prime) :
    q ∈ ({881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321} : Finset ℕ) := by
  by_cases hm : q ≤ 1100
  · have h := psl_879_1100 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1101_1321 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_883_937 {q : ℕ} (h1 : 883 ≤ q) (h2 : q ≤ 937) (hq : q.Prime) :
    q ∈ ({883, 887, 907, 911, 919, 929, 937} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_938_992 {q : ℕ} (h1 : 938 ≤ q) (h2 : q ≤ 992) (hq : q.Prime) :
    q ∈ ({941, 947, 953, 967, 971, 977, 983, 991} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_883_992 {q : ℕ} (h1 : 883 ≤ q) (h2 : q ≤ 992) (hq : q.Prime) :
    q ∈ ({883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991} : Finset ℕ) := by
  by_cases hm : q ≤ 937
  · have h := psl_883_937 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_938_992 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_993_1047 {q : ℕ} (h1 : 993 ≤ q) (h2 : q ≤ 1047) (hq : q.Prime) :
    q ∈ ({997, 1009, 1013, 1019, 1021, 1031, 1033, 1039} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1048_1101 {q : ℕ} (h1 : 1048 ≤ q) (h2 : q ≤ 1101) (hq : q.Prime) :
    q ∈ ({1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_993_1101 {q : ℕ} (h1 : 993 ≤ q) (h2 : q ≤ 1101) (hq : q.Prime) :
    q ∈ ({997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 1047
  · have h := psl_993_1047 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1048_1101 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_883_1101 {q : ℕ} (h1 : 883 ≤ q) (h2 : q ≤ 1101) (hq : q.Prime) :
    q ∈ ({883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 992
  · have h := psl_883_992 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_993_1101 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1102_1156 {q : ℕ} (h1 : 1102 ≤ q) (h2 : q ≤ 1156) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1157_1210 {q : ℕ} (h1 : 1157 ≤ q) (h2 : q ≤ 1210) (hq : q.Prime) :
    q ∈ ({1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1102_1210 {q : ℕ} (h1 : 1102 ≤ q) (h2 : q ≤ 1210) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  by_cases hm : q ≤ 1156
  · have h := psl_1102_1156 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1157_1210 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1211_1265 {q : ℕ} (h1 : 1211 ≤ q) (h2 : q ≤ 1265) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1266_1319 {q : ℕ} (h1 : 1266 ≤ q) (h2 : q ≤ 1319) (hq : q.Prime) :
    q ∈ ({1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1211_1319 {q : ℕ} (h1 : 1211 ≤ q) (h2 : q ≤ 1319) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319} : Finset ℕ) := by
  by_cases hm : q ≤ 1265
  · have h := psl_1211_1265 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1266_1319 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1102_1319 {q : ℕ} (h1 : 1102 ≤ q) (h2 : q ≤ 1319) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319} : Finset ℕ) := by
  by_cases hm : q ≤ 1210
  · have h := psl_1102_1210 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1211_1319 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_883_1319 {q : ℕ} (h1 : 883 ≤ q) (h2 : q ≤ 1319) (hq : q.Prime) :
    q ∈ ({883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319} : Finset ℕ) := by
  by_cases hm : q ≤ 1101
  · have h := psl_883_1101 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1102_1319 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_885_937 {q : ℕ} (h1 : 885 ≤ q) (h2 : q ≤ 937) (hq : q.Prime) :
    q ∈ ({887, 907, 911, 919, 929, 937} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_938_990 {q : ℕ} (h1 : 938 ≤ q) (h2 : q ≤ 990) (hq : q.Prime) :
    q ∈ ({941, 947, 953, 967, 971, 977, 983} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_885_990 {q : ℕ} (h1 : 885 ≤ q) (h2 : q ≤ 990) (hq : q.Prime) :
    q ∈ ({887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983} : Finset ℕ) := by
  by_cases hm : q ≤ 937
  · have h := psl_885_937 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_938_990 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_991_1043 {q : ℕ} (h1 : 991 ≤ q) (h2 : q ≤ 1043) (hq : q.Prime) :
    q ∈ ({991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1044_1096 {q : ℕ} (h1 : 1044 ≤ q) (h2 : q ≤ 1096) (hq : q.Prime) :
    q ∈ ({1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_991_1096 {q : ℕ} (h1 : 991 ≤ q) (h2 : q ≤ 1096) (hq : q.Prime) :
    q ∈ ({991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  by_cases hm : q ≤ 1043
  · have h := psl_991_1043 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1044_1096 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_885_1096 {q : ℕ} (h1 : 885 ≤ q) (h2 : q ≤ 1096) (hq : q.Prime) :
    q ∈ ({887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093} : Finset ℕ) := by
  by_cases hm : q ≤ 990
  · have h := psl_885_990 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_991_1096 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1097_1149 {q : ℕ} (h1 : 1097 ≤ q) (h2 : q ≤ 1149) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1150_1202 {q : ℕ} (h1 : 1150 ≤ q) (h2 : q ≤ 1202) (hq : q.Prime) :
    q ∈ ({1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1097_1202 {q : ℕ} (h1 : 1097 ≤ q) (h2 : q ≤ 1202) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  by_cases hm : q ≤ 1149
  · have h := psl_1097_1149 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1150_1202 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1203_1255 {q : ℕ} (h1 : 1203 ≤ q) (h2 : q ≤ 1255) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1256_1307 {q : ℕ} (h1 : 1256 ≤ q) (h2 : q ≤ 1307) (hq : q.Prime) :
    q ∈ ({1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1203_1307 {q : ℕ} (h1 : 1203 ≤ q) (h2 : q ≤ 1307) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307} : Finset ℕ) := by
  by_cases hm : q ≤ 1255
  · have h := psl_1203_1255 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1256_1307 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1097_1307 {q : ℕ} (h1 : 1097 ≤ q) (h2 : q ≤ 1307) (hq : q.Prime) :
    q ∈ ({1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307} : Finset ℕ) := by
  by_cases hm : q ≤ 1202
  · have h := psl_1097_1202 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1203_1307 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_885_1307 {q : ℕ} (h1 : 885 ≤ q) (h2 : q ≤ 1307) (hq : q.Prime) :
    q ∈ ({887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307} : Finset ℕ) := by
  by_cases hm : q ≤ 1096
  · have h := psl_885_1096 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1097_1307 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_889_941 {q : ℕ} (h1 : 889 ≤ q) (h2 : q ≤ 941) (hq : q.Prime) :
    q ∈ ({907, 911, 919, 929, 937, 941} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_942_993 {q : ℕ} (h1 : 942 ≤ q) (h2 : q ≤ 993) (hq : q.Prime) :
    q ∈ ({947, 953, 967, 971, 977, 983, 991} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_889_993 {q : ℕ} (h1 : 889 ≤ q) (h2 : q ≤ 993) (hq : q.Prime) :
    q ∈ ({907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991} : Finset ℕ) := by
  by_cases hm : q ≤ 941
  · have h := psl_889_941 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_942_993 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_994_1046 {q : ℕ} (h1 : 994 ≤ q) (h2 : q ≤ 1046) (hq : q.Prime) :
    q ∈ ({997, 1009, 1013, 1019, 1021, 1031, 1033, 1039} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1047_1098 {q : ℕ} (h1 : 1047 ≤ q) (h2 : q ≤ 1098) (hq : q.Prime) :
    q ∈ ({1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_994_1098 {q : ℕ} (h1 : 994 ≤ q) (h2 : q ≤ 1098) (hq : q.Prime) :
    q ∈ ({997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 1046
  · have h := psl_994_1046 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1047_1098 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_889_1098 {q : ℕ} (h1 : 889 ≤ q) (h2 : q ≤ 1098) (hq : q.Prime) :
    q ∈ ({907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 993
  · have h := psl_889_993 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_994_1098 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1099_1151 {q : ℕ} (h1 : 1099 ≤ q) (h2 : q ≤ 1151) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1152_1203 {q : ℕ} (h1 : 1152 ≤ q) (h2 : q ≤ 1203) (hq : q.Prime) :
    q ∈ ({1153, 1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1099_1203 {q : ℕ} (h1 : 1099 ≤ q) (h2 : q ≤ 1203) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201} : Finset ℕ) := by
  by_cases hm : q ≤ 1151
  · have h := psl_1099_1151 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1152_1203 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1204_1255 {q : ℕ} (h1 : 1204 ≤ q) (h2 : q ≤ 1255) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1204_1307 {q : ℕ} (h1 : 1204 ≤ q) (h2 : q ≤ 1307) (hq : q.Prime) :
    q ∈ ({1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307} : Finset ℕ) := by
  by_cases hm : q ≤ 1255
  · have h := psl_1204_1255 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1256_1307 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1099_1307 {q : ℕ} (h1 : 1099 ≤ q) (h2 : q ≤ 1307) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307} : Finset ℕ) := by
  by_cases hm : q ≤ 1203
  · have h := psl_1099_1203 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1204_1307 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_889_1307 {q : ℕ} (h1 : 889 ≤ q) (h2 : q ≤ 1307) (hq : q.Prime) :
    q ∈ ({907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307} : Finset ℕ) := by
  by_cases hm : q ≤ 1098
  · have h := psl_889_1098 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1099_1307 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_909_956 {q : ℕ} (h1 : 909 ≤ q) (h2 : q ≤ 956) (hq : q.Prime) :
    q ∈ ({911, 919, 929, 937, 941, 947, 953} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_957_1004 {q : ℕ} (h1 : 957 ≤ q) (h2 : q ≤ 1004) (hq : q.Prime) :
    q ∈ ({967, 971, 977, 983, 991, 997} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_909_1004 {q : ℕ} (h1 : 909 ≤ q) (h2 : q ≤ 1004) (hq : q.Prime) :
    q ∈ ({911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997} : Finset ℕ) := by
  by_cases hm : q ≤ 956
  · have h := psl_909_956 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_957_1004 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1005_1052 {q : ℕ} (h1 : 1005 ≤ q) (h2 : q ≤ 1052) (hq : q.Prime) :
    q ∈ ({1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1053_1100 {q : ℕ} (h1 : 1053 ≤ q) (h2 : q ≤ 1100) (hq : q.Prime) :
    q ∈ ({1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1005_1100 {q : ℕ} (h1 : 1005 ≤ q) (h2 : q ≤ 1100) (hq : q.Prime) :
    q ∈ ({1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 1052
  · have h := psl_1005_1052 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1053_1100 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_909_1100 {q : ℕ} (h1 : 909 ≤ q) (h2 : q ≤ 1100) (hq : q.Prime) :
    q ∈ ({911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
  by_cases hm : q ≤ 1004
  · have h := psl_909_1004 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1005_1100 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1101_1148 {q : ℕ} (h1 : 1101 ≤ q) (h2 : q ≤ 1148) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1149_1196 {q : ℕ} (h1 : 1149 ≤ q) (h2 : q ≤ 1196) (hq : q.Prime) :
    q ∈ ({1151, 1153, 1163, 1171, 1181, 1187, 1193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1101_1196 {q : ℕ} (h1 : 1101 ≤ q) (h2 : q ≤ 1196) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193} : Finset ℕ) := by
  by_cases hm : q ≤ 1148
  · have h := psl_1101_1148 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1149_1196 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1197_1244 {q : ℕ} (h1 : 1197 ≤ q) (h2 : q ≤ 1244) (hq : q.Prime) :
    q ∈ ({1201, 1213, 1217, 1223, 1229, 1231, 1237} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1245_1291 {q : ℕ} (h1 : 1245 ≤ q) (h2 : q ≤ 1291) (hq : q.Prime) :
    q ∈ ({1249, 1259, 1277, 1279, 1283, 1289, 1291} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma psl_1197_1291 {q : ℕ} (h1 : 1197 ≤ q) (h2 : q ≤ 1291) (hq : q.Prime) :
    q ∈ ({1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291} : Finset ℕ) := by
  by_cases hm : q ≤ 1244
  · have h := psl_1197_1244 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1245_1291 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_1101_1291 {q : ℕ} (h1 : 1101 ≤ q) (h2 : q ≤ 1291) (hq : q.Prime) :
    q ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291} : Finset ℕ) := by
  by_cases hm : q ≤ 1196
  · have h := psl_1101_1196 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1197_1291 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma psl_909_1291 {q : ℕ} (h1 : 909 ≤ q) (h2 : q ≤ 1291) (hq : q.Prime) :
    q ∈ ({911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291} : Finset ℕ) := by
  by_cases hm : q ≤ 1100
  · have h := psl_909_1100 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  · have h := psl_1101_1291 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma lo_853_3 {m : ℕ} (hx : Ctx m) (hd : 853 ∣ m) :
    385659135509482843 * 853 ^ (2 * m.factorization 853) ≤ 385207014600327529 * sigma 1 (853 ^ (2 * m.factorization 853)) := by
  have hsq : 853 ^ 2 ∣ m := hx.hm3 853 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 853 := ((by norm_num : Nat.Prime 853).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 853 := by
    by_contra hlt
    have heqk : m.factorization 853 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (853 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 853), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 853) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_877_5 {m : ℕ} (hx : Ctx m) (hd : 877 ∣ m) :
    269458210250114253815773020047 * 877 ^ (2 * m.factorization 877) ≤ 269150960295439095031490496649 * sigma 1 (877 ^ (2 * m.factorization 877)) := by
  have hsq : 877 ^ 2 ∣ m := hx.hm3 877 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 877 := ((by norm_num : Nat.Prime 877).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 877 := by
    by_contra hlt
    have heqk : m.factorization 877 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (877 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 877), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 877 := by
    by_contra hlt
    have heqk : m.factorization 877 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (877 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 877), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 877 := by
    by_contra hlt
    have heqk : m.factorization 877 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (877 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 877), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 877) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_881_5 {m : ℕ} (hx : Ctx m) (hd : 881 ∣ m) :
    282002085693354792001351504411 * 881 ^ (2 * m.factorization 881) ≤ 281681992520036568627910696801 * sigma 1 (881 ^ (2 * m.factorization 881)) := by
  have he1 : 1 ≤ m.factorization 881 := ((by norm_num : Nat.Prime 881).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 881 := by
    by_contra hlt
    have heqk : m.factorization 881 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (881 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 881), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 881 := by
    by_contra hlt
    have heqk : m.factorization 881 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (881 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 881), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 881 := by
    by_contra hlt
    have heqk : m.factorization 881 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (881 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 881), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 881 := by
    by_contra hlt
    have heqk : m.factorization 881 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (881 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 881), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 881) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_907_5 {m : ℕ} (hx : Ctx m) (hd : 907 ∣ m) :
    377182869332354606600241676757 * 907 ^ (2 * m.factorization 907) ≤ 376767011703542749261101388249 * sigma 1 (907 ^ (2 * m.factorization 907)) := by
  have hsq : 907 ^ 2 ∣ m := hx.hm3 907 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 907 := ((by norm_num : Nat.Prime 907).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 907 := by
    by_contra hlt
    have heqk : m.factorization 907 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (907 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 907 := by
    by_contra hlt
    have heqk : m.factorization 907 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (907 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 907 := by
    by_contra hlt
    have heqk : m.factorization 907 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (907 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 907), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 907) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_971_3 {m : ℕ} (hx : Ctx m) (hd : 971 ∣ m) :
    839001766234416877 * 971 ^ (2 * m.factorization 971) ≤ 838137706742929321 * sigma 1 (971 ^ (2 * m.factorization 971)) := by
  have he1 : 1 ≤ m.factorization 971 := ((by norm_num : Nat.Prime 971).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 971 := by
    by_contra hlt
    have heqk : m.factorization 971 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 79 ∣ sigma 1 (971 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 971), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 971 := by
    by_contra hlt
    have heqk : m.factorization 971 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (971 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 971), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 971) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_977_5 {m : ℕ} (hx : Ctx m) (hd : 977 ∣ m) :
    793214022767771541397334146747 * 977 ^ (2 * m.factorization 977) ≤ 792402135334027660597541583649 * sigma 1 (977 ^ (2 * m.factorization 977)) := by
  have hsq : 977 ^ 2 ∣ m := hx.hm7 977 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 977 := ((by norm_num : Nat.Prime 977).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 977 := by
    by_contra hlt
    have heqk : m.factorization 977 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (977 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 977), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 977 := by
    by_contra hlt
    have heqk : m.factorization 977 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (977 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 977), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 977 := by
    by_contra hlt
    have heqk : m.factorization 977 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (977 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 977), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 977) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_983_2 {m : ℕ} (hx : Ctx m) (hd : 983 ∣ m) :
    934665260881 * 983 ^ (2 * m.factorization 983) ≤ 933714431521 * sigma 1 (983 ^ (2 * m.factorization 983)) := by
  have he1 : 1 ≤ m.factorization 983 := ((by norm_num : Nat.Prime 983).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 983 := by
    by_contra hlt
    have heqk : m.factorization 983 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 103 ∣ sigma 1 (983 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 983), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 103 (by norm_num) (by norm_num) euler_bad_103 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 983) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_991_3 {m : ℕ} (hx : Ctx m) (hd : 991 ∣ m) :
    948157286261299297 * 991 ^ (2 * m.factorization 991) ≤ 947200518061237441 * sigma 1 (991 ^ (2 * m.factorization 991)) := by
  have hsq : 991 ^ 2 ∣ m := hx.hm3 991 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 991 := ((by norm_num : Nat.Prime 991).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 991 := by
    by_contra hlt
    have heqk : m.factorization 991 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (991 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 991), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 991) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1021_5 {m : ℕ} (hx : Ctx m) (hd : 1021 ∣ m) :
    1232205069420837021133426682111 * 1021 ^ (2 * m.factorization 1021) ≤ 1230998208432178023071591788201 * sigma 1 (1021 ^ (2 * m.factorization 1021)) := by
  have hsq : 1021 ^ 2 ∣ m := hx.hm3 1021 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1021 := ((by norm_num : Nat.Prime 1021).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1021 := by
    by_contra hlt
    have heqk : m.factorization 1021 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1021 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1021), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1021 := by
    by_contra hlt
    have heqk : m.factorization 1021 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 197 ∣ sigma 1 (1021 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1021), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 197 (by norm_num) (by norm_num) euler_bad_197 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1021 := by
    by_contra hlt
    have heqk : m.factorization 1021 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1021 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1021), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1021) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1031_5 {m : ℕ} (hx : Ctx m) (hd : 1031 ∣ m) :
    1358338760044481087714791835161 * 1031 ^ (2 * m.factorization 1031) ≤ 1357021263671984015854738690801 * sigma 1 (1031 ^ (2 * m.factorization 1031)) := by
  have hsq : 1031 ^ 2 ∣ m := hx.hm7 1031 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1031 := ((by norm_num : Nat.Prime 1031).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1031 := by
    by_contra hlt
    have heqk : m.factorization 1031 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1031 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1031 := by
    by_contra hlt
    have heqk : m.factorization 1031 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1031 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1031 := by
    by_contra hlt
    have heqk : m.factorization 1031 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (1031 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1031), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1031) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1039_5 {m : ℕ} (hx : Ctx m) (hd : 1039 ∣ m) :
    1467484996098689051884268954801 * 1039 ^ (2 * m.factorization 1039) ≤ 1466072594754994452219317781601 * sigma 1 (1039 ^ (2 * m.factorization 1039)) := by
  have hsq : 1039 ^ 2 ∣ m := hx.hm3 1039 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1039 := ((by norm_num : Nat.Prime 1039).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1039 := by
    by_contra hlt
    have heqk : m.factorization 1039 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1039 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1039), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1039 := by
    by_contra hlt
    have heqk : m.factorization 1039 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1039 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1039), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1039 := by
    by_contra hlt
    have heqk : m.factorization 1039 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1039 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1039), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1039) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1049_2 {m : ℕ} (hx : Ctx m) (hd : 1049 ∣ m) :
    1212037782901 * 1049 ^ (2 * m.factorization 1049) ≤ 1210882360801 * sigma 1 (1049 ^ (2 * m.factorization 1049)) := by
  have he1 : 1 ≤ m.factorization 1049 := ((by norm_num : Nat.Prime 1049).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1049 := by
    by_contra hlt
    have heqk : m.factorization 1049 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 439 ∣ sigma 1 (1049 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1049), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 439 (by norm_num) (by norm_num) euler_bad_439 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1049) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1051_5 {m : ℕ} (hx : Ctx m) (hd : 1051 ∣ m) :
    1646040729817004980277960720261 * 1051 ^ (2 * m.factorization 1051) ≤ 1644474563565989751942777123001 * sigma 1 (1051 ^ (2 * m.factorization 1051)) := by
  have hsq : 1051 ^ 2 ∣ m := hx.hm3 1051 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1051 := ((by norm_num : Nat.Prime 1051).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1051 := by
    by_contra hlt
    have heqk : m.factorization 1051 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1051 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1051), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1051 := by
    by_contra hlt
    have heqk : m.factorization 1051 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (1051 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1051), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1051 := by
    by_contra hlt
    have heqk : m.factorization 1051 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1051 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1051), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1051) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1061_3 {m : ℕ} (hx : Ctx m) (hd : 1061 ∣ m) :
    1427913245040268267 * 1061 ^ (2 * m.factorization 1061) ≤ 1426567426713180361 * sigma 1 (1061 ^ (2 * m.factorization 1061)) := by
  have hsq : 1061 ^ 2 ∣ m := hx.hm7 1061 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1061 := ((by norm_num : Nat.Prime 1061).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1061 := by
    by_contra hlt
    have heqk : m.factorization 1061 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1061 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1061), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1061) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1087_3 {m : ℕ} (hx : Ctx m) (hd : 1087 ∣ m) :
    1651113709150307137 * 1087 ^ (2 * m.factorization 1087) ≤ 1649594745296443009 * sigma 1 (1087 ^ (2 * m.factorization 1087)) := by
  have hsq : 1087 ^ 2 ∣ m := hx.hm3 1087 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1087 := ((by norm_num : Nat.Prime 1087).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1087 := by
    by_contra hlt
    have heqk : m.factorization 1087 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1087 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1087), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1087) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1093_5 {m : ℕ} (hx : Ctx m) (hd : 1093 ∣ m) :
    2435561739614584773669373665143 * 1093 ^ (2 * m.factorization 1093) ≤ 2433333412313930990710847248249 * sigma 1 (1093 ^ (2 * m.factorization 1093)) := by
  have hsq : 1093 ^ 2 ∣ m := hx.hm3 1093 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1093 := ((by norm_num : Nat.Prime 1093).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1093 := by
    by_contra hlt
    have heqk : m.factorization 1093 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1093 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1093), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1093 := by
    by_contra hlt
    have heqk : m.factorization 1093 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (1093 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1093), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1093 := by
    by_contra hlt
    have heqk : m.factorization 1093 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1093 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1093), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1093) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1103_3 {m : ℕ} (hx : Ctx m) (hd : 1103 ∣ m) :
    1802382626809496593 * 1103 ^ (2 * m.factorization 1103) ≤ 1800748553711754529 * sigma 1 (1103 ^ (2 * m.factorization 1103)) := by
  have hsq : 1103 ^ 2 ∣ m := hx.hm7 1103 (by norm_num) hd (by decide)
  have he2 : 2 ≤ m.factorization 1103 := ((by norm_num : Nat.Prime 1103).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1103 := by
    by_contra hlt
    have heqk : m.factorization 1103 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1103 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1103), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1103) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1109_2 {m : ℕ} (hx : Ctx m) (hd : 1109 ∣ m) :
    1513972443181 * 1109 ^ (2 * m.factorization 1109) ≤ 1512607274161 * sigma 1 (1109 ^ (2 * m.factorization 1109)) := by
  have he1 : 1 ≤ m.factorization 1109 := ((by norm_num : Nat.Prime 1109).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1109 := by
    by_contra hlt
    have heqk : m.factorization 1109 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (1109 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1109), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1109) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1117_3 {m : ℕ} (hx : Ctx m) (hd : 1117 ∣ m) :
    1944052625982187267 * 1117 ^ (2 * m.factorization 1117) ≤ 1942312202861343769 * sigma 1 (1117 ^ (2 * m.factorization 1117)) := by
  have hsq : 1117 ^ 2 ∣ m := hx.hm3 1117 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1117 := ((by norm_num : Nat.Prime 1117).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1117 := by
    by_contra hlt
    have heqk : m.factorization 1117 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1117 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1117), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1117) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1123_5 {m : ℕ} (hx : Ctx m) (hd : 1123 ∣ m) :
    3192893714737489561249798235933 * 1123 ^ (2 * m.factorization 1123) ≤ 3190050532444758047838177756649 * sigma 1 (1123 ^ (2 * m.factorization 1123)) := by
  have hsq : 1123 ^ 2 ∣ m := hx.hm3 1123 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1123 := ((by norm_num : Nat.Prime 1123).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1123 := by
    by_contra hlt
    have heqk : m.factorization 1123 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1123 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1123), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1123 := by
    by_contra hlt
    have heqk : m.factorization 1123 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 113 ∣ sigma 1 (1123 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1123), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 113 (by norm_num) (by norm_num) euler_bad_113 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1123 := by
    by_contra hlt
    have heqk : m.factorization 1123 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1123 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1123), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1123) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1151_6 {m : ℕ} (hx : Ctx m) (hd : 1151 ∣ m) :
    5411047755429177909534014023847699713 * 1151 ^ (2 * m.factorization 1151) ≤ 5406346584486146477814175610273548801 * sigma 1 (1151 ^ (2 * m.factorization 1151)) := by
  have he1 : 1 ≤ m.factorization 1151 := ((by norm_num : Nat.Prime 1151).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (1151 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1151 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1151 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (1151 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1151 := by
    by_contra hlt
    have heqk : m.factorization 1151 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 463 ∣ sigma 1 (1151 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1151), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 463 (by norm_num) (by norm_num) euler_bad_463 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1151) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1171_3 {m : ℕ} (hx : Ctx m) (hd : 1171 ∣ m) :
    2580550745754701077 * 1171 ^ (2 * m.factorization 1171) ≤ 2578347030344150521 * sigma 1 (1171 ^ (2 * m.factorization 1171)) := by
  have hsq : 1171 ^ 2 ∣ m := hx.hm3 1171 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1171 := ((by norm_num : Nat.Prime 1171).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1171 := by
    by_contra hlt
    have heqk : m.factorization 1171 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1171 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1171), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1171) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1201_3 {m : ℕ} (hx : Ctx m) (hd : 1201 ∣ m) :
    3003445846130425207 * 1201 ^ (2 * m.factorization 1201) ≤ 3000945058581607201 * sigma 1 (1201 ^ (2 * m.factorization 1201)) := by
  have hsq : 1201 ^ 2 ∣ m := hx.hm3 1201 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1201 := ((by norm_num : Nat.Prime 1201).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1201 := by
    by_contra hlt
    have heqk : m.factorization 1201 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1201 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1201), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1201) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1213_5 {m : ℕ} (hx : Ctx m) (hd : 1213 ∣ m) :
    6901860700121203154729787223103 * 1213 ^ (2 * m.factorization 1213) ≤ 6896170790228275534651691767849 * sigma 1 (1213 ^ (2 * m.factorization 1213)) := by
  have hsq : 1213 ^ 2 ∣ m := hx.hm3 1213 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1213 := ((by norm_num : Nat.Prime 1213).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1213 := by
    by_contra hlt
    have heqk : m.factorization 1213 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1213 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1213), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1213 := by
    by_contra hlt
    have heqk : m.factorization 1213 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1213 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1213), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1213 := by
    by_contra hlt
    have heqk : m.factorization 1213 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1213 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1213), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1213) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1223_2 {m : ℕ} (hx : Ctx m) (hd : 1223 ∣ m) :
    2239036014961 * 1223 ^ (2 * m.factorization 1223) ≤ 2237205241441 * sigma 1 (1223 ^ (2 * m.factorization 1223)) := by
  have he1 : 1 ≤ m.factorization 1223 := ((by norm_num : Nat.Prime 1223).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1223 := by
    by_contra hlt
    have heqk : m.factorization 1223 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (1223 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1223) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1231_8 {m : ℕ} (hx : Ctx m) (hd : 1231 ∣ m) :
    27827986781526675197594881267427724530922506279297 * 1231 ^ (2 * m.factorization 1231) ≤ 27805380780891803812381562923587409563797467687681 * sigma 1 (1231 ^ (2 * m.factorization 1231)) := by
  have hsq : 1231 ^ 2 ∣ m := hx.hm3 1231 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1231 := ((by norm_num : Nat.Prime 1231).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1231 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 379 ∣ sigma 1 (1231 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 379 (by norm_num) (by norm_num) euler_bad_379 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1231 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (1231 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.2.2.2 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 79 ∣ sigma 1 (1231 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he8 : 8 ≤ m.factorization 1231 := by
    by_contra hlt
    have heqk : m.factorization 1231 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 3 ∣ sigma 1 (1231 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1231), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1231) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1279_3 {m : ℕ} (hx : Ctx m) (hd : 1279 ∣ m) :
    4380896142571925761 * 1279 ^ (2 * m.factorization 1279) ≤ 4377470891483128321 * sigma 1 (1279 ^ (2 * m.factorization 1279)) := by
  have hsq : 1279 ^ 2 ∣ m := hx.hm3 1279 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1279 := ((by norm_num : Nat.Prime 1279).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1279 := by
    by_contra hlt
    have heqk : m.factorization 1279 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (1279 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1279), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1279) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1289_5 {m : ℕ} (hx : Ctx m) (hd : 1289 ∣ m) :
    12672614616704105816141363266051 * 1289 ^ (2 * m.factorization 1289) ≤ 12662783263238858255384077491601 * sigma 1 (1289 ^ (2 * m.factorization 1289)) := by
  have he1 : 1 ≤ m.factorization 1289 := ((by norm_num : Nat.Prime 1289).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1289 := by
    by_contra hlt
    have heqk : m.factorization 1289 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 127 ∣ sigma 1 (1289 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1289), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 127 (by norm_num) (by norm_num) euler_bad_127 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1289 := by
    by_contra hlt
    have heqk : m.factorization 1289 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (1289 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1289), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1289 := by
    by_contra hlt
    have heqk : m.factorization 1289 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (1289 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1289), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1289 := by
    by_contra hlt
    have heqk : m.factorization 1289 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (1289 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1289), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1289) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1291_3 {m : ℕ} (hx : Ctx m) (hd : 1291 ∣ m) :
    4633338027872695597 * 1291 ^ (2 * m.factorization 1291) ≤ 4629749075101299241 * sigma 1 (1291 ^ (2 * m.factorization 1291)) := by
  have hsq : 1291 ^ 2 ∣ m := hx.hm3 1291 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1291 := ((by norm_num : Nat.Prime 1291).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1291 := by
    by_contra hlt
    have heqk : m.factorization 1291 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1291 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1291), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1291) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1307_3 {m : ℕ} (hx : Ctx m) (hd : 1307 ∣ m) :
    4988683322107922557 * 1307 ^ (2 * m.factorization 1307) ≤ 4984866425916562249 * sigma 1 (1307 ^ (2 * m.factorization 1307)) := by
  have he1 : 1 ≤ m.factorization 1307 := ((by norm_num : Nat.Prime 1307).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1307 := by
    by_contra hlt
    have heqk : m.factorization 1307 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 31 ∣ sigma 1 (1307 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1307), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 1307 := by
    by_contra hlt
    have heqk : m.factorization 1307 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 101 ∣ sigma 1 (1307 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1307), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 101 (by norm_num) (by norm_num) euler_bad_101 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1307) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1319_2 {m : ℕ} (hx : Ctx m) (hd : 1319 ∣ m) :
    3029064822961 * 1319 ^ (2 * m.factorization 1319) ≤ 3026768337121 * sigma 1 (1319 ^ (2 * m.factorization 1319)) := by
  have he1 : 1 ≤ m.factorization 1319 := ((by norm_num : Nat.Prime 1319).dvd_iff_one_le_factorization hx.hm0).mp hd
  have he2 : 2 ≤ m.factorization 1319 := by
    by_contra hlt
    have heqk : m.factorization 1319 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 79 ∣ sigma 1 (1319 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1319), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1319) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_1321_5 {m : ℕ} (hx : Ctx m) (hd : 1321 ∣ m) :
    16194109165415342056977240528611 * 1321 ^ (2 * m.factorization 1321) ≤ 16181850188000190397585130581201 * sigma 1 (1321 ^ (2 * m.factorization 1321)) := by
  have hsq : 1321 ^ 2 ∣ m := hx.hm3 1321 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 1321 := ((by norm_num : Nat.Prime 1321).pow_dvd_iff_le_factorization hx.hm0).mp hsq
  have he3 : 3 ≤ m.factorization 1321 := by
    by_contra hlt
    have heqk : m.factorization 1321 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (1321 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1321), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 1321 := by
    by_contra hlt
    have heqk : m.factorization 1321 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (1321 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1321), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 1321 := by
    by_contra hlt
    have heqk : m.factorization 1321 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (1321 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 1321), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hx.hb.1 (dvd_sigma_of_factorization_eq hx.hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 1321) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma e_29_853 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 853 < p3) (h34 : p3 < p4) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h2d : 853 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 853, p3, p4}) : False := by
  have hl1 := lo_29_e2 hx.hm0 hx.h841
  have hl2 := lo_853_3 hx h2d
  by_cases h3_cut : 1361 ≤ p3
  · have h4_cut : 1367 ≤ p4 := (gp_1361_1367 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 855 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1327 := (gp_1327_1361 hp3).resolve_right h3_cut
    have hp3_list := psl_855_1327 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 3229 3251 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3229_3251 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 3209 3217 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3209_3217 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 3137 3163 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3137_3163 hp4) (by norm_num)
    ·
      have hl3 := lo_877_5 hx h3d
      exact cm4 2971 2999 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2971_2999 hp4) (by norm_num)
    ·
      have hl3 := lo_881_5 hx h3d
      by_cases ha_1_0 : m.factorization 29 = 2
      ·
        exact cm4u 2927 2939 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_1_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_2927_2939 hp4) (by norm_num)
      · have hlb_1_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_1_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
        exact cm4 2939 2953 hx hp4 h34 hpf hlb_1_0 hl2 hl3 (gp_2939_2953 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      by_cases ha_1_0 : m.factorization 29 = 2
      ·
        exact cm4u 2909 2917 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_1_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_2909_2917 hp4) (by norm_num)
      · have hlb_1_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_1_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
        exact cm4 2917 2927 hx hp4 h34 hpf hlb_1_0 hl2 hl3 (gp_2917_2927 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2861 2879 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2861_2879 hp4) (by norm_num)
    ·
      have hl3 := lo_907_5 hx h3d
      exact cm4 2677 2683 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2677_2683 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2647 2657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2647_2657 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2579 2591 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2579_2591 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2503 2521 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2503_2521 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2447 2459 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2447_2459 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2423 2437 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2423_2437 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 2383 2389 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2383_2389 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      by_cases ha_1_0 : m.factorization 29 = 2
      ·
        exact cm4u 2341 2347 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_1_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_2341_2347 hp4) (by norm_num)
      · have hlb_1_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_1_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
        exact cm4 2347 2351 hx hp4 h34 hpf hlb_1_0 hl2 hl3 (gp_2347_2351 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2251 2267 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2251_2267 hp4) (by norm_num)
    ·
      have hl3 := lo_971_3 hx h3d
      exact cm4 2243 2251 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2243_2251 hp4) (by norm_num)
    ·
      have hl3 := lo_977_5 hx h3d
      exact cm4 2213 2221 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2213_2221 hp4) (by norm_num)
    ·
      have hl3 := lo_983_2 hx h3d
      exact cm4 2179 2203 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2179_2203 hp4) (by norm_num)
    ·
      have hl3 := lo_991_3 hx h3d
      exact cm4 2143 2153 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2143_2153 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2113 2129 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2113_2129 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2063 2069 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2063_2069 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2039 2053 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2039_2053 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 2017 2027 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2017_2027 hp4) (by norm_num)
    ·
      have hl3 := lo_1021_5 hx h3d
      exact cm4 2011 2017 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2011_2017 hp4) (by norm_num)
    ·
      have hl3 := lo_1031_5 hx h3d
      exact cm4 1973 1979 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1973_1979 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1951 1973 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1951_1973 hp4) (by norm_num)
    ·
      have hl3 := lo_1039_5 hx h3d
      exact cm4 1949 1951 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1949_1951 hp4) (by norm_num)
    ·
      have hl3 := lo_1049_2 hx h3d
      exact cm4 1913 1931 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1913_1931 hp4) (by norm_num)
    ·
      have hl3 := lo_1051_5 hx h3d
      exact cm4 1907 1913 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1907_1913 hp4) (by norm_num)
    ·
      have hl3 := lo_1061_3 hx h3d
      exact cm4 1873 1877 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1873_1877 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1867 1871 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1867_1871 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1847 1861 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1847_1861 hp4) (by norm_num)
    ·
      have hl3 := lo_1087_3 hx h3d
      exact cm4 1789 1801 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1789_1801 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1789 1801 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1789_1801 hp4) (by norm_num)
    ·
      have hl3 := lo_1093_5 hx h3d
      exact cm4 1783 1787 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1783_1787 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1759 1777 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1759_1777 hp4) (by norm_num)
    ·
      have hl3 := lo_1103_3 hx h3d
      exact cm4 1753 1759 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1753_1759 hp4) (by norm_num)
    ·
      have hl3 := lo_1109_2 hx h3d
      exact cm4 1741 1747 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1741_1747 hp4) (by norm_num)
    ·
      have hl3 := lo_1117_3 hx h3d
      exact cm4 1723 1733 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1723_1733 hp4) (by norm_num)
    ·
      have hl3 := lo_1123_5 hx h3d
      exact cm4 1709 1721 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1709_1721 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1693 1697 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1693_1697 hp4) (by norm_num)
    ·
      have hl3 := lo_1151_6 hx h3d
      exact cm4 1637 1657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1637_1657 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1637 1657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1637_1657 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1621 1627 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1621_1627 hp4) (by norm_num)
    ·
      have hl3 := lo_1171_3 hx h3d
      by_cases ha_1_0 : m.factorization 29 = 2
      ·
        exact cm4u 1607 1609 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_1_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_1607_1609 hp4) (by norm_num)
      · have hlb_1_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_1_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
        exact cm4 1609 1613 hx hp4 h34 hpf hlb_1_0 hl2 hl3 (gp_1609_1613 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1583 1597 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1583_1597 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1579 1583 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1579_1583 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1567 1571 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1567_1571 hp4) (by norm_num)
    ·
      have hl3 := lo_1201_3 hx h3d
      exact cm4 1553 1559 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1553_1559 hp4) (by norm_num)
    ·
      have hl3 := lo_1213_5 hx h3d
      exact cm4 1531 1543 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1531_1543 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1523 1531 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1523_1531 hp4) (by norm_num)
    ·
      have hl3 := lo_1223_2 hx h3d
      exact cm4 1511 1523 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1511_1523 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      by_cases ha_1_0 : m.factorization 29 = 2
      ·
        exact cm4u 1499 1511 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_1_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_1499_1511 hp4) (by norm_num)
      · have hlb_1_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_1_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
        exact cm4 1511 1523 hx hp4 h34 hpf hlb_1_0 hl2 hl3 (gp_1511_1523 hp4) (by norm_num)
    ·
      have hl3 := lo_1231_8 hx h3d
      exact cm4 1499 1511 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1499_1511 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1499 1511 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1499_1511 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1481 1483 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1481_1483 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1459 1471 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1459_1471 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1439 1447 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1439_1447 hp4) (by norm_num)
    ·
      have hl3 := lo_1279_3 hx h3d
      exact cm4 1439 1447 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1439_1447 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1433 1439 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1433_1439 hp4) (by norm_num)
    ·
      have hl3 := lo_1289_5 hx h3d
      exact cm4 1429 1433 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1429_1433 hp4) (by norm_num)
    ·
      have hl3 := lo_1291_3 hx h3d
      exact cm4 1423 1427 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1423_1427 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lo_1307_3 hx h3d
      exact cm4 1399 1409 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1399_1409 hp4) (by norm_num)
    ·
      have hl3 := lo_1319_2 hx h3d
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lo_1321_5 hx h3d
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)

private lemma e_29_857 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 857 < p3) (h34 : p3 < p4) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h2d : 857 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 857, p3, p4}) : False := by
  have hl1 := lo_29_e2 hx.hm0 hx.h841
  have hl2 := lb1 hx (by norm_num) h2d
  by_cases h3_cut : 1361 ≤ p3
  · have h4_cut : 1367 ≤ p4 := (gp_1361_1367 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 859 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1327 := (gp_1327_1361 hp3).resolve_right h3_cut
    have hp3_list := psl_859_1327 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 3137 3163 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3137_3163 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 3089 3109 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3089_3109 hp4) (by norm_num)
    ·
      have hl3 := lo_877_5 hx h3d
      exact cm4 2927 2939 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2927_2939 hp4) (by norm_num)
    ·
      have hl3 := lo_881_5 hx h3d
      exact cm4 2887 2897 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2887_2897 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2861 2879 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2861_2879 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2819 2833 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2819_2833 hp4) (by norm_num)
    ·
      have hl3 := lo_907_5 hx h3d
      exact cm4 2633 2647 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2633_2647 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2609 2617 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2609_2617 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2543 2549 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2543_2549 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2467 2473 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2467_2473 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2417 2423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2417_2423 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2389 2393 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2389_2393 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 2351 2357 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2351_2357 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2311 2333 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2311_2333 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2237 2239 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2237_2239 hp4) (by norm_num)
    ·
      have hl3 := lo_971_3 hx h3d
      exact cm4 2213 2221 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2213_2221 hp4) (by norm_num)
    ·
      have hl3 := lo_977_5 hx h3d
      exact cm4 2179 2203 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2179_2203 hp4) (by norm_num)
    ·
      have hl3 := lo_983_2 hx h3d
      exact cm4 2153 2161 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2153_2161 hp4) (by norm_num)
    ·
      have hl3 := lo_991_3 hx h3d
      exact cm4 2113 2129 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2113_2129 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2089 2099 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2089_2099 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2039 2053 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2039_2053 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2017 2027 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2017_2027 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1999 2003 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1999_2003 hp4) (by norm_num)
    ·
      have hl3 := lo_1021_5 hx h3d
      exact cm4 1993 1997 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1993_1997 hp4) (by norm_num)
    ·
      have hl3 := lo_1031_5 hx h3d
      exact cm4 1951 1973 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1951_1973 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1949 1951 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1949_1951 hp4) (by norm_num)
    ·
      have hl3 := lo_1039_5 hx h3d
      exact cm4 1913 1931 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1913_1931 hp4) (by norm_num)
    ·
      have hl3 := lo_1049_2 hx h3d
      exact cm4 1889 1901 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1889_1901 hp4) (by norm_num)
    ·
      have hl3 := lo_1051_5 hx h3d
      exact cm4 1879 1889 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1879_1889 hp4) (by norm_num)
    ·
      have hl3 := lo_1061_3 hx h3d
      exact cm4 1847 1861 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1847_1861 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1847 1861 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1847_1861 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1831 1847 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1831_1847 hp4) (by norm_num)
    ·
      have hl3 := lo_1087_3 hx h3d
      exact cm4 1777 1783 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1777_1783 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1759 1777 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1759_1777 hp4) (by norm_num)
    ·
      have hl3 := lo_1093_5 hx h3d
      exact cm4 1759 1777 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1759_1777 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1753 1759 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1753_1759 hp4) (by norm_num)
    ·
      have hl3 := lo_1103_3 hx h3d
      exact cm4 1741 1747 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1741_1747 hp4) (by norm_num)
    ·
      have hl3 := lo_1109_2 hx h3d
      exact cm4 1723 1733 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1723_1733 hp4) (by norm_num)
    ·
      have hl3 := lo_1117_3 hx h3d
      exact cm4 1699 1709 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1699_1709 hp4) (by norm_num)
    ·
      have hl3 := lo_1123_5 hx h3d
      exact cm4 1693 1697 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1693_1697 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lo_1151_6 hx h3d
      exact cm4 1627 1637 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1627_1637 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1627 1637 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1627_1637 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1609 1613 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1609_1613 hp4) (by norm_num)
    ·
      have hl3 := lo_1171_3 hx h3d
      exact cm4 1583 1597 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1583_1597 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1571 1579 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1571_1579 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1559 1567 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1559_1567 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1553 1559 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1553_1559 hp4) (by norm_num)
    ·
      have hl3 := lo_1201_3 hx h3d
      exact cm4 1531 1543 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1531_1543 hp4) (by norm_num)
    ·
      have hl3 := lo_1213_5 hx h3d
      exact cm4 1523 1531 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1523_1531 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1511 1523 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1511_1523 hp4) (by norm_num)
    ·
      have hl3 := lo_1223_2 hx h3d
      exact cm4 1499 1511 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1499_1511 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1493 1499 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1493_1499 hp4) (by norm_num)
    ·
      have hl3 := lo_1231_8 hx h3d
      exact cm4 1493 1499 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1493_1499 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1483 1487 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1483_1487 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1459 1471 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1459_1471 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1453 1459 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1453_1459 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      by_cases ha_1_0 : m.factorization 29 = 2
      ·
        exact cm4u 1429 1433 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_1_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_1429_1433 hp4) (by norm_num)
      · have hlb_1_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_1_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
        exact cm4 1433 1439 hx hp4 h34 hpf hlb_1_0 hl2 hl3 (gp_1433_1439 hp4) (by norm_num)
    ·
      have hl3 := lo_1279_3 hx h3d
      exact cm4 1429 1433 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1429_1433 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1423 1427 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1423_1427 hp4) (by norm_num)
    ·
      have hl3 := lo_1289_5 hx h3d
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lo_1291_3 hx h3d
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1399 1409 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1399_1409 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1399 1409 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1399_1409 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1399 1409 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1399_1409 hp4) (by norm_num)
    ·
      have hl3 := lo_1307_3 hx h3d
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lo_1319_2 hx h3d
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lo_1321_5 hx h3d
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1373 1381 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1373_1381 hp4) (by norm_num)

private lemma e_29_859 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 859 < p3) (h34 : p3 < p4) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h2d : 859 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 859, p3, p4}) : False := by
  have hl1 := lo_29_e2 hx.hm0 hx.h841
  have hl2 := lm3 hx (by norm_num) h2d (by norm_num)
  by_cases h3_cut : 1361 ≤ p3
  · have h4_cut : 1367 ≤ p4 := (gp_1361_1367 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 861 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1327 := (gp_1327_1361 hp3).resolve_right h3_cut
    have hp3_list := psl_861_1327 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 3079 3083 hx hp4 h34 hpf hl1 hl2 hl3 (gp_3079_3083 hp4) (by norm_num)
    ·
      have hl3 := lo_877_5 hx h3d
      exact cm4 2909 2917 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2909_2917 hp4) (by norm_num)
    ·
      have hl3 := lo_881_5 hx h3d
      exact cm4 2861 2879 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2861_2879 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2843 2851 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2843_2851 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2803 2819 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2803_2819 hp4) (by norm_num)
    ·
      have hl3 := lo_907_5 hx h3d
      exact cm4 2621 2633 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2621_2633 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2591 2593 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2591_2593 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2521 2531 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2521_2531 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2447 2459 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2447_2459 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2399 2411 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2399_2411 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2371 2377 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2371_2377 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 2333 2339 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2333_2339 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2297 2309 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2297_2309 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2221 2237 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2221_2237 hp4) (by norm_num)
    ·
      have hl3 := lo_971_3 hx h3d
      exact cm4 2203 2207 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2203_2207 hp4) (by norm_num)
    ·
      have hl3 := lo_977_5 hx h3d
      exact cm4 2161 2179 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2161_2179 hp4) (by norm_num)
    ·
      have hl3 := lo_983_2 hx h3d
      exact cm4 2143 2153 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2143_2153 hp4) (by norm_num)
    ·
      have hl3 := lo_991_3 hx h3d
      exact cm4 2099 2111 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2099_2111 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2069 2081 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2069_2081 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2029 2039 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2029_2039 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2011 2017 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2011_2017 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1987 1993 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1987_1993 hp4) (by norm_num)
    ·
      have hl3 := lo_1021_5 hx h3d
      exact cm4 1979 1987 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1979_1987 hp4) (by norm_num)
    ·
      have hl3 := lo_1031_5 hx h3d
      exact cm4 1933 1949 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1933_1949 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1933 1949 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1933_1949 hp4) (by norm_num)
    ·
      have hl3 := lo_1039_5 hx h3d
      exact cm4 1913 1931 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1913_1931 hp4) (by norm_num)
    ·
      have hl3 := lo_1049_2 hx h3d
      exact cm4 1879 1889 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1879_1889 hp4) (by norm_num)
    ·
      have hl3 := lo_1051_5 hx h3d
      exact cm4 1879 1889 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1879_1889 hp4) (by norm_num)
    ·
      have hl3 := lo_1061_3 hx h3d
      exact cm4 1847 1861 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1847_1861 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1831 1847 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1831_1847 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1823 1831 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1823_1831 hp4) (by norm_num)
    ·
      have hl3 := lo_1087_3 hx h3d
      exact cm4 1759 1777 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1759_1777 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1759 1777 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1759_1777 hp4) (by norm_num)
    ·
      have hl3 := lo_1093_5 hx h3d
      exact cm4 1753 1759 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1753_1759 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1747 1753 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1747_1753 hp4) (by norm_num)
    ·
      have hl3 := lo_1103_3 hx h3d
      by_cases ha_1_0 : m.factorization 29 = 2
      ·
        exact cm4u 1723 1733 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_1_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_1723_1733 hp4) (by norm_num)
      · have hlb_1_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_1_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
        exact cm4 1733 1741 hx hp4 h34 hpf hlb_1_0 hl2 hl3 (gp_1733_1741 hp4) (by norm_num)
    ·
      have hl3 := lo_1109_2 hx h3d
      exact cm4 1709 1721 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1709_1721 hp4) (by norm_num)
    ·
      have hl3 := lo_1117_3 hx h3d
      exact cm4 1699 1709 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1699_1709 hp4) (by norm_num)
    ·
      have hl3 := lo_1123_5 hx h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lo_1151_6 hx h3d
      exact cm4 1621 1627 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1621_1627 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1621 1627 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1621_1627 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1601 1607 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1601_1607 hp4) (by norm_num)
    ·
      have hl3 := lo_1171_3 hx h3d
      exact cm4 1583 1597 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1583_1597 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1567 1571 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1567_1571 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1559 1567 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1559_1567 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1549 1553 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1549_1553 hp4) (by norm_num)
    ·
      have hl3 := lo_1201_3 hx h3d
      exact cm4 1531 1543 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1531_1543 hp4) (by norm_num)
    ·
      have hl3 := lo_1213_5 hx h3d
      exact cm4 1511 1523 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1511_1523 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1499 1511 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1499_1511 hp4) (by norm_num)
    ·
      have hl3 := lo_1223_2 hx h3d
      exact cm4 1499 1511 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1499_1511 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1489 1493 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1489_1493 hp4) (by norm_num)
    ·
      have hl3 := lo_1231_8 hx h3d
      exact cm4 1489 1493 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1489_1493 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1471 1481 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1471_1481 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1459 1471 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1459_1471 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1447 1451 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1447_1451 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1427 1429 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1427_1429 hp4) (by norm_num)
    ·
      have hl3 := lo_1279_3 hx h3d
      exact cm4 1423 1427 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1423_1427 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lo_1289_5 hx h3d
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lo_1291_3 hx h3d
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1399 1409 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1399_1409 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lo_1307_3 hx h3d
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lo_1319_2 hx h3d
      exact cm4 1373 1381 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1373_1381 hp4) (by norm_num)
    ·
      have hl3 := lo_1321_5 hx h3d
      exact cm4 1373 1381 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1373_1381 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1367 1373 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1367_1373 hp4) (by norm_num)

private lemma e_29_863 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 863 < p3) (h34 : p3 < p4) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h2d : 863 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 863, p3, p4}) : False := by
  have hl1 := lo_29_e2 hx.hm0 hx.h841
  have hl2 := lm7 hx (by norm_num) h2d (by decide)
  by_cases h3_cut : 1327 ≤ p3
  · have h4_cut : 1361 ≤ p4 := (gp_1327_1361 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 865 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1321 := (gp_1321_1327 hp3).resolve_right h3_cut
    have hp3_list := psl_865_1321 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_877_5 hx h3d
      exact cm4 2861 2879 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2861_2879 hp4) (by norm_num)
    ·
      have hl3 := lo_881_5 hx h3d
      exact cm4 2819 2833 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2819_2833 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2803 2819 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2803_2819 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2753 2767 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2753_2767 hp4) (by norm_num)
    ·
      have hl3 := lo_907_5 hx h3d
      exact cm4 2579 2591 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2579_2591 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2551 2557 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2551_2557 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2477 2503 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2477_2503 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2423 2437 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2423_2437 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2371 2377 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2371_2377 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2341 2347 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2341_2347 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 2309 2311 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2309_2311 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2273 2281 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2273_2281 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2179 2203 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2179_2203 hp4) (by norm_num)
    ·
      have hl3 := lo_971_3 hx h3d
      exact cm4 2161 2179 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2161_2179 hp4) (by norm_num)
    ·
      have hl3 := lo_977_5 hx h3d
      exact cm4 2143 2153 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2143_2153 hp4) (by norm_num)
    ·
      have hl3 := lo_983_2 hx h3d
      exact cm4 2113 2129 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2113_2129 hp4) (by norm_num)
    ·
      have hl3 := lo_991_3 hx h3d
      exact cm4 2083 2087 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2083_2087 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2053 2063 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2053_2063 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2003 2011 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2003_2011 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1987 1993 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1987_1993 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1951 1973 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1951_1973 hp4) (by norm_num)
    ·
      have hl3 := lo_1021_5 hx h3d
      exact cm4 1951 1973 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1951_1973 hp4) (by norm_num)
    ·
      have hl3 := lo_1031_5 hx h3d
      exact cm4 1913 1931 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1913_1931 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1913 1931 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1913_1931 hp4) (by norm_num)
    ·
      have hl3 := lo_1039_5 hx h3d
      exact cm4 1889 1901 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1889_1901 hp4) (by norm_num)
    ·
      have hl3 := lo_1049_2 hx h3d
      exact cm4 1861 1867 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1861_1867 hp4) (by norm_num)
    ·
      have hl3 := lo_1051_5 hx h3d
      exact cm4 1847 1861 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1847_1861 hp4) (by norm_num)
    ·
      have hl3 := lo_1061_3 hx h3d
      exact cm4 1823 1831 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1823_1831 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1823 1831 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1823_1831 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1801 1811 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1801_1811 hp4) (by norm_num)
    ·
      have hl3 := lo_1087_3 hx h3d
      exact cm4 1753 1759 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1753_1759 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1741 1747 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1741_1747 hp4) (by norm_num)
    ·
      have hl3 := lo_1093_5 hx h3d
      exact cm4 1741 1747 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1741_1747 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1723 1733 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1723_1733 hp4) (by norm_num)
    ·
      have hl3 := lo_1103_3 hx h3d
      exact cm4 1709 1721 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1709_1721 hp4) (by norm_num)
    ·
      have hl3 := lo_1109_2 hx h3d
      exact cm4 1699 1709 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1699_1709 hp4) (by norm_num)
    ·
      have hl3 := lo_1117_3 hx h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lo_1123_5 hx h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1657 1663 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1657_1663 hp4) (by norm_num)
    ·
      have hl3 := lo_1151_6 hx h3d
      exact cm4 1609 1613 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1609_1613 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1607 1609 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1607_1609 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1583 1597 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1583_1597 hp4) (by norm_num)
    ·
      have hl3 := lo_1171_3 hx h3d
      exact cm4 1571 1579 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1571_1579 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1553 1559 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1553_1559 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1543 1549 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1543_1549 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1531 1543 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1531_1543 hp4) (by norm_num)
    ·
      have hl3 := lo_1201_3 hx h3d
      exact cm4 1523 1531 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1523_1531 hp4) (by norm_num)
    ·
      have hl3 := lo_1213_5 hx h3d
      exact cm4 1499 1511 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1499_1511 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1493 1499 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1493_1499 hp4) (by norm_num)
    ·
      have hl3 := lo_1223_2 hx h3d
      exact cm4 1489 1493 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1489_1493 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1471 1481 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1471_1481 hp4) (by norm_num)
    ·
      have hl3 := lo_1231_8 hx h3d
      exact cm4 1471 1481 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1471_1481 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1459 1471 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1459_1471 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1451 1453 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1451_1453 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1439 1447 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1439_1447 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lo_1279_3 hx h3d
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lo_1289_5 hx h3d
      exact cm4 1399 1409 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1399_1409 hp4) (by norm_num)
    ·
      have hl3 := lo_1291_3 hx h3d
      exact cm4 1399 1409 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1399_1409 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lo_1307_3 hx h3d
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lo_1319_2 hx h3d
      exact cm4 1367 1373 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1367_1373 hp4) (by norm_num)
    ·
      have hl3 := lo_1321_5 hx h3d
      exact cm4 1361 1367 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1361_1367 hp4) (by norm_num)

private lemma e_29_877 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 877 < p3) (h34 : p3 < p4) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h2d : 877 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 877, p3, p4}) : False := by
  have hl1 := lo_29_e2 hx.hm0 hx.h841
  have hl2 := lo_877_5 hx h2d
  by_cases h3_cut : 1327 ≤ p3
  · have h4_cut : 1361 ≤ p4 := (gp_1327_1361 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 879 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1321 := (gp_1321_1327 hp3).resolve_right h3_cut
    have hp3_list := psl_879_1321 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_881_5 hx h3d
      exact cm4 2683 2687 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2683_2687 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2663 2671 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2663_2671 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2621 2633 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2621_2633 hp4) (by norm_num)
    ·
      have hl3 := lo_907_5 hx h3d
      exact cm4 2467 2473 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2467_2473 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2437 2441 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2437_2441 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2383 2389 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2383_2389 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2311 2333 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2311_2333 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2269 2273 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2269_2273 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2243 2251 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2243_2251 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 2213 2221 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2213_2221 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2179 2203 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2179_2203 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2111 2113 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2111_2113 hp4) (by norm_num)
    ·
      have hl3 := lo_971_3 hx h3d
      exact cm4 2089 2099 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2089_2099 hp4) (by norm_num)
    ·
      have hl3 := lo_977_5 hx h3d
      exact cm4 2063 2069 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2063_2069 hp4) (by norm_num)
    ·
      have hl3 := lo_983_2 hx h3d
      exact cm4 2039 2053 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2039_2053 hp4) (by norm_num)
    ·
      have hl3 := lo_991_3 hx h3d
      exact cm4 2003 2011 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2003_2011 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1979 1987 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1979_1987 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1933 1949 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1933_1949 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1913 1931 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1913_1931 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1889 1901 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1889_1901 hp4) (by norm_num)
    ·
      have hl3 := lo_1021_5 hx h3d
      exact cm4 1889 1901 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1889_1901 hp4) (by norm_num)
    ·
      have hl3 := lo_1031_5 hx h3d
      exact cm4 1847 1861 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1847_1861 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1847 1861 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1847_1861 hp4) (by norm_num)
    ·
      have hl3 := lo_1039_5 hx h3d
      exact cm4 1831 1847 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1831_1847 hp4) (by norm_num)
    ·
      have hl3 := lo_1049_2 hx h3d
      exact cm4 1801 1811 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1801_1811 hp4) (by norm_num)
    ·
      have hl3 := lo_1051_5 hx h3d
      exact cm4 1789 1801 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1789_1801 hp4) (by norm_num)
    ·
      have hl3 := lo_1061_3 hx h3d
      exact cm4 1759 1777 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1759_1777 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1759 1777 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1759_1777 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1747 1753 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1747_1753 hp4) (by norm_num)
    ·
      have hl3 := lo_1087_3 hx h3d
      exact cm4 1699 1709 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1699_1709 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lo_1093_5 hx h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lo_1103_3 hx h3d
      exact cm4 1663 1667 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1663_1667 hp4) (by norm_num)
    ·
      have hl3 := lo_1109_2 hx h3d
      exact cm4 1637 1657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1637_1657 hp4) (by norm_num)
    ·
      have hl3 := lo_1117_3 hx h3d
      exact cm4 1627 1637 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1627_1637 hp4) (by norm_num)
    ·
      have hl3 := lo_1123_5 hx h3d
      exact cm4 1619 1621 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1619_1621 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1607 1609 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1607_1609 hp4) (by norm_num)
    ·
      have hl3 := lo_1151_6 hx h3d
      exact cm4 1559 1567 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1559_1567 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1559 1567 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1559_1567 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1543 1549 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1543_1549 hp4) (by norm_num)
    ·
      have hl3 := lo_1171_3 hx h3d
      exact cm4 1523 1531 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1523_1531 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1511 1523 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1511_1523 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1499 1511 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1499_1511 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1493 1499 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1493_1499 hp4) (by norm_num)
    ·
      have hl3 := lo_1201_3 hx h3d
      exact cm4 1481 1483 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1481_1483 hp4) (by norm_num)
    ·
      have hl3 := lo_1213_5 hx h3d
      exact cm4 1459 1471 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1459_1471 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1453 1459 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1453_1459 hp4) (by norm_num)
    ·
      have hl3 := lo_1223_2 hx h3d
      exact cm4 1447 1451 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1447_1451 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1439 1447 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1439_1447 hp4) (by norm_num)
    ·
      have hl3 := lo_1231_8 hx h3d
      exact cm4 1433 1439 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1433_1439 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1429 1433 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1429_1433 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1399 1409 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1399_1409 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1373 1381 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1373_1381 hp4) (by norm_num)
    ·
      have hl3 := lo_1279_3 hx h3d
      exact cm4 1373 1381 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1373_1381 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1373 1381 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1373_1381 hp4) (by norm_num)
    ·
      have hl3 := lo_1289_5 hx h3d
      exact cm4 1361 1367 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1361_1367 hp4) (by norm_num)
    ·
      have hl3 := lo_1291_3 hx h3d
      exact cm4 1361 1367 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1361_1367 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_1307_3 hx h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_1319_2 hx h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_1321_5 hx h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)

private lemma e_29_881 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 881 < p3) (h34 : p3 < p4) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h2d : 881 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 881, p3, p4}) : False := by
  have hl1 := lo_29_e2 hx.hm0 hx.h841
  have hl2 := lo_881_5 hx h2d
  by_cases h3_cut : 1321 ≤ p3
  · have h4_cut : 1327 ≤ p4 := (gp_1321_1327 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 883 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1319 := (gp_1319_1321 hp3).resolve_right h3_cut
    have hp3_list := psl_883_1319 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2621 2633 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2621_2633 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2593 2609 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2593_2609 hp4) (by norm_num)
    ·
      have hl3 := lo_907_5 hx h3d
      exact cm4 2437 2441 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2437_2441 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2399 2411 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2399_2411 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2351 2357 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2351_2357 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2287 2293 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2287_2293 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2243 2251 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2243_2251 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2221 2237 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2221_2237 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 2179 2203 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2179_2203 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2153 2161 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2153_2161 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2089 2099 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2089_2099 hp4) (by norm_num)
    ·
      have hl3 := lo_971_3 hx h3d
      exact cm4 2069 2081 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2069_2081 hp4) (by norm_num)
    ·
      have hl3 := lo_977_5 hx h3d
      exact cm4 2039 2053 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2039_2053 hp4) (by norm_num)
    ·
      have hl3 := lo_983_2 hx h3d
      exact cm4 2017 2027 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2017_2027 hp4) (by norm_num)
    ·
      have hl3 := lo_991_3 hx h3d
      exact cm4 1979 1987 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1979_1987 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1951 1973 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1951_1973 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1913 1931 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1913_1931 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1901 1907 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1901_1907 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1879 1889 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1879_1889 hp4) (by norm_num)
    ·
      have hl3 := lo_1021_5 hx h3d
      exact cm4 1873 1877 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1873_1877 hp4) (by norm_num)
    ·
      have hl3 := lo_1031_5 hx h3d
      exact cm4 1831 1847 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1831_1847 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1831 1847 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1831_1847 hp4) (by norm_num)
    ·
      have hl3 := lo_1039_5 hx h3d
      exact cm4 1811 1823 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1811_1823 hp4) (by norm_num)
    ·
      have hl3 := lo_1049_2 hx h3d
      exact cm4 1787 1789 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1787_1789 hp4) (by norm_num)
    ·
      have hl3 := lo_1051_5 hx h3d
      exact cm4 1777 1783 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1777_1783 hp4) (by norm_num)
    ·
      have hl3 := lo_1061_3 hx h3d
      exact cm4 1753 1759 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1753_1759 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1747 1753 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1747_1753 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1723 1733 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1723_1733 hp4) (by norm_num)
    ·
      have hl3 := lo_1087_3 hx h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lo_1093_5 hx h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1663 1667 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1663_1667 hp4) (by norm_num)
    ·
      have hl3 := lo_1103_3 hx h3d
      exact cm4 1637 1657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1637_1657 hp4) (by norm_num)
    ·
      have hl3 := lo_1109_2 hx h3d
      exact cm4 1627 1637 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1627_1637 hp4) (by norm_num)
    ·
      have hl3 := lo_1117_3 hx h3d
      exact cm4 1619 1621 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1619_1621 hp4) (by norm_num)
    ·
      have hl3 := lo_1123_5 hx h3d
      exact cm4 1607 1609 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1607_1609 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1583 1597 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1583_1597 hp4) (by norm_num)
    ·
      have hl3 := lo_1151_6 hx h3d
      by_cases ha_1_0 : m.factorization 29 = 2
      ·
        exact cm4u 1549 1553 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_1_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_1549_1553 hp4) (by norm_num)
      · have hlb_1_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_1_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
        exact cm4 1553 1559 hx hp4 h34 hpf hlb_1_0 hl2 hl3 (gp_1553_1559 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1549 1553 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1549_1553 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1531 1543 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1531_1543 hp4) (by norm_num)
    ·
      have hl3 := lo_1171_3 hx h3d
      exact cm4 1511 1523 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1511_1523 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1499 1511 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1499_1511 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1489 1493 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1489_1493 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1481 1483 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1481_1483 hp4) (by norm_num)
    ·
      have hl3 := lo_1201_3 hx h3d
      exact cm4 1459 1471 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1459_1471 hp4) (by norm_num)
    ·
      have hl3 := lo_1213_5 hx h3d
      exact cm4 1451 1453 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1451_1453 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1447 1451 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1447_1451 hp4) (by norm_num)
    ·
      have hl3 := lo_1223_2 hx h3d
      exact cm4 1433 1439 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1433_1439 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1429 1433 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1429_1433 hp4) (by norm_num)
    ·
      have hl3 := lo_1231_8 hx h3d
      exact cm4 1427 1429 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1427_1429 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1399 1409 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1399_1409 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1367 1373 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1367_1373 hp4) (by norm_num)
    ·
      have hl3 := lo_1279_3 hx h3d
      exact cm4 1367 1373 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1367_1373 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1361 1367 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1361_1367 hp4) (by norm_num)
    ·
      have hl3 := lo_1289_5 hx h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_1291_3 hx h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_1307_3 hx h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_1319_2 hx h3d
      exact cm4 1321 1327 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1321_1327 hp4) (by norm_num)

private lemma e_29_883 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 883 < p3) (h34 : p3 < p4) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h2d : 883 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 883, p3, p4}) : False := by
  have hl1 := lo_29_e2 hx.hm0 hx.h841
  have hl2 := lm3 hx (by norm_num) h2d (by norm_num)
  by_cases h3_cut : 1319 ≤ p3
  · have h4_cut : 1321 ≤ p4 := (gp_1319_1321 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 885 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1307 := (gp_1307_1319 hp3).resolve_right h3_cut
    have hp3_list := psl_885_1307 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2557 2579 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2557_2579 hp4) (by norm_num)
    ·
      have hl3 := lo_907_5 hx h3d
      exact cm4 2423 2437 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2423_2437 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2393 2399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2393_2399 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2341 2347 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2341_2347 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2273 2281 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2273_2281 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2221 2237 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2221_2237 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2207 2213 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2207_2213 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 2161 2179 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2161_2179 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2143 2153 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2143_2153 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2069 2081 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2069_2081 hp4) (by norm_num)
    ·
      have hl3 := lo_971_3 hx h3d
      exact cm4 2053 2063 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2053_2063 hp4) (by norm_num)
    ·
      have hl3 := lo_977_5 hx h3d
      exact cm4 2029 2039 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2029_2039 hp4) (by norm_num)
    ·
      have hl3 := lo_983_2 hx h3d
      exact cm4 2003 2011 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2003_2011 hp4) (by norm_num)
    ·
      have hl3 := lo_991_3 hx h3d
      exact cm4 1973 1979 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1973_1979 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1951 1973 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1951_1973 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1907 1913 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1907_1913 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1889 1901 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1889_1901 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      by_cases ha_1_0 : m.factorization 29 = 2
      ·
        exact cm4u 1871 1873 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_1_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_1871_1873 hp4) (by norm_num)
      · have hlb_1_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_1_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
        exact cm4 1873 1877 hx hp4 h34 hpf hlb_1_0 hl2 hl3 (gp_1873_1877 hp4) (by norm_num)
    ·
      have hl3 := lo_1021_5 hx h3d
      exact cm4 1861 1867 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1861_1867 hp4) (by norm_num)
    ·
      have hl3 := lo_1031_5 hx h3d
      exact cm4 1831 1847 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1831_1847 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1823 1831 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1823_1831 hp4) (by norm_num)
    ·
      have hl3 := lo_1039_5 hx h3d
      exact cm4 1801 1811 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1801_1811 hp4) (by norm_num)
    ·
      have hl3 := lo_1049_2 hx h3d
      exact cm4 1777 1783 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1777_1783 hp4) (by norm_num)
    ·
      have hl3 := lo_1051_5 hx h3d
      exact cm4 1759 1777 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1759_1777 hp4) (by norm_num)
    ·
      have hl3 := lo_1061_3 hx h3d
      exact cm4 1741 1747 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1741_1747 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1733 1741 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1733_1741 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1723 1733 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1723_1733 hp4) (by norm_num)
    ·
      have hl3 := lo_1087_3 hx h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lo_1093_5 hx h3d
      exact cm4 1663 1667 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1663_1667 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1637 1657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1637_1657 hp4) (by norm_num)
    ·
      have hl3 := lo_1103_3 hx h3d
      exact cm4 1637 1657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1637_1657 hp4) (by norm_num)
    ·
      have hl3 := lo_1109_2 hx h3d
      exact cm4 1627 1637 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1627_1637 hp4) (by norm_num)
    ·
      have hl3 := lo_1117_3 hx h3d
      exact cm4 1609 1613 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1609_1613 hp4) (by norm_num)
    ·
      have hl3 := lo_1123_5 hx h3d
      exact cm4 1597 1601 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1597_1601 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1583 1597 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1583_1597 hp4) (by norm_num)
    ·
      have hl3 := lo_1151_6 hx h3d
      exact cm4 1543 1549 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1543_1549 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1543 1549 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1543_1549 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1523 1531 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1523_1531 hp4) (by norm_num)
    ·
      have hl3 := lo_1171_3 hx h3d
      exact cm4 1511 1523 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1511_1523 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1493 1499 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1493_1499 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1483 1487 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1483_1487 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1471 1481 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1471_1481 hp4) (by norm_num)
    ·
      have hl3 := lo_1201_3 hx h3d
      exact cm4 1459 1471 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1459_1471 hp4) (by norm_num)
    ·
      have hl3 := lo_1213_5 hx h3d
      exact cm4 1447 1451 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1447_1451 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1439 1447 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1439_1447 hp4) (by norm_num)
    ·
      have hl3 := lo_1223_2 hx h3d
      exact cm4 1433 1439 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1433_1439 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1423 1427 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1423_1427 hp4) (by norm_num)
    ·
      have hl3 := lo_1231_8 hx h3d
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1399 1409 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1399_1409 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1361 1367 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1361_1367 hp4) (by norm_num)
    ·
      have hl3 := lo_1279_3 hx h3d
      exact cm4 1361 1367 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1361_1367 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_1289_5 hx h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_1291_3 hx h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_1307_3 hx h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)

private lemma e_29_887 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 887 < p3) (h34 : p3 < p4) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h2d : 887 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 887, p3, p4}) : False := by
  have hl1 := lo_29_e2 hx.hm0 hx.h841
  have hl2 := lb1 hx (by norm_num) h2d
  by_cases h3_cut : 1319 ≤ p3
  · have h4_cut : 1321 ≤ p4 := (gp_1319_1321 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 889 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1307 := (gp_1307_1319 hp3).resolve_right h3_cut
    have hp3_list := psl_889_1307 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_907_5 hx h3d
      exact cm4 2393 2399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2393_2399 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2357 2371 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2357_2371 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2311 2333 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2311_2333 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2251 2267 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2251_2267 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      by_cases ha_1_0 : m.factorization 29 = 2
      ·
        exact cm4u 2203 2207 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_1_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_2203_2207 hp4) (by norm_num)
      · have hlb_1_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_1_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
        exact cm4 2207 2213 hx hp4 h34 hpf hlb_1_0 hl2 hl3 (gp_2207_2213 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2179 2203 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2179_2203 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 2153 2161 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2153_2161 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2113 2129 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2113_2129 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2053 2063 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2053_2063 hp4) (by norm_num)
    ·
      have hl3 := lo_971_3 hx h3d
      exact cm4 2029 2039 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2029_2039 hp4) (by norm_num)
    ·
      have hl3 := lo_977_5 hx h3d
      exact cm4 2011 2017 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2011_2017 hp4) (by norm_num)
    ·
      have hl3 := lo_983_2 hx h3d
      exact cm4 1987 1993 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1987_1993 hp4) (by norm_num)
    ·
      have hl3 := lo_991_3 hx h3d
      exact cm4 1951 1973 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1951_1973 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      by_cases ha_1_0 : m.factorization 29 = 2
      ·
        exact cm4u 1931 1933 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_1_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_1931_1933 hp4) (by norm_num)
      · have hlb_1_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_1_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
        by_cases ha_4_1 : m.factorization 887 = 1
        ·
          exact cm4u 1931 1933 hx hp4 h34 hpf hlb_1_0 hl2 hl3 (up_std hx.hm0 (by norm_num) h1d) (up_eq1 (by norm_num) ha_4_1) (up_std hx.hm0 (by norm_num) h3d) (gp_1931_1933 hp4) (by norm_num)
        · have hlb_4_1 := lo_gt1 hx.hm0 (by norm_num) h2d ha_4_1
          exact cm4 1933 1949 hx hp4 h34 hpf hlb_1_0 hlb_4_1 hl3 (gp_1933_1949 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1889 1901 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1889_1901 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1873 1877 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1873_1877 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1847 1861 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1847_1861 hp4) (by norm_num)
    ·
      have hl3 := lo_1021_5 hx h3d
      exact cm4 1847 1861 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1847_1861 hp4) (by norm_num)
    ·
      have hl3 := lo_1031_5 hx h3d
      exact cm4 1811 1823 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1811_1823 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1801 1811 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1801_1811 hp4) (by norm_num)
    ·
      have hl3 := lo_1039_5 hx h3d
      exact cm4 1789 1801 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1789_1801 hp4) (by norm_num)
    ·
      have hl3 := lo_1049_2 hx h3d
      exact cm4 1759 1777 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1759_1777 hp4) (by norm_num)
    ·
      have hl3 := lo_1051_5 hx h3d
      exact cm4 1753 1759 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1753_1759 hp4) (by norm_num)
    ·
      have hl3 := lo_1061_3 hx h3d
      exact cm4 1723 1733 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1723_1733 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1723 1733 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1723_1733 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1709 1721 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1709_1721 hp4) (by norm_num)
    ·
      have hl3 := lo_1087_3 hx h3d
      exact cm4 1663 1667 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1663_1667 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1637 1657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1637_1657 hp4) (by norm_num)
    ·
      have hl3 := lo_1093_5 hx h3d
      exact cm4 1637 1657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1637_1657 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1637 1657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1637_1657 hp4) (by norm_num)
    ·
      have hl3 := lo_1103_3 hx h3d
      exact cm4 1627 1637 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1627_1637 hp4) (by norm_num)
    ·
      have hl3 := lo_1109_2 hx h3d
      exact cm4 1613 1619 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1613_1619 hp4) (by norm_num)
    ·
      have hl3 := lo_1117_3 hx h3d
      exact cm4 1597 1601 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1597_1601 hp4) (by norm_num)
    ·
      have hl3 := lo_1123_5 hx h3d
      exact cm4 1583 1597 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1583_1597 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1571 1579 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1571_1579 hp4) (by norm_num)
    ·
      have hl3 := lo_1151_6 hx h3d
      exact cm4 1531 1543 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1531_1543 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1531 1543 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1531_1543 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1511 1523 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1511_1523 hp4) (by norm_num)
    ·
      have hl3 := lo_1171_3 hx h3d
      exact cm4 1499 1511 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1499_1511 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1483 1487 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1483_1487 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1471 1481 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1471_1481 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1459 1471 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1459_1471 hp4) (by norm_num)
    ·
      have hl3 := lo_1201_3 hx h3d
      exact cm4 1453 1459 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1453_1459 hp4) (by norm_num)
    ·
      have hl3 := lo_1213_5 hx h3d
      exact cm4 1433 1439 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1433_1439 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1429 1433 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1429_1433 hp4) (by norm_num)
    ·
      have hl3 := lo_1223_2 hx h3d
      by_cases ha_1_0 : m.factorization 29 = 2
      ·
        exact cm4u 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (up_29_2 ha_1_0) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (gp_1409_1423 hp4) (by norm_num)
      · have hlb_1_0 := lo_29_min3_5 hx.hm0 hx.h841 ha_1_0 hx.hb.2.2.1 hx.hb.2.2.2.2.2.2.2.2.2.2
        exact cm4 1423 1427 hx hp4 h34 hpf hlb_1_0 hl2 hl3 (gp_1423_1427 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lo_1231_8 hx h3d
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1399 1409 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1399_1409 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1373 1381 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1373_1381 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_1279_3 hx h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_1289_5 hx h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_1291_3 hx h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lo_1307_3 hx h3d
      exact cm4 1321 1327 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1321_1327 hp4) (by norm_num)

private lemma e_29_907 {m p3 p4 : ℕ} (hx : Ctx m)
    (h23 : 907 < p3) (h34 : p3 < p4) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 29 ∣ m) (h2d : 907 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {29, 907, p3, p4}) : False := by
  have hl1 := lo_29_e2 hx.hm0 hx.h841
  have hl2 := lo_907_5 hx h2d
  by_cases h3_cut : 1297 ≤ p3
  · have h4_cut : 1301 ≤ p4 := (gp_1297_1301 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    exact elim_upper_m4 hx.hm0 hx.heq (by norm_num) (by norm_num) hp3 hp4 (by norm_num) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 909 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 1291 := (gp_1291_1297 hp3).resolve_right h3_cut
    have hp3_list := psl_909_1291 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2221 2237 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2221_2237 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2179 2203 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2179_2203 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2131 2137 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2131_2137 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 2089 2099 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2089_2099 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2069 2081 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2069_2081 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 2039 2053 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2039_2053 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 2011 2017 hx hp4 h34 hpf hl1 hl2 hl3 (gp_2011_2017 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1951 1973 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1951_1973 hp4) (by norm_num)
    ·
      have hl3 := lo_971_3 hx h3d
      exact cm4 1933 1949 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1933_1949 hp4) (by norm_num)
    ·
      have hl3 := lo_977_5 hx h3d
      exact cm4 1913 1931 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1913_1931 hp4) (by norm_num)
    ·
      have hl3 := lo_983_2 hx h3d
      exact cm4 1889 1901 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1889_1901 hp4) (by norm_num)
    ·
      have hl3 := lo_991_3 hx h3d
      exact cm4 1861 1867 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1861_1867 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1831 1847 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1831_1847 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1801 1811 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1801_1811 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1789 1801 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1789_1801 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1759 1777 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1759_1777 hp4) (by norm_num)
    ·
      have hl3 := lo_1021_5 hx h3d
      exact cm4 1759 1777 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1759_1777 hp4) (by norm_num)
    ·
      have hl3 := lo_1031_5 hx h3d
      exact cm4 1733 1741 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1733_1741 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1723 1733 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1723_1733 hp4) (by norm_num)
    ·
      have hl3 := lo_1039_5 hx h3d
      exact cm4 1709 1721 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1709_1721 hp4) (by norm_num)
    ·
      have hl3 := lo_1049_2 hx h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lo_1051_5 hx h3d
      exact cm4 1669 1693 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1669_1693 hp4) (by norm_num)
    ·
      have hl3 := lo_1061_3 hx h3d
      exact cm4 1657 1663 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1657_1663 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1637 1657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1637_1657 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1637 1657 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1637_1657 hp4) (by norm_num)
    ·
      have hl3 := lo_1087_3 hx h3d
      exact cm4 1597 1601 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1597_1601 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1583 1597 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1583_1597 hp4) (by norm_num)
    ·
      have hl3 := lo_1093_5 hx h3d
      exact cm4 1583 1597 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1583_1597 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1571 1579 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1571_1579 hp4) (by norm_num)
    ·
      have hl3 := lo_1103_3 hx h3d
      exact cm4 1559 1567 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1559_1567 hp4) (by norm_num)
    ·
      have hl3 := lo_1109_2 hx h3d
      exact cm4 1553 1559 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1553_1559 hp4) (by norm_num)
    ·
      have hl3 := lo_1117_3 hx h3d
      exact cm4 1531 1543 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1531_1543 hp4) (by norm_num)
    ·
      have hl3 := lo_1123_5 hx h3d
      exact cm4 1523 1531 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1523_1531 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1511 1523 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1511_1523 hp4) (by norm_num)
    ·
      have hl3 := lo_1151_6 hx h3d
      exact cm4 1471 1481 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1471_1481 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1471 1481 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1471_1481 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1453 1459 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1453_1459 hp4) (by norm_num)
    ·
      have hl3 := lo_1171_3 hx h3d
      exact cm4 1439 1447 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1439_1447 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1429 1433 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1429_1433 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1409 1423 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1409_1423 hp4) (by norm_num)
    ·
      have hl3 := lo_1201_3 hx h3d
      exact cm4 1399 1409 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1399_1409 hp4) (by norm_num)
    ·
      have hl3 := lo_1213_5 hx h3d
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1381 1399 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1381_1399 hp4) (by norm_num)
    ·
      have hl3 := lo_1223_2 hx h3d
      exact cm4 1373 1381 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1373_1381 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1361 1367 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1361_1367 hp4) (by norm_num)
    ·
      have hl3 := lo_1231_8 hx h3d
      exact cm4 1361 1367 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1361_1367 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lm3 hx (by norm_num) h3d (by norm_num)
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1327 1361 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1327_1361 hp4) (by norm_num)
    ·
      have hl3 := lb1 hx (by norm_num) h3d
      exact cm4 1307 1319 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1307_1319 hp4) (by norm_num)
    ·
      have hl3 := lo_1279_3 hx h3d
      exact cm4 1307 1319 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1307_1319 hp4) (by norm_num)
    ·
      have hl3 := lm7 hx (by norm_num) h3d (by decide)
      exact cm4 1303 1307 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1303_1307 hp4) (by norm_num)
    ·
      have hl3 := lo_1289_5 hx h3d
      exact cm4 1297 1301 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1297_1301 hp4) (by norm_num)
    ·
      have hl3 := lo_1291_3 hx h3d
      exact cm4 1297 1301 hx hp4 h34 hpf hl1 hl2 hl3 (gp_1297_1301 hp4) (by norm_num)

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro m hodd hc4 h29d h841d hge853 hq_907 hm3 hm7 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 _h13 _h4 heq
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
    rcases hge853 p1 hp1 h1d with h | h
    · exact h
    · exfalso; linarith only [hle, h]
  subst hp1_eq
  have hp2_lo : 853 ≤ p2 := (hge853 p2 hp2 h2d).resolve_left (ne_of_gt h12)
  have hp2_hi : p2 ≤ 907 := by
    obtain ⟨q, hqp, hqd, hq29, hqhi⟩ := hq_907
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl
    · exact absurd rfl hq29
    · exact hqhi
    · linarith only [h23, hqhi]
    · linarith only [h23, h34, hqhi]
  have hbads : HBads m := ⟨hs3, hs5, hs7, hs17, hs19, hs29, hs31, hs41, hs43, hs53, hs67⟩
  have hx : Ctx m := ⟨hm0, hm3, hm7, heq, hs_e, hbads, h841d⟩
  have hp2_list := psl_853_907 hp2_lo hp2_hi hp2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
  rcases hp2_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e_29_853 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
  · exact e_29_857 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
  · exact e_29_859 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
  · exact e_29_863 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
  · exact e_29_877 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
  · exact e_29_881 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
  · exact e_29_883 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
  · exact e_29_887 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
  · exact e_29_907 hx h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
