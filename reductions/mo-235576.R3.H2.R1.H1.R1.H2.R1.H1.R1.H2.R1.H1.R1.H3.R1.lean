import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Eliminating `p1 ∈ {67, 71}` in `ω(m) = 4, 3 || b` and splitting `p1 ∈ {47, 53}` vs `59..61`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3`:
1. Completely eliminates `p1 ∈ {67, 71}`.
2. Splits the remaining `47 ≤ p1 ≤ 61` range into `H1` (`p1 = 47`), `H2` (`p1 = 53`), and `H3` (`59 ≤ p1 ≤ 61`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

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

private lemma euler_bad_89 : (3 : ZMod 89) ^ ((89 - 1) / 2) ≠ 1 := by
  have : NeZero 89 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 89) ^ 2 = (9 : ZMod 89) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 89 = 9)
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
    rw [show (81 : ZMod 89) * (64 : ZMod 89) = (22 : ZMod 89) from zmul_step (by decide : (81 * 64) % 89 = 22)]
    exact zmul_step (by decide : (22 * 4) % 89 = 88)
  intro h; rw [hval] at h
  change ((88 : ℕ) : ZMod 89) = ((1 : ℕ) : ZMod 89) at h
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

private lemma euler_bad_761 : (3 : ZMod 761) ^ ((761 - 1) / 2) ≠ 1 := by
  have : NeZero 761 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 761) ^ 2 = (9 : ZMod 761) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 761 = 9)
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
    rw [show (81 : ZMod 761) * (473 : ZMod 761) = (263 : ZMod 761) from zmul_step (by decide : (81 * 473) % 761 = 263)]
    rw [show (263 : ZMod 761) * (756 : ZMod 761) = (207 : ZMod 761) from zmul_step (by decide : (263 * 756) % 761 = 207)]
    rw [show (207 : ZMod 761) * (25 : ZMod 761) = (609 : ZMod 761) from zmul_step (by decide : (207 * 25) % 761 = 609)]
    rw [show (609 : ZMod 761) * (625 : ZMod 761) = (125 : ZMod 761) from zmul_step (by decide : (609 * 625) % 761 = 125)]
    exact zmul_step (by decide : (125 * 554) % 761 = 760)
  intro h; rw [hval] at h
  change ((760 : ℕ) : ZMod 761) = ((1 : ℕ) : ZMod 761) at h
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

private lemma euler_bad_8011 : (3 : ZMod 8011) ^ ((8011 - 1) / 2) ≠ 1 := by
  have : NeZero 8011 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 8011) ^ 2 = (9 : ZMod 8011) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 8011 = 9)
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
    rw [show (3 : ZMod 8011) * (81 : ZMod 8011) = (243 : ZMod 8011) from zmul_step (by decide : (3 * 81) % 8011 = 243)]
    rw [show (243 : ZMod 8011) * (7961 : ZMod 8011) = (3872 : ZMod 8011) from zmul_step (by decide : (243 * 7961) % 8011 = 3872)]
    rw [show (3872 : ZMod 8011) * (1420 : ZMod 8011) = (2694 : ZMod 8011) from zmul_step (by decide : (3872 * 1420) % 8011 = 2694)]
    rw [show (2694 : ZMod 8011) * (5639 : ZMod 8011) = (2610 : ZMod 8011) from zmul_step (by decide : (2694 * 5639) % 8011 = 2610)]
    rw [show (2610 : ZMod 8011) * (2662 : ZMod 8011) = (2283 : ZMod 8011) from zmul_step (by decide : (2610 * 2662) % 8011 = 2283)]
    rw [show (2283 : ZMod 8011) * (4520 : ZMod 8011) = (992 : ZMod 8011) from zmul_step (by decide : (2283 * 4520) % 8011 = 992)]
    exact zmul_step (by decide : (992 * 2350) % 8011 = 8010)
  intro h; rw [hval] at h
  change ((8010 : ℕ) : ZMod 8011) = ((1 : ℕ) : ZMod 8011) at h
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

private lemma euler_bad_28792661 : (3 : ZMod 28792661) ^ ((28792661 - 1) / 2) ≠ 1 := by
  have : NeZero 28792661 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 28792661) ^ 2 = (9 : ZMod 28792661) := by
    rw [sq]; exact zmul_step (by decide : (3 * 3) % 28792661 = 9)
  have p_4 : (3 : ZMod 28792661) ^ 4 = (81 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 4 = (3 : ZMod 28792661) ^ 2 * (3 : ZMod 28792661) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 28792661 = 81)
  have p_8 : (3 : ZMod 28792661) ^ 8 = (6561 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 8 = (3 : ZMod 28792661) ^ 4 * (3 : ZMod 28792661) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 28792661 = 6561)
  have p_16 : (3 : ZMod 28792661) ^ 16 = (14254060 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 16 = (3 : ZMod 28792661) ^ 8 * (3 : ZMod 28792661) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (6561 * 6561) % 28792661 = 14254060)
  have p_32 : (3 : ZMod 28792661) ^ 32 = (21248983 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 32 = (3 : ZMod 28792661) ^ 16 * (3 : ZMod 28792661) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (14254060 * 14254060) % 28792661 = 21248983)
  have p_64 : (3 : ZMod 28792661) ^ 64 = (24482861 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 64 = (3 : ZMod 28792661) ^ 32 * (3 : ZMod 28792661) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (21248983 * 21248983) % 28792661 = 24482861)
  have p_128 : (3 : ZMod 28792661) ^ 128 = (87612 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 128 = (3 : ZMod 28792661) ^ 64 * (3 : ZMod 28792661) ^ 64 := by rw [← pow_add]
    rw [hs, p_64]
    exact zmul_step (by decide : (24482861 * 24482861) % 28792661 = 87612)
  have p_256 : (3 : ZMod 28792661) ^ 256 = (17014718 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 256 = (3 : ZMod 28792661) ^ 128 * (3 : ZMod 28792661) ^ 128 := by rw [← pow_add]
    rw [hs, p_128]
    exact zmul_step (by decide : (87612 * 87612) % 28792661 = 17014718)
  have p_512 : (3 : ZMod 28792661) ^ 512 = (10220637 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 512 = (3 : ZMod 28792661) ^ 256 * (3 : ZMod 28792661) ^ 256 := by rw [← pow_add]
    rw [hs, p_256]
    exact zmul_step (by decide : (17014718 * 17014718) % 28792661 = 10220637)
  have p_1024 : (3 : ZMod 28792661) ^ 1024 = (5396092 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 1024 = (3 : ZMod 28792661) ^ 512 * (3 : ZMod 28792661) ^ 512 := by rw [← pow_add]
    rw [hs, p_512]
    exact zmul_step (by decide : (10220637 * 10220637) % 28792661 = 5396092)
  have p_2048 : (3 : ZMod 28792661) ^ 2048 = (21144452 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 2048 = (3 : ZMod 28792661) ^ 1024 * (3 : ZMod 28792661) ^ 1024 := by rw [← pow_add]
    rw [hs, p_1024]
    exact zmul_step (by decide : (5396092 * 5396092) % 28792661 = 21144452)
  have p_4096 : (3 : ZMod 28792661) ^ 4096 = (17198064 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 4096 = (3 : ZMod 28792661) ^ 2048 * (3 : ZMod 28792661) ^ 2048 := by rw [← pow_add]
    rw [hs, p_2048]
    exact zmul_step (by decide : (21144452 * 21144452) % 28792661 = 17198064)
  have p_8192 : (3 : ZMod 28792661) ^ 8192 = (17823749 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 8192 = (3 : ZMod 28792661) ^ 4096 * (3 : ZMod 28792661) ^ 4096 := by rw [← pow_add]
    rw [hs, p_4096]
    exact zmul_step (by decide : (17198064 * 17198064) % 28792661 = 17823749)
  have p_16384 : (3 : ZMod 28792661) ^ 16384 = (15029265 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 16384 = (3 : ZMod 28792661) ^ 8192 * (3 : ZMod 28792661) ^ 8192 := by rw [← pow_add]
    rw [hs, p_8192]
    exact zmul_step (by decide : (17823749 * 17823749) % 28792661 = 15029265)
  have p_32768 : (3 : ZMod 28792661) ^ 32768 = (6590632 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 32768 = (3 : ZMod 28792661) ^ 16384 * (3 : ZMod 28792661) ^ 16384 := by rw [← pow_add]
    rw [hs, p_16384]
    exact zmul_step (by decide : (15029265 * 15029265) % 28792661 = 6590632)
  have p_65536 : (3 : ZMod 28792661) ^ 65536 = (23323451 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 65536 = (3 : ZMod 28792661) ^ 32768 * (3 : ZMod 28792661) ^ 32768 := by rw [← pow_add]
    rw [hs, p_32768]
    exact zmul_step (by decide : (6590632 * 6590632) % 28792661 = 23323451)
  have p_131072 : (3 : ZMod 28792661) ^ 131072 = (23193776 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 131072 = (3 : ZMod 28792661) ^ 65536 * (3 : ZMod 28792661) ^ 65536 := by rw [← pow_add]
    rw [hs, p_65536]
    exact zmul_step (by decide : (23323451 * 23323451) % 28792661 = 23193776)
  have p_262144 : (3 : ZMod 28792661) ^ 262144 = (21847373 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 262144 = (3 : ZMod 28792661) ^ 131072 * (3 : ZMod 28792661) ^ 131072 := by rw [← pow_add]
    rw [hs, p_131072]
    exact zmul_step (by decide : (23193776 * 23193776) % 28792661 = 21847373)
  have p_524288 : (3 : ZMod 28792661) ^ 524288 = (18198441 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 524288 = (3 : ZMod 28792661) ^ 262144 * (3 : ZMod 28792661) ^ 262144 := by rw [← pow_add]
    rw [hs, p_262144]
    exact zmul_step (by decide : (21847373 * 21847373) % 28792661 = 18198441)
  have p_1048576 : (3 : ZMod 28792661) ^ 1048576 = (19369792 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 1048576 = (3 : ZMod 28792661) ^ 524288 * (3 : ZMod 28792661) ^ 524288 := by rw [← pow_add]
    rw [hs, p_524288]
    exact zmul_step (by decide : (18198441 * 18198441) % 28792661 = 19369792)
  have p_2097152 : (3 : ZMod 28792661) ^ 2097152 = (26503954 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 2097152 = (3 : ZMod 28792661) ^ 1048576 * (3 : ZMod 28792661) ^ 1048576 := by rw [← pow_add]
    rw [hs, p_1048576]
    exact zmul_step (by decide : (19369792 * 19369792) % 28792661 = 26503954)
  have p_4194304 : (3 : ZMod 28792661) ^ 4194304 = (17294102 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 4194304 = (3 : ZMod 28792661) ^ 2097152 * (3 : ZMod 28792661) ^ 2097152 := by rw [← pow_add]
    rw [hs, p_2097152]
    exact zmul_step (by decide : (26503954 * 26503954) % 28792661 = 17294102)
  have p_8388608 : (3 : ZMod 28792661) ^ 8388608 = (9606668 : ZMod 28792661) := by
    have hs : (3 : ZMod 28792661) ^ 8388608 = (3 : ZMod 28792661) ^ 4194304 * (3 : ZMod 28792661) ^ 4194304 := by rw [← pow_add]
    rw [hs, p_4194304]
    exact zmul_step (by decide : (17294102 * 17294102) % 28792661 = 9606668)
  have hval : (3 : ZMod 28792661) ^ ((28792661 - 1) / 2) = (28792660 : ZMod 28792661) := by
    have hexp : (28792661 - 1) / 2 = 2 + 8 + 32 + 128 + 256 + 512 + 2048 + 8192 + 32768 + 65536 + 131072 + 524288 + 1048576 + 4194304 + 8388608 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 28792661) ^ k) hexp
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
    rw [pow_add]
    rw [p_2]
    rw [p_8]
    rw [p_32]
    rw [p_128]
    rw [p_256]
    rw [p_512]
    rw [p_2048]
    rw [p_8192]
    rw [p_32768]
    rw [p_65536]
    rw [p_131072]
    rw [p_524288]
    rw [p_1048576]
    rw [p_4194304]
    rw [p_8388608]
    rw [show (9 : ZMod 28792661) * (6561 : ZMod 28792661) = (59049 : ZMod 28792661) from zmul_step (by decide : (9 * 6561) % 28792661 = 59049)]
    rw [show (59049 : ZMod 28792661) * (21248983 : ZMod 28792661) = (4616109 : ZMod 28792661) from zmul_step (by decide : (59049 * 21248983) % 28792661 = 4616109)]
    rw [show (4616109 : ZMod 28792661) * (87612 : ZMod 28792661) = (4825302 : ZMod 28792661) from zmul_step (by decide : (4616109 * 87612) % 28792661 = 4825302)]
    rw [show (4825302 : ZMod 28792661) * (17014718 : ZMod 28792661) = (2867115 : ZMod 28792661) from zmul_step (by decide : (4825302 * 17014718) % 28792661 = 2867115)]
    rw [show (2867115 : ZMod 28792661) * (10220637 : ZMod 28792661) = (10919505 : ZMod 28792661) from zmul_step (by decide : (2867115 * 10220637) % 28792661 = 10919505)]
    rw [show (10919505 : ZMod 28792661) * (21144452 : ZMod 28792661) = (11617649 : ZMod 28792661) from zmul_step (by decide : (10919505 * 21144452) % 28792661 = 11617649)]
    rw [show (11617649 : ZMod 28792661) * (17823749 : ZMod 28792661) = (8109436 : ZMod 28792661) from zmul_step (by decide : (11617649 * 17823749) % 28792661 = 8109436)]
    rw [show (8109436 : ZMod 28792661) * (6590632 : ZMod 28792661) = (17800285 : ZMod 28792661) from zmul_step (by decide : (8109436 * 6590632) % 28792661 = 17800285)]
    rw [show (17800285 : ZMod 28792661) * (23323451 : ZMod 28792661) = (18307062 : ZMod 28792661) from zmul_step (by decide : (17800285 * 23323451) % 28792661 = 18307062)]
    rw [show (18307062 : ZMod 28792661) * (23193776 : ZMod 28792661) = (3031335 : ZMod 28792661) from zmul_step (by decide : (18307062 * 23193776) % 28792661 = 3031335)]
    rw [show (3031335 : ZMod 28792661) * (18198441 : ZMod 28792661) = (13171836 : ZMod 28792661) from zmul_step (by decide : (3031335 * 18198441) % 28792661 = 13171836)]
    rw [show (13171836 : ZMod 28792661) * (19369792 : ZMod 28792661) = (9862555 : ZMod 28792661) from zmul_step (by decide : (13171836 * 19369792) % 28792661 = 9862555)]
    rw [show (9862555 : ZMod 28792661) * (17294102 : ZMod 28792661) = (22639879 : ZMod 28792661) from zmul_step (by decide : (9862555 * 17294102) % 28792661 = 22639879)]
    exact zmul_step (by decide : (22639879 * 9606668) % 28792661 = 28792660)
  intro h; rw [hval] at h
  change ((28792660 : ℕ) : ZMod 28792661) = ((1 : ℕ) : ZMod 28792661) at h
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

private lemma exact1_lo_up {m p : ℕ} (hp : p.Prime) (he1 : m.factorization p = 1) :
    (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) ∧
    p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) ≤ (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ∧
    p ^ 2 ≤ p ^ (2 * m.factorization p) := by
  rw [he1, mul_one, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  exact ⟨le_of_eq (by ring), le_of_eq (by ring), le_rfl⟩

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
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hM1 : 1 < Mup)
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
    (hr_up : 26 * (un1 * un2 * un3 * Mup) < 27 * (ud1 * ud2 * ud3 * (Mup - 1))) :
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

private lemma close_lo2 {m p1 p2 p3 p4 n1 d1 n2 d2 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hpf : m.primeFactors = {p1, p2, p3, p4})
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hr_lo : 27 * (d1 * d2 * 1 * 1) ≤ 26 * (n1 * n2 * 1 * 1)) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m4 hm0 hp1 hp2 hp3 hp4 h12 h23 h34 hpf
  have hl3 : 1 * p3 ^ (2 * m.factorization p3) ≤ 1 * sigma 1 (p3 ^ (2 * m.factorization p3)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp3.ne_zero)
  have hl4 : 1 * p4 ^ (2 * m.factorization p4) ≤ 1 * sigma 1 (p4 ^ (2 * m.factorization p4)) := by
    simpa only [one_mul] using self_le_sigma_one (pow_ne_zero _ hp4.ne_zero)
  have hL := lo_step (lo_step (lo_step hl1 hl2) hl3) hl4
  rw [← hmsq, ← hs0] at hL
  exact elim_lower27 (by positivity) heq hm0 hL hr_lo

private lemma gap_113_127 {q : ℕ} (hq : q.Prime) : q ≤ 113 ∨ 127 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_127_131 {q : ℕ} (hq : q.Prime) : q ≤ 127 ∨ 131 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_131_137 {q : ℕ} (hq : q.Prime) : q ≤ 131 ∨ 137 ≤ q := by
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

private lemma gap_307_311 {q : ℕ} (hq : q.Prime) : q ≤ 307 ∨ 311 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_317_331 {q : ℕ} (hq : q.Prime) : q ≤ 317 ∨ 331 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_331_337 {q : ℕ} (hq : q.Prime) : q ≤ 331 ∨ 337 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_337_347 {q : ℕ} (hq : q.Prime) : q ≤ 337 ∨ 347 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_349_353 {q : ℕ} (hq : q.Prime) : q ≤ 349 ∨ 353 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_359_367 {q : ℕ} (hq : q.Prime) : q ≤ 359 ∨ 367 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_367_373 {q : ℕ} (hq : q.Prime) : q ≤ 367 ∨ 373 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_373_379 {q : ℕ} (hq : q.Prime) : q ≤ 373 ∨ 379 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_379_383 {q : ℕ} (hq : q.Prime) : q ≤ 379 ∨ 383 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_383_389 {q : ℕ} (hq : q.Prime) : q ≤ 383 ∨ 389 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_389_397 {q : ℕ} (hq : q.Prime) : q ≤ 389 ∨ 397 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_397_401 {q : ℕ} (hq : q.Prime) : q ≤ 397 ∨ 401 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_409_419 {q : ℕ} (hq : q.Prime) : q ≤ 409 ∨ 419 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_419_421 {q : ℕ} (hq : q.Prime) : q ≤ 419 ∨ 421 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_421_431 {q : ℕ} (hq : q.Prime) : q ≤ 421 ∨ 431 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_433_439 {q : ℕ} (hq : q.Prime) : q ≤ 433 ∨ 439 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_439_443 {q : ℕ} (hq : q.Prime) : q ≤ 439 ∨ 443 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_449_457 {q : ℕ} (hq : q.Prime) : q ≤ 449 ∨ 457 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_457_461 {q : ℕ} (hq : q.Prime) : q ≤ 457 ∨ 461 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_467_479 {q : ℕ} (hq : q.Prime) : q ≤ 467 ∨ 479 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_479_487 {q : ℕ} (hq : q.Prime) : q ≤ 479 ∨ 487 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_487_491 {q : ℕ} (hq : q.Prime) : q ≤ 487 ∨ 491 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_491_499 {q : ℕ} (hq : q.Prime) : q ≤ 491 ∨ 499 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_509_521 {q : ℕ} (hq : q.Prime) : q ≤ 509 ∨ 521 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_523_541 {q : ℕ} (hq : q.Prime) : q ≤ 523 ∨ 541 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_557_563 {q : ℕ} (hq : q.Prime) : q ≤ 557 ∨ 563 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_587_593 {q : ℕ} (hq : q.Prime) : q ≤ 587 ∨ 593 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_593_599 {q : ℕ} (hq : q.Prime) : q ≤ 593 ∨ 599 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_607_613 {q : ℕ} (hq : q.Prime) : q ≤ 607 ∨ 613 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_619_631 {q : ℕ} (hq : q.Prime) : q ≤ 619 ∨ 631 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_631_641 {q : ℕ} (hq : q.Prime) : q ≤ 631 ∨ 641 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_673_677 {q : ℕ} (hq : q.Prime) : q ≤ 673 ∨ 677 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_683_691 {q : ℕ} (hq : q.Prime) : q ≤ 683 ∨ 691 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_691_701 {q : ℕ} (hq : q.Prime) : q ≤ 691 ∨ 701 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_701_709 {q : ℕ} (hq : q.Prime) : q ≤ 701 ∨ 709 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_733_739 {q : ℕ} (hq : q.Prime) : q ≤ 733 ∨ 739 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_769_773 {q : ℕ} (hq : q.Prime) : q ≤ 769 ∨ 773 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_797_809 {q : ℕ} (hq : q.Prime) : q ≤ 797 ∨ 809 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_829_839 {q : ℕ} (hq : q.Prime) : q ≤ 829 ∨ 839 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_839_853 {q : ℕ} (hq : q.Prime) : q ≤ 839 ∨ 853 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_929_937 {q : ℕ} (hq : q.Prime) : q ≤ 929 ∨ 937 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_937_941 {q : ℕ} (hq : q.Prime) : q ≤ 937 ∨ 941 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_941_947 {q : ℕ} (hq : q.Prime) : q ≤ 941 ∨ 947 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_953_967 {q : ℕ} (hq : q.Prime) : q ≤ 953 ∨ 967 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_991_997 {q : ℕ} (hq : q.Prime) : q ≤ 991 ∨ 997 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1129_1151 {q : ℕ} (hq : q.Prime) : q ≤ 1129 ∨ 1151 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1151_1153 {q : ℕ} (hq : q.Prime) : q ≤ 1151 ∨ 1153 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1153_1163 {q : ℕ} (hq : q.Prime) : q ≤ 1153 ∨ 1163 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1163_1171 {q : ℕ} (hq : q.Prime) : q ≤ 1163 ∨ 1171 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1201_1213 {q : ℕ} (hq : q.Prime) : q ≤ 1201 ∨ 1213 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1327_1361 {q : ℕ} (hq : q.Prime) : q ≤ 1327 ∨ 1361 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1583_1597 {q : ℕ} (hq : q.Prime) : q ≤ 1583 ∨ 1597 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1621_1627 {q : ℕ} (hq : q.Prime) : q ≤ 1621 ∨ 1627 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1627_1637 {q : ℕ} (hq : q.Prime) : q ≤ 1627 ∨ 1637 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1741_1747 {q : ℕ} (hq : q.Prime) : q ≤ 1741 ∨ 1747 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1823_1831 {q : ℕ} (hq : q.Prime) : q ≤ 1823 ∨ 1831 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1831_1847 {q : ℕ} (hq : q.Prime) : q ≤ 1831 ∨ 1847 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2179_2203 {q : ℕ} (hq : q.Prime) : q ≤ 2179 ∨ 2203 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2203_2207 {q : ℕ} (hq : q.Prime) : q ≤ 2203 ∨ 2207 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2663_2671 {q : ℕ} (hq : q.Prime) : q ≤ 2663 ∨ 2671 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2683_2687 {q : ℕ} (hq : q.Prime) : q ≤ 2683 ∨ 2687 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4567_4583 {q : ℕ} (hq : q.Prime) : q ≤ 4567 ∨ 4583 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4817_4831 {q : ℕ} (hq : q.Prime) : q ≤ 4817 ∨ 4831 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_7253_7283 {q : ℕ} (hq : q.Prime) : q ≤ 7253 ∨ 7283 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_7417_7433 {q : ℕ} (hq : q.Prime) : q ≤ 7417 ∨ 7433 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_49549_49559 {q : ℕ} (hq : q.Prime) : q ≤ 49549 ∨ 49559 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_76369_76379 {q : ℕ} (hq : q.Prime) : q ≤ 76369 ∨ 76379 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_111229_111253 {q : ℕ} (hq : q.Prime) : q ≤ 111229 ∨ 111253 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_161387_161407 {q : ℕ} (hq : q.Prime) : q ≤ 161387 ∨ 161407 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma primes_69_98 {q : ℕ} (h1 : 69 ≤ q) (h2 : q ≤ 98) (hq : q.Prime) :
    q ∈ ({71, 73, 79, 83, 89, 97} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_99_127 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 127) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113, 127} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_69_127 {q : ℕ} (h1 : 69 ≤ q) (h2 : q ≤ 127) (hq : q.Prime) :
    q ∈ ({71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) := by
  by_cases hm : q ≤ 98
  · have h := primes_69_98 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_99_127 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_73_93 {q : ℕ} (h1 : 73 ≤ q) (h2 : q ≤ 93) (hq : q.Prime) :
    q ∈ ({73, 79, 83, 89} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_94_113 {q : ℕ} (h1 : 94 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_73_113 {q : ℕ} (h1 : 73 ≤ q) (h2 : q ≤ 113) (hq : q.Prime) :
    q ∈ ({73, 79, 83, 89, 97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  by_cases hm : q ≤ 93
  · have h := primes_73_93 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_94_113 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_114_133 {q : ℕ} (h1 : 114 ≤ q) (h2 : q ≤ 133) (hq : q.Prime) :
    q ∈ ({127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_134_153 {q : ℕ} (h1 : 134 ≤ q) (h2 : q ≤ 153) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_114_153 {q : ℕ} (h1 : 114 ≤ q) (h2 : q ≤ 153) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  by_cases hm : q ≤ 133
  · have h := primes_114_133 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_134_153 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_73_153 {q : ℕ} (h1 : 73 ≤ q) (h2 : q ≤ 153) (hq : q.Prime) :
    q ∈ ({73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  by_cases hm : q ≤ 113
  · have h := primes_73_113 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_114_153 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_154_173 {q : ℕ} (h1 : 154 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_174_193 {q : ℕ} (h1 : 174 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_154_193 {q : ℕ} (h1 : 154 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181, 191, 193} : Finset ℕ) := by
  by_cases hm : q ≤ 173
  · have h := primes_154_173 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_174_193 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_194_213 {q : ℕ} (h1 : 194 ≤ q) (h2 : q ≤ 213) (hq : q.Prime) :
    q ∈ ({197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_214_233 {q : ℕ} (h1 : 214 ≤ q) (h2 : q ≤ 233) (hq : q.Prime) :
    q ∈ ({223, 227, 229, 233} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_194_233 {q : ℕ} (h1 : 194 ≤ q) (h2 : q ≤ 233) (hq : q.Prime) :
    q ∈ ({197, 199, 211, 223, 227, 229, 233} : Finset ℕ) := by
  by_cases hm : q ≤ 213
  · have h := primes_194_213 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_214_233 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_154_233 {q : ℕ} (h1 : 154 ≤ q) (h2 : q ≤ 233) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233} : Finset ℕ) := by
  by_cases hm : q ≤ 193
  · have h := primes_154_193 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_194_233 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_73_233 {q : ℕ} (h1 : 73 ≤ q) (h2 : q ≤ 233) (hq : q.Prime) :
    q ∈ ({73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233} : Finset ℕ) := by
  by_cases hm : q ≤ 153
  · have h := primes_73_153 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_154_233 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_75_106 {q : ℕ} (h1 : 75 ≤ q) (h2 : q ≤ 106) (hq : q.Prime) :
    q ∈ ({79, 83, 89, 97, 101, 103} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_107_137 {q : ℕ} (h1 : 107 ≤ q) (h2 : q ≤ 137) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131, 137} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_75_137 {q : ℕ} (h1 : 75 ≤ q) (h2 : q ≤ 137) (hq : q.Prime) :
    q ∈ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137} : Finset ℕ) := by
  by_cases hm : q ≤ 106
  · have h := primes_75_106 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_107_137 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_138_168 {q : ℕ} (h1 : 138 ≤ q) (h2 : q ≤ 168) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_169_199 {q : ℕ} (h1 : 169 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_138_199 {q : ℕ} (h1 : 138 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 168
  · have h := primes_138_168 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_169_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_75_199 {q : ℕ} (h1 : 75 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 137
  · have h := primes_75_137 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_138_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_75_93 {q : ℕ} (h1 : 75 ≤ q) (h2 : q ≤ 93) (hq : q.Prime) :
    q ∈ ({79, 83, 89} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_94_112 {q : ℕ} (h1 : 94 ≤ q) (h2 : q ≤ 112) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_75_112 {q : ℕ} (h1 : 75 ≤ q) (h2 : q ≤ 112) (hq : q.Prime) :
    q ∈ ({79, 83, 89, 97, 101, 103, 107, 109} : Finset ℕ) := by
  by_cases hm : q ≤ 93
  · have h := primes_75_93 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_94_112 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_113_131 {q : ℕ} (h1 : 113 ≤ q) (h2 : q ≤ 131) (hq : q.Prime) :
    q ∈ ({113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_132_149 {q : ℕ} (h1 : 132 ≤ q) (h2 : q ≤ 149) (hq : q.Prime) :
    q ∈ ({137, 139, 149} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_113_149 {q : ℕ} (h1 : 113 ≤ q) (h2 : q ≤ 149) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139, 149} : Finset ℕ) := by
  by_cases hm : q ≤ 131
  · have h := primes_113_131 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_132_149 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_75_149 {q : ℕ} (h1 : 75 ≤ q) (h2 : q ≤ 149) (hq : q.Prime) :
    q ∈ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149} : Finset ℕ) := by
  by_cases hm : q ≤ 112
  · have h := primes_75_112 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_113_149 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_150_168 {q : ℕ} (h1 : 150 ≤ q) (h2 : q ≤ 168) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_169_186 {q : ℕ} (h1 : 169 ≤ q) (h2 : q ≤ 186) (hq : q.Prime) :
    q ∈ ({173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_150_186 {q : ℕ} (h1 : 150 ≤ q) (h2 : q ≤ 186) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 168
  · have h := primes_150_168 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_169_186 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_187_205 {q : ℕ} (h1 : 187 ≤ q) (h2 : q ≤ 205) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_206_223 {q : ℕ} (h1 : 206 ≤ q) (h2 : q ≤ 223) (hq : q.Prime) :
    q ∈ ({211, 223} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_187_223 {q : ℕ} (h1 : 187 ≤ q) (h2 : q ≤ 223) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211, 223} : Finset ℕ) := by
  by_cases hm : q ≤ 205
  · have h := primes_187_205 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_206_223 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_150_223 {q : ℕ} (h1 : 150 ≤ q) (h2 : q ≤ 223) (hq : q.Prime) :
    q ∈ ({151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223} : Finset ℕ) := by
  by_cases hm : q ≤ 186
  · have h := primes_150_186 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_187_223 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_75_223 {q : ℕ} (h1 : 75 ≤ q) (h2 : q ≤ 223) (hq : q.Prime) :
    q ∈ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223} : Finset ℕ) := by
  by_cases hm : q ≤ 149
  · have h := primes_75_149 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_150_223 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_81_106 {q : ℕ} (h1 : 81 ≤ q) (h2 : q ≤ 106) (hq : q.Prime) :
    q ∈ ({83, 89, 97, 101, 103} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_107_131 {q : ℕ} (h1 : 107 ≤ q) (h2 : q ≤ 131) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_81_131 {q : ℕ} (h1 : 81 ≤ q) (h2 : q ≤ 131) (hq : q.Prime) :
    q ∈ ({83, 89, 97, 101, 103, 107, 109, 113, 127, 131} : Finset ℕ) := by
  by_cases hm : q ≤ 106
  · have h := primes_81_106 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_107_131 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_132_156 {q : ℕ} (h1 : 132 ≤ q) (h2 : q ≤ 156) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_157_181 {q : ℕ} (h1 : 157 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_132_181 {q : ℕ} (h1 : 132 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 156
  · have h := primes_132_156 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_157_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_81_181 {q : ℕ} (h1 : 81 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 131
  · have h := primes_81_131 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_132_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_81_110 {q : ℕ} (h1 : 81 ≤ q) (h2 : q ≤ 110) (hq : q.Prime) :
    q ∈ ({83, 89, 97, 101, 103, 107, 109} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_111_140 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 140) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_81_140 {q : ℕ} (h1 : 81 ≤ q) (h2 : q ≤ 140) (hq : q.Prime) :
    q ∈ ({83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  by_cases hm : q ≤ 110
  · have h := primes_81_110 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_111_140 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_141_170 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 170) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_171_199 {q : ℕ} (h1 : 171 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_141_199 {q : ℕ} (h1 : 141 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 170
  · have h := primes_141_170 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_171_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_81_199 {q : ℕ} (h1 : 81 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
  by_cases hm : q ≤ 140
  · have h := primes_81_140 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_141_199 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_85_107 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 107) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_108_129 {q : ℕ} (h1 : 108 ≤ q) (h2 : q ≤ 129) (hq : q.Prime) :
    q ∈ ({109, 113, 127} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_85_129 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 129) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) := by
  by_cases hm : q ≤ 107
  · have h := primes_85_107 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_108_129 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_130_151 {q : ℕ} (h1 : 130 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_152_173 {q : ℕ} (h1 : 152 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({157, 163, 167, 173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_130_173 {q : ℕ} (h1 : 130 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 151
  · have h := primes_130_151 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_152_173 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_85_173 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 129
  · have h := primes_85_129 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_130_173 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_85_109 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 109) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_110_133 {q : ℕ} (h1 : 110 ≤ q) (h2 : q ≤ 133) (hq : q.Prime) :
    q ∈ ({113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_85_133 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 133) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109, 113, 127, 131} : Finset ℕ) := by
  by_cases hm : q ≤ 109
  · have h := primes_85_109 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_110_133 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_134_157 {q : ℕ} (h1 : 134 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_158_181 {q : ℕ} (h1 : 158 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({163, 167, 173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_134_181 {q : ℕ} (h1 : 134 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 157
  · have h := primes_134_157 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_158_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_85_181 {q : ℕ} (h1 : 85 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181} : Finset ℕ) := by
  by_cases hm : q ≤ 133
  · have h := primes_85_133 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_134_181 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_91_124 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 124) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_125_157 {q : ℕ} (h1 : 125 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_91_157 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 124
  · have h := primes_91_124 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_125_157 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_91_111 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 111) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_112_132 {q : ℕ} (h1 : 112 ≤ q) (h2 : q ≤ 132) (hq : q.Prime) :
    q ∈ ({113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_91_132 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 132) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113, 127, 131} : Finset ℕ) := by
  by_cases hm : q ≤ 111
  · have h := primes_91_111 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_112_132 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_133_153 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 153) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_133_173 {q : ℕ} (h1 : 133 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 153
  · have h := primes_133_153 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_154_173 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_91_173 {q : ℕ} (h1 : 91 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173} : Finset ℕ) := by
  by_cases hm : q ≤ 132
  · have h := primes_91_132 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_133_173 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_99_125 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 125) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_126_151 {q : ℕ} (h1 : 126 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_99_151 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  by_cases hm : q ≤ 125
  · have h := primes_99_125 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_126_151 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_99_128 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 128) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113, 127} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_129_157 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_99_157 {q : ℕ} (h1 : 99 ≤ q) (h2 : q ≤ 157) (hq : q.Prime) :
    q ∈ ({101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157} : Finset ℕ) := by
  by_cases hm : q ≤ 128
  · have h := primes_99_128 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_129_157 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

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

private lemma primes_103_127 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 127) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113, 127} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_128_151 {q : ℕ} (h1 : 128 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_103_151 {q : ℕ} (h1 : 103 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({103, 107, 109, 113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  by_cases hm : q ≤ 127
  · have h := primes_103_127 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_128_151 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_105_139 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_105_128 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 128) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_129_151 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149, 151} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_105_151 {q : ℕ} (h1 : 105 ≤ q) (h2 : q ≤ 151) (hq : q.Prime) :
    q ∈ ({107, 109, 113, 127, 131, 137, 139, 149, 151} : Finset ℕ) := by
  by_cases hm : q ≤ 128
  · have h := primes_105_128 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_129_151 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_109_139 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_109_129 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 129) (hq : q.Prime) :
    q ∈ ({109, 113, 127} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_130_149 {q : ℕ} (h1 : 130 ≤ q) (h2 : q ≤ 149) (hq : q.Prime) :
    q ∈ ({131, 137, 139, 149} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_109_149 {q : ℕ} (h1 : 109 ≤ q) (h2 : q ≤ 149) (hq : q.Prime) :
    q ∈ ({109, 113, 127, 131, 137, 139, 149} : Finset ℕ) := by
  by_cases hm : q ≤ 129
  · have h := primes_109_129 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_130_149 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_111_137 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 137) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_111_139 {q : ℕ} (h1 : 111 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({113, 127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_115_131 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 131) (hq : q.Prime) :
    q ∈ ({127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_115_139 {q : ℕ} (h1 : 115 ≤ q) (h2 : q ≤ 139) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_129_131 {q : ℕ} (h1 : 129 ≤ q) (h2 : q ≤ 131) (hq : q.Prime) :
    q ∈ ({131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma lo_base1 {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) :
    (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  simpa only [add_assoc, add_comm 1 p] using lo_mono hp he1 (le_refl p)

private lemma lo_67_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 67 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    91828963717 * 67 ^ (2 * m.factorization 67) ≤ 90458382169 * sigma 1 (67 ^ (2 * m.factorization 67)) := by
  have hsq : 67 ^ 2 ∣ m := hm3 67 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 67 := ((by norm_num : Nat.Prime 67).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 67 := by
    by_contra hlt
    have heqk : m.factorization 67 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 761 ∣ sigma 1 (67 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 761 (by norm_num) (by norm_num) euler_bad_761 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 67) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_73_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 73 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    153436090543 * 73 ^ (2 * m.factorization 73) ≤ 151334226289 * sigma 1 (73 ^ (2 * m.factorization 73)) := by
  have hsq : 73 ^ 2 ∣ m := hm3 73 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 73 := ((by norm_num : Nat.Prime 73).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 73 := by
    by_contra hlt
    have heqk : m.factorization 73 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 28792661 ∣ sigma 1 (73 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 73), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 28792661 (by norm_num) (by norm_num) euler_bad_28792661 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 73) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_79_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 79 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    39449441 * 79 ^ (2 * m.factorization 79) ≤ 38950081 * sigma 1 (79 ^ (2 * m.factorization 79)) := by
  have hsq : 79 ^ 2 ∣ m := hm3 79 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 79 := ((by norm_num : Nat.Prime 79).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 79) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_83_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 83 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    48037081 * 83 ^ (2 * m.factorization 83) ≤ 47458321 * sigma 1 (83 ^ (2 * m.factorization 83)) := by
  have he1 : 1 ≤ m.factorization 83 := ((by norm_num : Nat.Prime 83).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 83 := by
    by_contra hlt
    have heqk : m.factorization 83 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (83 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 83), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 19 (by norm_num) (by norm_num) (by have : NeZero 19 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 83) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_89_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 89 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    502628805631 * 89 ^ (2 * m.factorization 89) ≤ 496981290961 * sigma 1 (89 ^ (2 * m.factorization 89)) := by
  have he1 : 1 ≤ m.factorization 89 := ((by norm_num : Nat.Prime 89).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 89 := by
    by_contra hlt
    have heqk : m.factorization 89 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 8011 ∣ sigma 1 (89 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 89), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 8011 (by norm_num) (by norm_num) euler_bad_8011 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ m.factorization 89 := by
    by_contra hlt
    have heqk : m.factorization 89 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 691 ∣ sigma 1 (89 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 89), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 691 (by norm_num) (by norm_num) euler_bad_691 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 89) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_97_7 {m : ℕ} (hm0 : m ≠ 0) (hd : 97 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    6596366553508222771284124527 * 97 ^ (2 * m.factorization 97) ≤ 6528362774606076144776040769 * sigma 1 (97 ^ (2 * m.factorization 97)) := by
  have hsq : 97 ^ 2 ∣ m := hm3 97 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 97 := ((by norm_num : Nat.Prime 97).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 97 := by
    by_contra hlt
    have heqk : m.factorization 97 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (97 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 31 (by norm_num) (by norm_num) (by have : NeZero 31 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 97 := by
    by_contra hlt
    have heqk : m.factorization 97 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 43 ∣ sigma 1 (97 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 43 (by norm_num) (by norm_num) (by have : NeZero 43 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 97 := by
    by_contra hlt
    have heqk : m.factorization 97 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (97 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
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
    exact hs_e 53 (by norm_num) (by norm_num) (by have : NeZero 53 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 97) he7
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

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

private lemma lo_71_min2_4 {m : ℕ} (hm0 : m ≠ 0) (hd : 71 ∣ m) (hne1 : m.factorization 71 ≠ 1)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    654978581692129 * 71 ^ (2 * m.factorization 71) ≤ 645753531245761 * sigma 1 (71 ^ (2 * m.factorization 71)) := by
  have he1 : 1 ≤ m.factorization 71 := ((by norm_num : Nat.Prime 71).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 71 := by omega
  have he3 : 3 ≤ m.factorization 71 := by
    by_contra hlt
    have heqk : m.factorization 71 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (71 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 71), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5 (by norm_num) (by norm_num) (by have : NeZero 5 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 71 := by
    by_contra hlt
    have heqk : m.factorization 71 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (71 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 71), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) (by have : NeZero 7 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 71) he4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma elim_71_73 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 73 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 71 ∣ m) (h2d : 73 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {71, 73, p3, p4}) : False := by
  have hl1 := lo_base1 hm0 (by norm_num) h1d
  have hl2 := lo_73_3 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 211 ≤ p3
  · have h4_cut : 213 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 75 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 199 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 211 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_75_199 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_79_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_83_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_89_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_97_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_101_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_103_2 hm0 h3d hm3 hm7 heq hs_e hs3
      by_cases hs_eq : m.factorization 71 = 1
      · obtain ⟨hl_ex, hu_ex, hd_ex⟩ := exact1_lo_up (by norm_num : Nat.Prime 71) hs_eq
        obtain ⟨hu_1, hd_1⟩ := up_std hm0 (by norm_num : Nat.Prime 73) h2d
        obtain ⟨hu_2, hd_2⟩ := up_std hm0 (by norm_num : Nat.Prime 103) h3d
        exact close_mono4_u 111229 111253 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num)
          hl_ex hl2 hl3 hu_ex hu_1 hu_2 hd_ex hd_1 hd_2
          (gap_111229_111253 hp4) (by norm_num) (by norm_num)
      · have hl_ge2 := lo_71_min2_4 hm0 h1d hs_eq heq hs_e hs3
        exact close_mono4 161387 161407 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl_ge2 hl2 hl3 (gap_161387_161407 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      by_cases hs_eq : m.factorization 71 = 1
      · obtain ⟨hl_ex, hu_ex, hd_ex⟩ := exact1_lo_up (by norm_num : Nat.Prime 71) hs_eq
        obtain ⟨hu_1, hd_1⟩ := up_std hm0 (by norm_num : Nat.Prime 73) h2d
        obtain ⟨hu_2, hd_2⟩ := up_std hm0 (by norm_num : Nat.Prime 107) h3d
        exact close_mono4_u 2663 2671 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num)
          hl_ex hl2 hl3 hu_ex hu_1 hu_2 hd_ex hd_1 hd_2
          (gap_2663_2671 hp4) (by norm_num) (by norm_num)
      · have hl_ge2 := lo_71_min2_4 hm0 h1d hs_eq heq hs_e hs3
        exact close_mono4 2683 2687 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl_ge2 hl2 hl3 (gap_2683_2687 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      by_cases hs_eq : m.factorization 71 = 1
      · obtain ⟨hl_ex, hu_ex, hd_ex⟩ := exact1_lo_up (by norm_num : Nat.Prime 71) hs_eq
        obtain ⟨hu_1, hd_1⟩ := up_std hm0 (by norm_num : Nat.Prime 73) h2d
        obtain ⟨hu_2, hd_2⟩ := up_std hm0 (by norm_num : Nat.Prime 109) h3d
        exact close_mono4_u 1823 1831 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num)
          hl_ex hl2 hl3 hu_ex hu_1 hu_2 hd_ex hd_1 hd_2
          (gap_1823_1831 hp4) (by norm_num) (by norm_num)
      · have hl_ge2 := lo_71_min2_4 hm0 h1d hs_eq heq hs_e hs3
        exact close_mono4 1831 1847 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl_ge2 hl2 hl3 (gap_1831_1847 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 1129 1151 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1129_1151 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 523 541 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_523_541 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 467 479 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_467_479 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 409 419 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_409_419 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 389 397 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_389_397 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_317_331 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_317_331 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_293_307 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_163_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 277 281 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_277_281 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_263_269 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_173_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_251_257 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 239 241 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_239_241 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_181_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_233_239 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_191_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_193_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_197_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_199_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)

private lemma elim_71_79 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 79 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 71 ∣ m) (h2d : 79 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {71, 79, p3, p4}) : False := by
  have hl1 := lo_base1 hm0 (by norm_num) h1d
  have hl2 := lo_79_2 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 191 ≤ p3
  · have h4_cut : 193 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 81 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 181 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 191 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_81_181 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_83_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_89_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_97_7 hm0 h3d hm3 hm7 heq hs_e hs3
      by_cases hs_eq : m.factorization 71 = 1
      · obtain ⟨hl_ex, hu_ex, hd_ex⟩ := exact1_lo_up (by norm_num : Nat.Prime 71) hs_eq
        obtain ⟨hu_1, hd_1⟩ := up_std hm0 (by norm_num : Nat.Prime 79) h2d
        obtain ⟨hu_2, hd_2⟩ := up_std hm0 (by norm_num : Nat.Prime 97) h3d
        exact close_mono4_u 2179 2203 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num)
          hl_ex hl2 hl3 hu_ex hu_1 hu_2 hd_ex hd_1 hd_2
          (gap_2179_2203 hp4) (by norm_num) (by norm_num)
      · have hl_ge2 := lo_71_min2_4 hm0 h1d hs_eq heq hs_e hs3
        exact close_mono4 2203 2207 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl_ge2 hl2 hl3 (gap_2203_2207 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_101_3 hm0 h3d hm3 hm7 heq hs_e hs3
      by_cases hs_eq : m.factorization 71 = 1
      · obtain ⟨hl_ex, hu_ex, hd_ex⟩ := exact1_lo_up (by norm_num : Nat.Prime 71) hs_eq
        obtain ⟨hu_1, hd_1⟩ := up_std hm0 (by norm_num : Nat.Prime 79) h2d
        obtain ⟨hu_2, hd_2⟩ := up_std hm0 (by norm_num : Nat.Prime 101) h3d
        exact close_mono4_u 1151 1153 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num)
          hl_ex hl2 hl3 hu_ex hu_1 hu_2 hd_ex hd_1 hd_2
          (gap_1151_1153 hp4) (by norm_num) (by norm_num)
      · have hl_ge2 := lo_71_min2_4 hm0 h1d hs_eq heq hs_e hs3
        exact close_mono4 1153 1163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl_ge2 hl2 hl3 (gap_1153_1163 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_103_2 hm0 h3d hm3 hm7 heq hs_e hs3
      by_cases hs_eq : m.factorization 71 = 1
      · obtain ⟨hl_ex, hu_ex, hd_ex⟩ := exact1_lo_up (by norm_num : Nat.Prime 71) hs_eq
        obtain ⟨hu_1, hd_1⟩ := up_std hm0 (by norm_num : Nat.Prime 79) h2d
        obtain ⟨hu_2, hd_2⟩ := up_std hm0 (by norm_num : Nat.Prime 103) h3d
        exact close_mono4_u 937 941 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num)
          hl_ex hl2 hl3 hu_ex hu_1 hu_2 hd_ex hd_1 hd_2
          (gap_937_941 hp4) (by norm_num) (by norm_num)
      · have hl_ge2 := lo_71_min2_4 hm0 h1d hs_eq heq hs_e hs3
        exact close_mono4 941 947 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl_ge2 hl2 hl3 (gap_941_947 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      by_cases hs_eq : m.factorization 71 = 1
      · obtain ⟨hl_ex, hu_ex, hd_ex⟩ := exact1_lo_up (by norm_num : Nat.Prime 71) hs_eq
        obtain ⟨hu_1, hd_1⟩ := up_std hm0 (by norm_num : Nat.Prime 79) h2d
        obtain ⟨hu_2, hd_2⟩ := up_std hm0 (by norm_num : Nat.Prime 107) h3d
        exact close_mono4_u 691 701 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num)
          hl_ex hl2 hl3 hu_ex hu_1 hu_2 hd_ex hd_1 hd_2
          (gap_691_701 hp4) (by norm_num) (by norm_num)
      · have hl_ge2 := lo_71_min2_4 hm0 h1d hs_eq heq hs_e hs3
        exact close_mono4 701 709 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl_ge2 hl2 hl3 (gap_701_709 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 619 631 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_619_631 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 509 521 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_509_521 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 337 347 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_337_347 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_317_331 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_283_293 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 277 281 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_277_281 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_241_251 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 239 241 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_239_241 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_223_227 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_163_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_173_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_191_193 hp4) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_181_191 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_71_83 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 83 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 71 ∣ m) (h2d : 83 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {71, 83, p3, p4}) : False := by
  have hl1 := lo_base1 hm0 (by norm_num) h1d
  have hl2 := lo_83_2 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 179 ≤ p3
  · have h4_cut : 181 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 85 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 173 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 179 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_85_173 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_89_3 hm0 h3d hm3 hm7 heq hs_e hs3
      by_cases hs_eq : m.factorization 71 = 1
      · obtain ⟨hl_ex, hu_ex, hd_ex⟩ := exact1_lo_up (by norm_num : Nat.Prime 71) hs_eq
        obtain ⟨hu_1, hd_1⟩ := up_std hm0 (by norm_num : Nat.Prime 83) h2d
        obtain ⟨hu_2, hd_2⟩ := up_std hm0 (by norm_num : Nat.Prime 89) h3d
        exact close_mono4_u 7253 7283 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num)
          hl_ex hl2 hl3 hu_ex hu_1 hu_2 hd_ex hd_1 hd_2
          (gap_7253_7283 hp4) (by norm_num) (by norm_num)
      · have hl_ge2 := lo_71_min2_4 hm0 h1d hs_eq heq hs_e hs3
        exact close_mono4 7417 7433 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl_ge2 hl2 hl3 (gap_7417_7433 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_97_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 929 937 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_929_937 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_101_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 673 677 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_673_677 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_103_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 593 599 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_593_599 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 487 491 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_487_491 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 449 457 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_449_457 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 389 397 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_389_397 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_283_293 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_263_269 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_241_251 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_233_239 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_197_199 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_163_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_173_179 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_71_89 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 89 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 71 ∣ m) (h2d : 89 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {71, 89, p3, p4}) : False := by
  have hl1 := lo_base1 hm0 (by norm_num) h1d
  have hl2 := lo_89_3 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 165 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 91 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 157 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 163 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_91_157 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_97_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 523 541 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_523_541 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_101_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 433 439 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_433_439 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_103_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 397 401 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_397_401 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 349 353 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_349_353 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_317_331 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_293_307 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_229_233 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      by_cases hs_eq : m.factorization 71 = 1
      · obtain ⟨hl_ex, hu_ex, hd_ex⟩ := exact1_lo_up (by norm_num : Nat.Prime 71) hs_eq
        obtain ⟨hu_1, hd_1⟩ := up_std hm0 (by norm_num : Nat.Prime 89) h2d
        obtain ⟨hu_2, hd_2⟩ := up_std hm0 (by norm_num : Nat.Prime 139) h3d
        exact close_mono4_u 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num)
          hl_ex hl2 hl3 hu_ex hu_1 hu_2 hd_ex hd_1 hd_2
          (gap_197_199 hp4) (by norm_num) (by norm_num)
      · have hl_ge2 := lo_71_min2_4 hm0 h1d hs_eq heq hs_e hs3
        exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl_ge2 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)

private lemma elim_71_97 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 97 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 71 ∣ m) (h2d : 97 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {71, 97, p3, p4}) : False := by
  have hl1 := lo_base1 hm0 (by norm_num) h1d
  have hl2 := lo_97_7 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 157 ≤ p3
  · have h4_cut : 159 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 99 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 157 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_99_151 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_101_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 307 311 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_307_311 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_103_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_283_293 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_263_269 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_251_257 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_229_233 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_151_157 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_71_101 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 101 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 71 ∣ m) (h2d : 101 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {71, 101, p3, p4}) : False := by
  have hl1 := lo_base1 hm0 (by norm_num) h1d
  have hl2 := lo_101_3 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 103 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_103_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_103_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_257_263 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_233_239 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 227 229 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_227_229 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)

private lemma elim_71_103 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 103 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 71 ∣ m) (h2d : 103 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {71, 103, p3, p4}) : False := by
  have hl1 := lo_base1 hm0 (by norm_num) h1d
  have hl2 := lo_103_2 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 105 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_105_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 227 229 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_227_229 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_163_167 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)

private lemma elim_71_107 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 107 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 71 ∣ m) (h2d : 107 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {71, 107, p3, p4}) : False := by
  have hl1 := lo_base1 hm0 (by norm_num) h1d
  have hl2 := lo_107_6 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 109 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_109_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_139_149 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_71_109 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 109 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 71 ∣ m) (h2d : 109 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {71, 109, p3, p4}) : False := by
  have hl1 := lo_base1 hm0 (by norm_num) h1d
  have hl2 := lo_109_6 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 139 ≤ p3
  · have h4_cut : 141 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 111 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 137 := by
      omega
    have hp3_list := primes_111_137 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 149 151 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_149_151 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)

private lemma elim_71_113 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 113 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 71 ∣ m) (h2d : 113 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {71, 113, p3, p4}) : False := by
  have hl1 := lo_base1 hm0 (by norm_num) h1d
  have hl2 := lo_113_2 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 137 ≤ p3
  · have h4_cut : 139 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 115 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 131 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 137 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_115_131 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)

private lemma elim_67_71 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 71 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 67 ∣ m) (h2d : 71 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {67, 71, p3, p4}) : False := by
  have hl1 := lo_67_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_base1 hm0 (by norm_num) h2d
  by_cases h3_cut : 239 ≤ p3
  · have h4_cut : 241 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 73 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 233 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 239 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_73_233 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_73_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_79_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_83_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_89_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_97_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_101_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_103_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      by_cases hs_eq : m.factorization 71 = 1
      · obtain ⟨hl_ex, hu_ex, hd_ex⟩ := exact1_lo_up (by norm_num : Nat.Prime 71) hs_eq
        obtain ⟨hu_0, hd_0⟩ := up_std hm0 (by norm_num : Nat.Prime 67) h1d
        obtain ⟨hu_2, hd_2⟩ := up_std hm0 (by norm_num : Nat.Prime 127) h3d
        exact close_mono4_u 1621 1627 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num)
          hl1 hl_ex hl3 hu_0 hu_ex hu_2 hd_0 hd_ex hd_2
          (gap_1621_1627 hp4) (by norm_num) (by norm_num)
      · have hl_ge2 := lo_71_min2_4 hm0 h2d hs_eq heq hs_e hs3
        exact close_mono4 1627 1637 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl_ge2 hl3 (gap_1627_1637 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 1163 1171 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1163_1171 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      by_cases hs_eq : m.factorization 71 = 1
      · obtain ⟨hl_ex, hu_ex, hd_ex⟩ := exact1_lo_up (by norm_num : Nat.Prime 71) hs_eq
        obtain ⟨hu_0, hd_0⟩ := up_std hm0 (by norm_num : Nat.Prime 67) h1d
        obtain ⟨hu_2, hd_2⟩ := up_std hm0 (by norm_num : Nat.Prime 137) h3d
        exact close_mono4_u 829 839 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num)
          hl1 hl_ex hl3 hu_0 hu_ex hu_2 hd_0 hd_ex hd_2
          (gap_829_839 hp4) (by norm_num) (by norm_num)
      · have hl_ge2 := lo_71_min2_4 hm0 h2d hs_eq heq hs_e hs3
        exact close_mono4 839 853 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
          (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl_ge2 hl3 (gap_839_853 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 769 773 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_769_773 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 557 563 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_557_563 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 523 541 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_523_541 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 467 479 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_467_479 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_163_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 421 431 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_421_431 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 397 401 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_397_401 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_173_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 367 373 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_367_373 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 337 347 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_337_347 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_181_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 331 337 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_331_337 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_191_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_293_307 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_193_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_293_307 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_197_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_283_293 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_199_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_283_293 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_211_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_263_269 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_223_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_241_251 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_241_251 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_229_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_241_251 hp4) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_233_239 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_67_73 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 73 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 67 ∣ m) (h2d : 73 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {67, 73, p3, p4}) : False := by
  have hl1 := lo_67_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_73_3 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 227 ≤ p3
  · have h4_cut : 229 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 75 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 223 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 227 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_75_223 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_79_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_83_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_89_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_97_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_101_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_103_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 49549 49559 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_49549_49559 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 991 997 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_991_997 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 797 809 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_797_809 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 631 641 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_631_641 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 587 593 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_587_593 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 457 461 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_457_461 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 439 443 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_439_443 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 397 401 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_397_401 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_163_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 359 367 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_359_367 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 337 347 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_337_347 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_173_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_317_331 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_293_307 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_181_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_293_307 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_191_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 271 277 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_271_277 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_193_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 269 271 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_269_271 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_197_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_257_263 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_199_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_257_263 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_211_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 239 241 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_239_241 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_223_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 227 229 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_227_229 hp4) (by norm_num) (by norm_num)

private lemma elim_67_79 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 79 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 67 ∣ m) (h2d : 79 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {67, 79, p3, p4}) : False := by
  have hl1 := lo_67_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_79_2 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 211 ≤ p3
  · have h4_cut : 213 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 81 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 199 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 211 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_81_199 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_83_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_89_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_97_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_101_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 76369 76379 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_76369_76379 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_103_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 4817 4831 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_4817_4831 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 1741 1747 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1741_1747 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 1327 1361 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1327_1361 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 929 937 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_929_937 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 479 487 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_479_487 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 433 439 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_433_439 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 379 383 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_379_383 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 359 367 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_359_367 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 307 311 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_307_311 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_293_307 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 277 281 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_277_281 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_163_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_257_263 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_251_257 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_173_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 239 241 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_239_241 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_229_233 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_181_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_223_227 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_191_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_193_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_197_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_199_211 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_67_83 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 83 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 67 ∣ m) (h2d : 83 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {67, 83, p3, p4}) : False := by
  have hl1 := lo_67_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_83_2 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 191 ≤ p3
  · have h4_cut : 193 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 85 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 181 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 191 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_85_181 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_89_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_lo3 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) hl1 hl2 hl3 (by norm_num)
    ·
      have hl3 := lo_97_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 4567 4583 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_4567_4583 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_101_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 1583 1597 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1583_1597 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_103_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 1201 1213 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_1201_1213 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 839 853 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_839_853 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 733 739 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_733_739 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 587 593 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_587_593 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 373 379 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_373_379 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 337 347 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_337_347 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 307 311 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_307_311 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_293_307 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_257_263 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_251_257 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 239 241 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_239_241 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_163_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_223_227 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_173_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_181_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_197_199 hp4) (by norm_num) (by norm_num)

private lemma elim_67_89 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 89 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 67 ∣ m) (h2d : 89 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {67, 89, p3, p4}) : False := by
  have hl1 := lo_67_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_89_3 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 179 ≤ p3
  · have h4_cut : 181 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 91 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 173 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 179 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_91_173 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_97_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 953 967 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_953_967 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_101_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 683 691 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_683_691 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_103_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 607 613 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_607_613 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 491 499 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_491_499 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 457 461 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_457_461 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 397 401 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_397_401 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_283_293 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_263_269 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_241_251 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 239 241 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_239_241 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_163_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 191 193 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_191_193 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    ·
      exact elim_upper_m4 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl ((gap_173_179 hp4).resolve_left (not_le_of_gt h34)) (by norm_num)

private lemma elim_67_97 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 97 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 67 ∣ m) (h2d : 97 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {67, 97, p3, p4}) : False := by
  have hl1 := lo_67_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_97_7 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 163 ≤ p3
  · have h4_cut : 165 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 99 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 157 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 163 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_99_157 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_101_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 419 421 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_419_421 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_103_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 383 389 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_383_389 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 337 347 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_337_347 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 317 331 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_317_331 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_283_293 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_223_227 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_193_197 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_157_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)

private lemma elim_67_101 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 101 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 67 ∣ m) (h2d : 101 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {67, 101, p3, p4}) : False := by
  have hl1 := lo_67_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_101_3 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 157 ≤ p3
  · have h4_cut : 159 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 103 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 157 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_103_151 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_103_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 331 337 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_331_337 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_293_307 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_283_293 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_257_263 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_199_211 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 193 197 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_193_197 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_163_167 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_163_167 hp4) (by norm_num) (by norm_num)

private lemma elim_67_103 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 103 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 67 ∣ m) (h2d : 103 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {67, 103, p3, p4}) : False := by
  have hl1 := lo_67_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_103_2 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 157 ≤ p3
  · have h4_cut : 159 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 105 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 151 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 157 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_105_151 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_107_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 281 283 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_281_283 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_263_269 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_241_251 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 197 199 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_197_199 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_151_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)

private lemma elim_67_107 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 107 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 67 ∣ m) (h2d : 107 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {67, 107, p3, p4}) : False := by
  have hl1 := lo_67_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_107_6 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 151 ≤ p3
  · have h4_cut : 153 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 109 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 149 := by
      omega
    have hp3_list := primes_109_149 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_109_6 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_241_251 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_223_227 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 181 191 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_181_191 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 173 179 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_173_179 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_163_167 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_149_3 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)

private lemma elim_67_109 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 109 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 67 ∣ m) (h2d : 109 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {67, 109, p3, p4}) : False := by
  have hl1 := lo_67_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_109_6 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 111 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_111_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_113_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_211_223 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 179 181 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_179_181 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 157 163 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_157_163 hp4) (by norm_num) (by norm_num)

private lemma elim_67_113 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 113 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 67 ∣ m) (h2d : 113 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {67, 113, p3, p4}) : False := by
  have hl1 := lo_67_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_113_2 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 149 ≤ p3
  · have h4_cut : 151 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 115 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 139 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 149 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_115_139 hp3_lo hp3_hi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp3_list
    rcases hp3_list with rfl | rfl | rfl | rfl
    ·
      have hl3 := lo_127_2 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 167 173 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_167_173 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      exact close_mono4 163 167 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_163_167 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_137_5 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)
    ·
      have hl3 := lo_139_7 hm0 h3d hm3 hm7 heq hs_e hs3
      exact close_mono4 151 157 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
        (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 (gap_151_157 hp4) (by norm_num) (by norm_num)

private lemma elim_67_127 {m p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 127 < p3) (h34 : p3 < p4)
    (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 67 ∣ m) (h2d : 127 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {67, 127, p3, p4}) : False := by
  have hl1 := lo_67_3 hm0 h1d hm3 hm7 heq hs_e hs3
  have hl2 := lo_127_2 hm0 h2d hm3 hm7 heq hs_e hs3
  by_cases h3_cut : 137 ≤ p3
  · have h4_cut : 139 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) (by decide) hp3 hp4 (by decide) h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl h3_cut h4_cut (by norm_num)
  · have hp3_lo : 129 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hp3_hi : p3 ≤ 131 := by
      by_contra hlt; push Not at hlt
      have h3e : p3 % 2 = 1 := hp3_o
      have h_le : p3 < 137 := Nat.lt_of_not_ge h3_cut
      interval_cases p3 <;> first | exact absurd h3e (by decide) | exact absurd hp3 (by norm_num)
    have hp3_list := primes_129_131 hp3_lo hp3_hi hp3
    simp only [Finset.mem_singleton] at hp3_list
    subst hp3_list
    have hl3 := lo_base1 hm0 (by norm_num) h3d
    exact close_mono4 139 149 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 (by norm_num) (by norm_num) h34 hpf
      (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 (gap_139_149 hp4) (by norm_num) (by norm_num)

private lemma elim_p1_71 {m p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 71 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 71 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {71, p2, p3, p4}) : False := by
  by_cases h2_cut : 127 ≤ p2
  · have h3_cut : 129 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_cut h23) (by decide) hp3_o
    have h4_cut : 131 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) hp2 hp3 hp4 h12 h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h2_cut h3_cut h4_cut (by norm_num)
  · have hp2_lo : 73 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hp2_hi : p2 ≤ 113 := by
      by_contra hlt; push Not at hlt
      have h2e : p2 % 2 = 1 := hp2_o
      have h_le : p2 < 127 := Nat.lt_of_not_ge h2_cut
      interval_cases p2 <;> first | exact absurd h2e (by decide) | exact absurd hp2 (by norm_num)
    have hp2_list := primes_73_113 hp2_lo hp2_hi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
    rcases hp2_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_71_73 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_71_79 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_71_83 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_71_89 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_71_97 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_71_101 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_71_103 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_71_107 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_71_109 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_71_113 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf

private lemma elim_p1_67 {m p2 p3 p4 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 67 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1)
    (h1d : 67 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m)
    (hpf : m.primeFactors = {67, p2, p3, p4}) : False := by
  by_cases h2_cut : 131 ≤ p2
  · have h3_cut : 133 ≤ p3 := odd_ge_of_gt (lt_of_le_of_lt h2_cut h23) (by decide) hp3_o
    have h4_cut : 135 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_cut h34) (by decide) hp4_o
    exact elim_upper_m4 hm0 heq (by decide) hp2 hp3 hp4 h12 h23 h34 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl h2_cut h3_cut h4_cut (by norm_num)
  · have hp2_lo : 69 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hp2_hi : p2 ≤ 127 := by
      by_contra hlt; push Not at hlt
      have h2e : p2 % 2 = 1 := hp2_o
      have h_le : p2 < 131 := Nat.lt_of_not_ge h2_cut
      interval_cases p2 <;> first | exact absurd h2e (by decide) | exact absurd hp2 (by norm_num)
    have hp2_list := primes_69_127 hp2_lo hp2_hi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_list
    rcases hp2_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact elim_67_71 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_67_73 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_67_79 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_67_83 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_67_89 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_67_97 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_67_101 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_67_103 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_67_107 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_67_109 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_67_113 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf
    · exact elim_67_127 hm0 hm3 hm7 heq hs_e hs3 h23 h34 hp3 hp4 hp3_o hp4_o h1d h2d h3d hpf

private lemma primes_47_71 {q : ℕ} (h1 : 47 ≤ q) (h2 : q ≤ 71) (hq : q.Prime) :
    q ∈ ({47, 53, 59, 61, 67, 71} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

/-- Subcase `p1 = 47`: smallest prime factor of `m` is `47`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    (∀ p : ℕ, p.Prime → p ∣ m → 47 ≤ p) →
    47 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `p1 = 53`: smallest prime factor of `m` is `53`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    (∀ p : ℕ, p.Prime → p ∣ m → 53 ≤ p) →
    53 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `59 ≤ p1 ≤ 61`: smallest prime factor of `m` is `59` or `61`. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    (∀ p : ℕ, p.Prime → p ∣ m → 59 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 61) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 h3 m hodd hc4 hge47 hle71 hm3 hm7 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, h12, h23, h34, hp1, hp2, hp3, hp4, h1d, h2d, h3d, h4d, hpf, _, _⟩ :=
    omega4_decompose hm0 hc4
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp1_ge : 47 ≤ p1 := hge47 p1 hp1 h1d
  have hp1_le : p1 ≤ 71 := by
    obtain ⟨q, hqp, hqd, hq71⟩ := hle71
    have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl <;> linarith only [h12, h23, h34, hq71]
  have hp2_o := hodd_p hp2 h2d
  have hp3_o := hodd_p hp3 h3d
  have hp4_o := hodd_p hp4 h4d
  have hge_of_eq : ∀ p : ℕ, p1 = p → ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q := by
    intro p hpeq q hqp hqd
    subst hpeq
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl <;> omega
  have hge_range : ∀ lo : ℕ, lo ≤ p1 → ∀ q : ℕ, q.Prime → q ∣ m → lo ≤ q := by
    intro lo hlo q hqp hqd
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl <;> omega
  have hp1_list := primes_47_71 hp1_ge hp1_le hp1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_list
  rcases hp1_list with h47 | h53 | h59 | h61 | h67 | h71
  · have hge := hge_of_eq 47 h47
    rw [h47] at h1d
    exact h1 m hodd hc4 hge h1d hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · have hge := hge_of_eq 53 h53
    rw [h53] at h1d
    exact h2 m hodd hc4 hge h1d hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · exact h3 m hodd hc4 (hge_range 59 (by omega)) ⟨p1, hp1, h1d, by omega⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · exact h3 m hodd hc4 (hge_range 59 (by omega)) ⟨p1, hp1, h1d, by omega⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · subst h67; exact elim_p1_67 hm0 hm3 hm7 heq hs_e hs3 h12 h23 h34 hp2 hp3 hp4 hp2_o hp3_o hp4_o h1d h2d h3d hpf
  · subst h71; exact elim_p1_71 hm0 hm3 hm7 heq hs_e hs3 h12 h23 h34 hp2 hp3 hp4 hp2_o hp3_o hp4_o h1d h2d h3d hpf

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

