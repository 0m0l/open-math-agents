import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2` (`ω(b) = 7, p4 = 53`)

Eliminates `p4 = 53` completely.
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

private lemma euler_bad_701 : (3 : ZMod 701) ^ ((701 - 1) / 2) ≠ 1 := by
  have : NeZero 701 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 701) ^ 2 = (9 : ZMod 701) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 701 = 9)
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
    rw [show (9 : ZMod 701) * (81 : ZMod 701) = (28 : ZMod 701) from zmul_step (by norm_num : (9 * 81) % 701 = 28)]
    rw [show (28 : ZMod 701) * (252 : ZMod 701) = (46 : ZMod 701) from zmul_step (by norm_num : (28 * 252) % 701 = 46)]
    rw [show (46 : ZMod 701) * (414 : ZMod 701) = (117 : ZMod 701) from zmul_step (by norm_num : (46 * 414) % 701 = 117)]
    rw [show (117 : ZMod 701) * (528 : ZMod 701) = (88 : ZMod 701) from zmul_step (by norm_num : (117 * 528) % 701 = 88)]
    exact zmul_step (by norm_num : (88 * 231) % 701 = 700)
  intro h; rw [hval] at h
  change ((700 : ℕ) : ZMod 701) = ((1 : ℕ) : ZMod 701) at h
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

private lemma up_exact_k {b p k num den : ℕ} (hp : p.Prime) (hf : b.factorization p = k)
    (hnum : (∑ i ∈ Finset.range (2 * k + 1), p ^ i) = num) (hden : p ^ (2 * k) = den) :
    den * sigma 1 (p ^ (2 * b.factorization p)) ≤ num * p ^ (2 * b.factorization p) := by
  rw [hf, ← hnum, ← hden, sigma_one_apply_prime_pow hp, Nat.mul_comm]

private lemma lo_gt_k {b p k num den : ℕ} (hp : p.Prime)
    (hge : k ≤ b.factorization p) (hne : b.factorization p ≠ k)
    (hnum : (∑ i ∈ Finset.range (2 * (k + 1) + 1), p ^ i) = num) (hden : p ^ (2 * (k + 1)) = den) :
    num * p ^ (2 * b.factorization p) ≤ den * sigma 1 (p ^ (2 * b.factorization p)) := by
  have hk1 : k + 1 ≤ b.factorization p := Nat.lt_of_le_of_ne hge (Ne.symm hne)
  rw [← hnum, ← hden]
  exact sigma_p2e_lower hp hk1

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

private lemma lo_19_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 19 ∣ b) (hsq : SqHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) : 6471681049901 * 19 ^ (2 * b.factorization 19) ≤ 6131066257801 * sigma 1 (19 ^ (2 * b.factorization 19)) := by
  have hsqp : 361 ∣ b := hsq.2.1 hd
  have he2 : 2 ≤ b.factorization 19 := by rw [show (361 : ℕ) = 19 ^ 2 by norm_num] at hsqp; exact ((by norm_num : Nat.Prime 19).pow_dvd_iff_le_factorization hb0).mp hsqp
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
  have he5 : 5 ≤ b.factorization 19 := by
    by_contra hlt
    have heqk : b.factorization 19 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (19 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 19) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma ge_19_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 19 ∣ b) (hsq : SqHyps b) (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2)) (hbads : BadSigHyps b) (_heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1) : 5 ≤ b.factorization 19 := by
  have hsqp : 361 ∣ b := hsq.2.1 hd
  have he2 : 2 ≤ b.factorization 19 := by rw [show (361 : ℕ) = 19 ^ 2 by norm_num] at hsqp; exact ((by norm_num : Nat.Prime 19).pow_dvd_iff_le_factorization hb0).mp hsqp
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
  have he5 : 5 ≤ b.factorization 19 := by
    by_contra hlt
    have heqk : b.factorization 19 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (19 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  exact he5

private lemma lo_base1 {b p : ℕ} (hb0 : b ≠ 0) (hp : p.Prime) (hd : p ∣ b) :
    (p ^ 2 + p + 1) * p ^ (2 * b.factorization p) ≤ p ^ 2 * sigma 1 (p ^ (2 * b.factorization p)) := by
  have he1 : 1 ≤ b.factorization p := (hp.dvd_iff_one_le_factorization hb0).mp hd
  have h := sigma_p2e_lower hp he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma close_mono_b7_u4 {b p0 p1 p2 p3 p4 p5 p6 n0 d0 n1 d1 n2 d2 n3 d3 n4 d4 un4 ud4 n5 d5 : ℕ}
    (Nlo Mup : ℕ)
    (hb0 : b ≠ 0) (heq : 2 * sigma 1 (b ^ 2) = 3 * b ^ 2 - 1)
    (hp0 : p0.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : b.primeFactors = {p0, p1, p2, p3, p4, p5, p6})
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5)
    (hq0 : 1 < p0) (hq1 : 1 < p1) (hq2 : 1 < p2) (hq3 : 1 < p3) (hq5 : 1 < p5) (hM1 : 1 < Mup)
    (hl0 : n0 * p0 ^ (2 * b.factorization p0) ≤ d0 * sigma 1 (p0 ^ (2 * b.factorization p0)))
    (hl1 : n1 * p1 ^ (2 * b.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * b.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * b.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * b.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * b.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * b.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * b.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * b.factorization p4)))
    (hu4 : ud4 * sigma 1 (p4 ^ (2 * b.factorization p4)) ≤ un4 * p4 ^ (2 * b.factorization p4))
    (hb4 : ud4 ≤ p4 ^ (2 * b.factorization p4))
    (hl5 : n5 * p5 ^ (2 * b.factorization p5) ≤ d5 * sigma 1 (p5 ^ (2 * b.factorization p5)))
    (hsplit : p6 ≤ Nlo ∨ Mup ≤ p6)
    (hr_lo : 3 * (d0 * d1 * d2 * d3 * d4 * d5 * Nlo ^ 2) ≤
      2 * (n0 * n1 * n2 * n3 * n4 * n5 * (Nlo ^ 2 + Nlo + 1)))
    (hr_up : 2 * (p0 * p1 * p2 * p3 * un4 * p5 * Mup) <
      3 * ((p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * ud4 * (p5 - 1) * (Mup - 1))) : False := by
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
  · have hu0 := up_mono (e := b.factorization p0) hp0 hq0 le_rfl
    have hu1 := up_mono (e := b.factorization p1) hp1 hq1 le_rfl
    have hu2 := up_mono (e := b.factorization p2) hp2 hq2 le_rfl
    have hu3 := up_mono (e := b.factorization p3) hp3 hq3 le_rfl
    have hu5 := up_mono (e := b.factorization p5) hp5 hq5 le_rfl
    have hu6 := up_mono (e := b.factorization p6) hp6 hM1 hup
    have hU := up_step (up_step (up_step (up_step (up_step (up_step hu0 hu1) hu2) hu3) hu4) hu5) hu6
    rw [← hbsq, ← hs0] at hU
    have he0 := hb_ge hp0 (by rw [hpf]; simp)
    have he1 := hb_ge hp1 (by rw [hpf]; simp)
    have he2 := hb_ge hp2 (by rw [hpf]; simp)
    have he3 := hb_ge hp3 (by rw [hpf]; simp)
    have he5 := hb_ge hp5 (by rw [hpf]; simp)
    have h03 : (p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) ≤
        p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
        p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (le_trans (Nat.sub_le _ _) (Nat.le_self_pow (by omega) p0))
        (le_trans (Nat.sub_le _ _) (Nat.le_self_pow (by omega) p1)))
        (le_trans (Nat.sub_le _ _) (Nat.le_self_pow (by omega) p2)))
        (le_trans (Nat.sub_le _ _) (Nat.le_self_pow (by omega) p3))
    have h5l : p5 - 1 ≤ p5 ^ (2 * b.factorization p5) :=
      le_trans (Nat.sub_le _ _) (Nat.le_self_pow (by omega) p5)
    have h6l : Mup - 1 < p6 ^ (2 * b.factorization p6) :=
      lt_of_lt_of_le (Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one (le_of_lt hM1)) Nat.zero_lt_one)
        (le_trans hup (Nat.le_self_pow (by omega) p6))
    have h05 : (p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * ud4 * (p5 - 1) ≤
        p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
        p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) *
        p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) :=
      Nat.mul_le_mul (Nat.mul_le_mul h03 hb4) h5l
    have h05_pos : 0 < p0 ^ (2 * b.factorization p0) * p1 ^ (2 * b.factorization p1) *
        p2 ^ (2 * b.factorization p2) * p3 ^ (2 * b.factorization p3) *
        p4 ^ (2 * b.factorization p4) * p5 ^ (2 * b.factorization p5) := by
      have := hp0.pos; have := hp1.pos; have := hp2.pos; have := hp3.pos; have := hp4.pos; have := hp5.pos; positivity
    have hDb : (p0 - 1) * (p1 - 1) * (p2 - 1) * (p3 - 1) * ud4 * (p5 - 1) * (Mup - 1) < b ^ 2 := by
      rw [hbsq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h05) (Nat.mul_lt_mul_of_pos_left h6l h05_pos)
    exact elim_upper3 heq hb0 hDb hU hr_up

private lemma lo_53_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 53 ∣ b) (hsq : SqHyps b) :
    8042221 * 53 ^ (2 * b.factorization 53) ≤ 7890481 * sigma 1 (53 ^ (2 * b.factorization 53)) := by
  have hsqp : 2809 ∣ b := hsq.2.2.2.2.2.2.2.2 hd
  have he2 : 2 ≤ b.factorization 53 := by
    rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsqp
    exact ((by norm_num : Nat.Prime 53).pow_dvd_iff_le_factorization hb0).mp hsqp
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 53) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_61_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 61 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    52379047267 * 61 ^ (2 * b.factorization 61) ≤ 51520374361 * sigma 1 (61 ^ (2 * b.factorization 61)) := by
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

private lemma lo_67_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 67 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    20456441 * 67 ^ (2 * b.factorization 67) ≤ 20151121 * sigma 1 (67 ^ (2 * b.factorization 67)) := by
  have he1 : 1 ≤ b.factorization 67 := ((by norm_num : Nat.Prime 67).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 67 := by
    by_contra hlt
    have heqk : b.factorization 67 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (67 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 67) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_73_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 73 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    28792661 * 73 ^ (2 * b.factorization 73) ≤ 28398241 * sigma 1 (73 ^ (2 * b.factorization 73)) := by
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

private lemma lo_79_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 79 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    39449441 * 79 ^ (2 * b.factorization 79) ≤ 38950081 * sigma 1 (79 ^ (2 * b.factorization 79)) := by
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

private lemma lo_83_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 83 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    48037081 * 83 ^ (2 * b.factorization 83) ≤ 47458321 * sigma 1 (83 ^ (2 * b.factorization 83)) := by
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

private lemma lo_97_8 {b : ℕ} (hb0 : b ≠ 0) (hd : 97 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    62065212901958868055012327674641 * 97 ^ (2 * b.factorization 97) ≤ 61425365346268570446197767595521 * sigma 1 (97 ^ (2 * b.factorization 97)) := by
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
  have he8 : 8 ≤ b.factorization 97 := by
    by_contra hlt
    have heqk : b.factorization 97 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 3 ∣ sigma 1 (97 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 97), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 97) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_103_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 103 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    113654321 * 103 ^ (2 * b.factorization 103) ≤ 112550881 * sigma 1 (103 ^ (2 * b.factorization 103)) := by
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

private lemma lo_107_6 {b : ℕ} (hb0 : b ≠ 0) (hd : 107 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    2273438679422717897508601 * 107 ^ (2 * b.factorization 107) ≤ 2252191588960823337718801 * sigma 1 (107 ^ (2 * b.factorization 107)) := by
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

private lemma lo_109_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 109 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    238928370861611831951 * 109 ^ (2 * b.factorization 109) ≤ 236736367459211723401 * sigma 1 (109 ^ (2 * b.factorization 109)) := by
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
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 109) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_127_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 127 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    262209281 * 127 ^ (2 * b.factorization 127) ≤ 260144641 * sigma 1 (127 ^ (2 * b.factorization 127)) := by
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

private lemma lo_137_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 137 ∣ b)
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

private lemma lo_149_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 149 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    496214701 * 149 ^ (2 * b.factorization 149) ≤ 492884401 * sigma 1 (149 ^ (2 * b.factorization 149)) := by
  have he1 : 1 ≤ b.factorization 149 := ((by norm_num : Nat.Prime 149).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 149 := by
    by_contra hlt
    have heqk : b.factorization 149 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (149 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 149), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 149) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_151_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 151 ∣ b)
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

private lemma lo_179_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 179 ∣ b)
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

private lemma lo_181_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 181 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    37948255718327680635911 * 181 ^ (2 * b.factorization 181) ≤ 37738596846955704499801 * sigma 1 (181 ^ (2 * b.factorization 181)) := by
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
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 181) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_191_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 191 ∣ b)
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

private lemma lo_197_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 197 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    1513822861 * 197 ^ (2 * b.factorization 197) ≤ 1506138481 * sigma 1 (197 ^ (2 * b.factorization 197)) := by
  have he1 : 1 ≤ b.factorization 197 := ((by norm_num : Nat.Prime 197).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 197 := by
    by_contra hlt
    have heqk : b.factorization 197 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (197 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 197) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_199_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 199 ∣ b)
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

private lemma lo_223_8 {b : ℕ} (hb0 : b ≠ 0) (hd : 223 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    37569005369139820453037826654141610241 * 223 ^ (2 * b.factorization 223) ≤ 37400534493045023051903127879907791361 * sigma 1 (223 ^ (2 * b.factorization 223)) := by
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
  have he8 : 8 ≤ b.factorization 223 := by
    by_contra hlt
    have heqk : b.factorization 223 = 7 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he7
    have hdiv : 3 ∣ sigma 1 (223 ^ (2 * 7)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 223) he8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_229_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 229 ∣ b)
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

private lemma lo_251_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 251 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    251059142817757 * 251 ^ (2 * b.factorization 251) ≤ 250058907189001 * sigma 1 (251 ^ (2 * b.factorization 251)) := by
  have he1 : 1 ≤ b.factorization 251 := ((by norm_num : Nat.Prime 251).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 251 := by
    by_contra hlt
    have heqk : b.factorization 251 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 43 ∣ sigma 1 (251 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 251), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 43 (by norm_num) (by norm_num) euler_bad_43 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 251 := by
    by_contra hlt
    have heqk : b.factorization 251 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (251 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 251), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 251) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_263_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 263 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    4802611441 * 263 ^ (2 * b.factorization 263) ≤ 4784350561 * sigma 1 (263 ^ (2 * b.factorization 263)) := by
  have he1 : 1 ≤ b.factorization 263 := ((by norm_num : Nat.Prime 263).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 263 := by
    by_contra hlt
    have heqk : b.factorization 263 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (263 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 263), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 263) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_269_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 269 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hbads : BadSigHyps b) :
    5255652061 * 269 ^ (2 * b.factorization 269) ≤ 5236114321 * sigma 1 (269 ^ (2 * b.factorization 269)) := by
  have he1 : 1 ≤ b.factorization 269 := ((by norm_num : Nat.Prime 269).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 269 := by
    by_contra hlt
    have heqk : b.factorization 269 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 151 ∣ sigma 1 (269 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 269), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 151 (by norm_num) (by norm_num) euler_bad_151 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 269) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_271_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 271 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    397577017972177 * 271 ^ (2 * b.factorization 271) ≤ 396109944105121 * sigma 1 (271 ^ (2 * b.factorization 271)) := by
  have he1 : 1 ≤ b.factorization 271 := ((by norm_num : Nat.Prime 271).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 271 := by
    by_contra hlt
    have heqk : b.factorization 271 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (271 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 271), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 271 := by
    by_contra hlt
    have heqk : b.factorization 271 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (271 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 271), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 271) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_277_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 277 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    5908670381 * 277 ^ (2 * b.factorization 277) ≤ 5887339441 * sigma 1 (277 ^ (2 * b.factorization 277)) := by
  have he1 : 1 ≤ b.factorization 277 := ((by norm_num : Nat.Prime 277).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 277 := by
    by_contra hlt
    have heqk : b.factorization 277 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (277 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 277), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 277) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_283_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 283 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    515532370900093 * 283 ^ (2 * b.factorization 283) ≤ 513710701744969 * sigma 1 (283 ^ (2 * b.factorization 283)) := by
  have he1 : 1 ≤ b.factorization 283 := ((by norm_num : Nat.Prime 283).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 283 := by
    by_contra hlt
    have heqk : b.factorization 283 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (283 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 283), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 283 := by
    by_contra hlt
    have heqk : b.factorization 283 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (283 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 283), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 283) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_307_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 307 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    8911903001 * 307 ^ (2 * b.factorization 307) ≤ 8882874001 * sigma 1 (307 ^ (2 * b.factorization 307)) := by
  have he1 : 1 ≤ b.factorization 307 := ((by norm_num : Nat.Prime 307).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 307 := by
    by_contra hlt
    have heqk : b.factorization 307 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (307 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 307), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 307) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_311_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 311 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    8491855304297757670123561 * 311 ^ (2 * b.factorization 311) ≤ 8464550303319308288547601 * sigma 1 (311 ^ (2 * b.factorization 311)) := by
  have he1 : 1 ≤ b.factorization 311 := ((by norm_num : Nat.Prime 311).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 311 := by
    by_contra hlt
    have heqk : b.factorization 311 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (311 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 311), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 311 := by
    by_contra hlt
    have heqk : b.factorization 311 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (311 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 311), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 311 := by
    by_contra hlt
    have heqk : b.factorization 311 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 197 ∣ sigma 1 (311 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 311), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 197 (by norm_num) (by norm_num) euler_bad_197 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 311 := by
    by_contra hlt
    have heqk : b.factorization 311 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (311 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 311), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 311) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_313_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 313 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    9628687541 * 313 ^ (2 * b.factorization 313) ≤ 9597924961 * sigma 1 (313 ^ (2 * b.factorization 313)) := by
  have he1 : 1 ≤ b.factorization 313 := ((by norm_num : Nat.Prime 313).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 313 := by
    by_contra hlt
    have heqk : b.factorization 313 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (313 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 313), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 313) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_317_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 317 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    10129994941 * 317 ^ (2 * b.factorization 317) ≤ 10098039121 * sigma 1 (317 ^ (2 * b.factorization 317)) := by
  have he1 : 1 ≤ b.factorization 317 := ((by norm_num : Nat.Prime 317).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 317 := by
    by_contra hlt
    have heqk : b.factorization 317 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (317 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 317), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 317) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_331_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 331 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    1319113049123437 * 331 ^ (2 * b.factorization 331) ≤ 1315127813325481 * sigma 1 (331 ^ (2 * b.factorization 331)) := by
  have he1 : 1 ≤ b.factorization 331 := ((by norm_num : Nat.Prime 331).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 331 := by
    by_contra hlt
    have heqk : b.factorization 331 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (331 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 331), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 331 := by
    by_contra hlt
    have heqk : b.factorization 331 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (331 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 331), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 331) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_337_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 337 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    12936304421 * 337 ^ (2 * b.factorization 337) ≤ 12897917761 * sigma 1 (337 ^ (2 * b.factorization 337)) := by
  have he1 : 1 ≤ b.factorization 337 := ((by norm_num : Nat.Prime 337).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 337 := by
    by_contra hlt
    have heqk : b.factorization 337 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (337 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 337), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 337) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_347_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 347 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    14540229961 * 347 ^ (2 * b.factorization 347) ≤ 14498327281 * sigma 1 (347 ^ (2 * b.factorization 347)) := by
  have he1 : 1 ≤ b.factorization 347 := ((by norm_num : Nat.Prime 347).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 347 := by
    by_contra hlt
    have heqk : b.factorization 347 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (347 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 347), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 347) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_349_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 349 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    1812169199976451 * 349 ^ (2 * b.factorization 349) ≤ 1806976738085401 * sigma 1 (349 ^ (2 * b.factorization 349)) := by
  have he1 : 1 ≤ b.factorization 349 := ((by norm_num : Nat.Prime 349).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 349 := by
    by_contra hlt
    have heqk : b.factorization 349 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (349 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 349), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 349 := by
    by_contra hlt
    have heqk : b.factorization 349 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (349 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 349), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 349) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_353_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 353 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    15571514821 * 353 ^ (2 * b.factorization 353) ≤ 15527402881 * sigma 1 (353 ^ (2 * b.factorization 353)) := by
  have he1 : 1 ≤ b.factorization 353 := ((by norm_num : Nat.Prime 353).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 353 := by
    by_contra hlt
    have heqk : b.factorization 353 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (353 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 353), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 353) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_359_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 359 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    16656709681 * 359 ^ (2 * b.factorization 359) ≤ 16610312161 * sigma 1 (359 ^ (2 * b.factorization 359)) := by
  have he1 : 1 ≤ b.factorization 359 := ((by norm_num : Nat.Prime 359).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 359 := by
    by_contra hlt
    have heqk : b.factorization 359 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (359 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 359), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 359) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_367_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 367 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    44447324251964285083124177 * 367 ^ (2 * b.factorization 367) ≤ 44326214376618333352652449 * sigma 1 (367 ^ (2 * b.factorization 367)) := by
  have he1 : 1 ≤ b.factorization 367 := ((by norm_num : Nat.Prime 367).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 367 := by
    by_contra hlt
    have heqk : b.factorization 367 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (367 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 367), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 367 := by
    by_contra hlt
    have heqk : b.factorization 367 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 281 ∣ sigma 1 (367 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 367), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 281 (by norm_num) (by norm_num) euler_bad_281 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 367 := by
    by_contra hlt
    have heqk : b.factorization 367 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 113 ∣ sigma 1 (367 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 367), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 113 (by norm_num) (by norm_num) euler_bad_113 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 367 := by
    by_contra hlt
    have heqk : b.factorization 367 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (367 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 367), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 367) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_373_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 373 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    19408913261 * 373 ^ (2 * b.factorization 373) ≤ 19356878641 * sigma 1 (373 ^ (2 * b.factorization 373)) := by
  have he1 : 1 ≤ b.factorization 373 := ((by norm_num : Nat.Prime 373).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 373 := by
    by_contra hlt
    have heqk : b.factorization 373 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (373 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 373), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 373) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_379_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 379 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    61311156725554872362568101 * 379 ^ (2 * b.factorization 379) ≤ 61149385863482168213854201 * sigma 1 (379 ^ (2 * b.factorization 379)) := by
  have he1 : 1 ≤ b.factorization 379 := ((by norm_num : Nat.Prime 379).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 379 := by
    by_contra hlt
    have heqk : b.factorization 379 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (379 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 379), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 379 := by
    by_contra hlt
    have heqk : b.factorization 379 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (379 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 379), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 41 (by norm_num) (by norm_num) euler_bad_41 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 379 := by
    by_contra hlt
    have heqk : b.factorization 379 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (379 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 379), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 379 := by
    by_contra hlt
    have heqk : b.factorization 379 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (379 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 379), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 379) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_389_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 389 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    22957060621 * 389 ^ (2 * b.factorization 389) ≤ 22898045041 * sigma 1 (389 ^ (2 * b.factorization 389)) := by
  have he1 : 1 ≤ b.factorization 389 := ((by norm_num : Nat.Prime 389).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 389 := by
    by_contra hlt
    have heqk : b.factorization 389 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (389 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 389), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 389) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_397_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 397 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    24903325661 * 397 ^ (2 * b.factorization 397) ≤ 24840596881 * sigma 1 (397 ^ (2 * b.factorization 397)) := by
  have he1 : 1 ≤ b.factorization 397 := ((by norm_num : Nat.Prime 397).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 397 := by
    by_contra hlt
    have heqk : b.factorization 397 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (397 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 397), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 397) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_401_6 {b : ℕ} (hb0 : b ≠ 0) (hd : 401 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    17330729856682067140833005791213 * 401 ^ (2 * b.factorization 401) ≤ 17287511078984605626766090564801 * sigma 1 (401 ^ (2 * b.factorization 401)) := by
  have he1 : 1 ≤ b.factorization 401 := ((by norm_num : Nat.Prime 401).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 401 := by
    by_contra hlt
    have heqk : b.factorization 401 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (401 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 401), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 401 := by
    by_contra hlt
    have heqk : b.factorization 401 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (401 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 401), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 401 := by
    by_contra hlt
    have heqk : b.factorization 401 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (401 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 401), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) euler_bad_29 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 401 := by
    by_contra hlt
    have heqk : b.factorization 401 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (401 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 401), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 401 := by
    by_contra hlt
    have heqk : b.factorization 401 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 89 ∣ sigma 1 (401 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 401), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 89 (by norm_num) (by norm_num) euler_bad_89 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 401) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_409_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 409 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    28051518581 * 409 ^ (2 * b.factorization 409) ≤ 27982932961 * sigma 1 (409 ^ (2 * b.factorization 409)) := by
  have he1 : 1 ≤ b.factorization 409 := ((by norm_num : Nat.Prime 409).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 409 := by
    by_contra hlt
    have heqk : b.factorization 409 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (409 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 409), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 409) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_421_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 421 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    175329003232435390152089111 * 421 ^ (2 * b.factorization 421) ≤ 174912544792453358346502201 * sigma 1 (421 ^ (2 * b.factorization 421)) := by
  have he1 : 1 ≤ b.factorization 421 := ((by norm_num : Nat.Prime 421).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 421 := by
    by_contra hlt
    have heqk : b.factorization 421 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (421 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 421), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 421 := by
    by_contra hlt
    have heqk : b.factorization 421 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (421 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 421), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 421 := by
    by_contra hlt
    have heqk : b.factorization 421 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (421 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 421), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 421 := by
    by_contra hlt
    have heqk : b.factorization 421 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (421 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 421), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 421) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_431_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 431 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    221708077559240312415062161 * 431 ^ (2 * b.factorization 431) ≤ 221193673666991494984864801 * sigma 1 (431 ^ (2 * b.factorization 431)) := by
  have he1 : 1 ≤ b.factorization 431 := ((by norm_num : Nat.Prime 431).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 431 := by
    by_contra hlt
    have heqk : b.factorization 431 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (431 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 431), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 431 := by
    by_contra hlt
    have heqk : b.factorization 431 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (431 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 431), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 431 := by
    by_contra hlt
    have heqk : b.factorization 431 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (431 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 431), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) euler_bad_29 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 431 := by
    by_contra hlt
    have heqk : b.factorization 431 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (431 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 431), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 431) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_433_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 433 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    35233495781 * 433 ^ (2 * b.factorization 433) ≤ 35152125121 * sigma 1 (433 ^ (2 * b.factorization 433)) := by
  have he1 : 1 ≤ b.factorization 433 := ((by norm_num : Nat.Prime 433).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 433 := by
    by_contra hlt
    have heqk : b.factorization 433 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (433 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 433), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 433) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_439_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 439 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    37226181521 * 439 ^ (2 * b.factorization 439) ≤ 37141383841 * sigma 1 (439 ^ (2 * b.factorization 439)) := by
  have he1 : 1 ≤ b.factorization 439 := ((by norm_num : Nat.Prime 439).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 439 := by
    by_contra hlt
    have heqk : b.factorization 439 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (439 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 439), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 439) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_443_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 443 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    38600805001 * 443 ^ (2 * b.factorization 443) ≤ 38513670001 * sigma 1 (443 ^ (2 * b.factorization 443)) := by
  have he1 : 1 ≤ b.factorization 443 := ((by norm_num : Nat.Prime 443).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 443 := by
    by_contra hlt
    have heqk : b.factorization 443 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (443 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 443), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 443) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_457_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 457 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    43713558101 * 457 ^ (2 * b.factorization 457) ≤ 43617904801 * sigma 1 (457 ^ (2 * b.factorization 457)) := by
  have he1 : 1 ≤ b.factorization 457 := ((by norm_num : Nat.Prime 457).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 457 := by
    by_contra hlt
    have heqk : b.factorization 457 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (457 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 457), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 457) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_463_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 463 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    46053535841 * 463 ^ (2 * b.factorization 463) ≤ 45954068161 * sigma 1 (463 ^ (2 * b.factorization 463)) := by
  have he1 : 1 ≤ b.factorization 463 := ((by norm_num : Nat.Prime 463).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 463 := by
    by_contra hlt
    have heqk : b.factorization 463 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (463 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 463), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 463) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_467_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 467 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    494424256962371823779424877 * 467 ^ (2 * b.factorization 467) ≤ 493365532643394582186749449 * sigma 1 (467 ^ (2 * b.factorization 467)) := by
  have he1 : 1 ≤ b.factorization 467 := ((by norm_num : Nat.Prime 467).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 467 := by
    by_contra hlt
    have heqk : b.factorization 467 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (467 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 467), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 467 := by
    by_contra hlt
    have heqk : b.factorization 467 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (467 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 467), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 467 := by
    by_contra hlt
    have heqk : b.factorization 467 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 449 ∣ sigma 1 (467 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 467), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 449 (by norm_num) (by norm_num) euler_bad_449 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 467 := by
    by_contra hlt
    have heqk : b.factorization 467 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (467 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 467), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 467) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_479_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 479 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hbads : BadSigHyps b) :
    52753304641 * 479 ^ (2 * b.factorization 479) ≤ 52643172481 * sigma 1 (479 ^ (2 * b.factorization 479)) := by
  have he1 : 1 ≤ b.factorization 479 := ((by norm_num : Nat.Prime 479).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 479 := by
    by_contra hlt
    have heqk : b.factorization 479 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 43 ∣ sigma 1 (479 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 479), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 43 (by norm_num) (by norm_num) euler_bad_43 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 479) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_487_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 487 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    56364873521 * 487 ^ (2 * b.factorization 487) ≤ 56249134561 * sigma 1 (487 ^ (2 * b.factorization 487)) := by
  have he1 : 1 ≤ b.factorization 487 := ((by norm_num : Nat.Prime 487).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 487 := by
    by_contra hlt
    have heqk : b.factorization 487 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (487 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 487), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 487) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_499_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 499 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    15469435877248501 * 499 ^ (2 * b.factorization 499) ≤ 15438435003747001 * sigma 1 (499 ^ (2 * b.factorization 499)) := by
  have he1 : 1 ≤ b.factorization 499 := ((by norm_num : Nat.Prime 499).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 499 := by
    by_contra hlt
    have heqk : b.factorization 499 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (499 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 499), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 499 := by
    by_contra hlt
    have heqk : b.factorization 499 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 101 ∣ sigma 1 (499 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 499), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 101 (by norm_num) (by norm_num) euler_bad_101 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 499) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_509_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 509 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hbads : BadSigHyps b) :
    67255096381 * 509 ^ (2 * b.factorization 509) ≤ 67122964561 * sigma 1 (509 ^ (2 * b.factorization 509)) := by
  have he1 : 1 ≤ b.factorization 509 := ((by norm_num : Nat.Prime 509).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 509 := by
    by_contra hlt
    have heqk : b.factorization 509 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 43 ∣ sigma 1 (509 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 509), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 43 (by norm_num) (by norm_num) euler_bad_43 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 509) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_521_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 521 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    20038292856514927 * 521 ^ (2 * b.factorization 521) ≤ 19999831641819121 * sigma 1 (521 ^ (2 * b.factorization 521)) := by
  have he1 : 1 ≤ b.factorization 521 := ((by norm_num : Nat.Prime 521).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 521 := by
    by_contra hlt
    have heqk : b.factorization 521 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 31 ∣ sigma 1 (521 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 521), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 521 := by
    by_contra hlt
    have heqk : b.factorization 521 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (521 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 521), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 521) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_523_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 523 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    74961443561 * 523 ^ (2 * b.factorization 523) ≤ 74818113841 * sigma 1 (523 ^ (2 * b.factorization 523)) := by
  have he1 : 1 ≤ b.factorization 523 := ((by norm_num : Nat.Prime 523).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 523 := by
    by_contra hlt
    have heqk : b.factorization 523 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (523 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 523), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 523) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_541_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 541 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    25118117976017347 * 541 ^ (2 * b.factorization 541) ≤ 25071688922457241 * sigma 1 (541 ^ (2 * b.factorization 541)) := by
  have he1 : 1 ≤ b.factorization 541 := ((by norm_num : Nat.Prime 541).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 541 := by
    by_contra hlt
    have heqk : b.factorization 541 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (541 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 541), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 541 := by
    by_contra hlt
    have heqk : b.factorization 541 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (541 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 541), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 541) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_547_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 547 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    89689992761 * 547 ^ (2 * b.factorization 547) ≤ 89526025681 * sigma 1 (547 ^ (2 * b.factorization 547)) := by
  have he1 : 1 ≤ b.factorization 547 := ((by norm_num : Nat.Prime 547).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 547 := by
    by_contra hlt
    have heqk : b.factorization 547 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (547 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 547), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 547) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_557_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 557 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    96427561501 * 557 ^ (2 * b.factorization 557) ≤ 96254442001 * sigma 1 (557 ^ (2 * b.factorization 557)) := by
  have he1 : 1 ≤ b.factorization 557 := ((by norm_num : Nat.Prime 557).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 557 := by
    by_contra hlt
    have heqk : b.factorization 557 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (557 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 557), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 557) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_563_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 563 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    100648118041 * 563 ^ (2 * b.factorization 563) ≤ 100469346961 * sigma 1 (563 ^ (2 * b.factorization 563)) := by
  have he1 : 1 ≤ b.factorization 563 := ((by norm_num : Nat.Prime 563).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 563 := by
    by_contra hlt
    have heqk : b.factorization 563 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 31 ∣ sigma 1 (563 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 563), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 563) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_569_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 569 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    105005729461 * 569 ^ (2 * b.factorization 569) ≤ 104821185121 * sigma 1 (569 ^ (2 * b.factorization 569)) := by
  have he1 : 1 ≤ b.factorization 569 := ((by norm_num : Nat.Prime 569).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 569 := by
    by_contra hlt
    have heqk : b.factorization 569 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (569 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 569), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 569) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_571_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 571 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    3690815493368791486045349861 * 571 ^ (2 * b.factorization 571) ≤ 3684351718424187648066286201 * sigma 1 (571 ^ (2 * b.factorization 571)) := by
  have he1 : 1 ≤ b.factorization 571 := ((by norm_num : Nat.Prime 571).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 571 := by
    by_contra hlt
    have heqk : b.factorization 571 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (571 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 571), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 571 := by
    by_contra hlt
    have heqk : b.factorization 571 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (571 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 571), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 571 := by
    by_contra hlt
    have heqk : b.factorization 571 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (571 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 571), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) euler_bad_29 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 571 := by
    by_contra hlt
    have heqk : b.factorization 571 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (571 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 571), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 571) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_577_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 577 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    111034152581 * 577 ^ (2 * b.factorization 577) ≤ 110841719041 * sigma 1 (577 ^ (2 * b.factorization 577)) := by
  have he1 : 1 ≤ b.factorization 577 := ((by norm_num : Nat.Prime 577).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 577 := by
    by_contra hlt
    have heqk : b.factorization 577 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (577 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 577), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 577) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_593_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 593 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    5386168309002247824703683643 * 593 ^ (2 * b.factorization 593) ≤ 5377085394484537457377033249 * sigma 1 (593 ^ (2 * b.factorization 593)) := by
  have he1 : 1 ≤ b.factorization 593 := ((by norm_num : Nat.Prime 593).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 593 := by
    by_contra hlt
    have heqk : b.factorization 593 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 163 ∣ sigma 1 (593 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 593), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 163 (by norm_num) (by norm_num) euler_bad_163 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 593 := by
    by_contra hlt
    have heqk : b.factorization 593 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (593 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 593), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 593 := by
    by_contra hlt
    have heqk : b.factorization 593 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 113 ∣ sigma 1 (593 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 593), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 113 (by norm_num) (by norm_num) euler_bad_113 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 593 := by
    by_contra hlt
    have heqk : b.factorization 593 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 19 ∣ sigma 1 (593 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 593), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 593) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_599_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 599 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    128953438801 * 599 ^ (2 * b.factorization 599) ≤ 128738157601 * sigma 1 (599 ^ (2 * b.factorization 599)) := by
  have he1 : 1 ≤ b.factorization 599 := ((by norm_num : Nat.Prime 599).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 599 := by
    by_contra hlt
    have heqk : b.factorization 599 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (599 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 599), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 599) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_601_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 601 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    47203049172612607 * 601 ^ (2 * b.factorization 601) ≤ 47124508325403601 * sigma 1 (601 ^ (2 * b.factorization 601)) := by
  have he1 : 1 ≤ b.factorization 601 := ((by norm_num : Nat.Prime 601).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 601 := by
    by_contra hlt
    have heqk : b.factorization 601 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (601 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 601), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 601 := by
    by_contra hlt
    have heqk : b.factorization 601 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (601 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 601), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 601) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_607_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 607 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    135978683201 * 607 ^ (2 * b.factorization 607) ≤ 135754665601 * sigma 1 (607 ^ (2 * b.factorization 607)) := by
  have he1 : 1 ≤ b.factorization 607 := ((by norm_num : Nat.Prime 607).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 607 := by
    by_contra hlt
    have heqk : b.factorization 607 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (607 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 607), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 607) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_613_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 613 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    141433064141 * 613 ^ (2 * b.factorization 613) ≤ 141202341361 * sigma 1 (613 ^ (2 * b.factorization 613)) := by
  have he1 : 1 ≤ b.factorization 613 := ((by norm_num : Nat.Prime 613).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 613 := by
    by_contra hlt
    have heqk : b.factorization 613 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (613 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 613), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 613) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_619_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 619 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    147049912361 * 619 ^ (2 * b.factorization 619) ≤ 146812351921 * sigma 1 (619 ^ (2 * b.factorization 619)) := by
  have he1 : 1 ≤ b.factorization 619 := ((by norm_num : Nat.Prime 619).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 619 := by
    by_contra hlt
    have heqk : b.factorization 619 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (619 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 619), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 619) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_631_6 {b : ℕ} (hb0 : b ≠ 0) (hd : 631 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    3990626854076403638058349718037553 * 631 ^ (2 * b.factorization 631) ≤ 3984302564291813457966339655092961 * sigma 1 (631 ^ (2 * b.factorization 631)) := by
  have he1 : 1 ≤ b.factorization 631 := ((by norm_num : Nat.Prime 631).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 631 := by
    by_contra hlt
    have heqk : b.factorization 631 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (631 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 631), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 631 := by
    by_contra hlt
    have heqk : b.factorization 631 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (631 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 631), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 631 := by
    by_contra hlt
    have heqk : b.factorization 631 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (631 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 631), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 631 := by
    by_contra hlt
    have heqk : b.factorization 631 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (631 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 631), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ b.factorization 631 := by
    by_contra hlt
    have heqk : b.factorization 631 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 89 ∣ sigma 1 (631 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 631), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 89 (by norm_num) (by norm_num) euler_bad_89 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 631) he6
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_641_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 641 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    11728928821548535306061859211 * 641 ^ (2 * b.factorization 641) ≤ 11710630960672484548954118401 * sigma 1 (641 ^ (2 * b.factorization 641)) := by
  have he1 : 1 ≤ b.factorization 641 := ((by norm_num : Nat.Prime 641).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 641 := by
    by_contra hlt
    have heqk : b.factorization 641 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (641 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 641), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 641 := by
    by_contra hlt
    have heqk : b.factorization 641 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (641 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 641), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 641 := by
    by_contra hlt
    have heqk : b.factorization 641 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 281 ∣ sigma 1 (641 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 641), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 281 (by norm_num) (by norm_num) euler_bad_281 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 641 := by
    by_contra hlt
    have heqk : b.factorization 641 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (641 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 641), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 641) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_643_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 643 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    171206337401 * 643 ^ (2 * b.factorization 643) ≤ 170940075601 * sigma 1 (643 ^ (2 * b.factorization 643)) := by
  have he1 : 1 ≤ b.factorization 643 := ((by norm_num : Nat.Prime 643).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 643 := by
    by_contra hlt
    have heqk : b.factorization 643 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (643 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 643), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 643) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_647_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 647 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (_hbads : BadSigHyps b) :
    175504754161 * 647 ^ (2 * b.factorization 647) ≤ 175233494881 * sigma 1 (647 ^ (2 * b.factorization 647)) := by
  have he1 : 1 ≤ b.factorization 647 := ((by norm_num : Nat.Prime 647).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 647 := by
    by_contra hlt
    have heqk : b.factorization 647 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 211 ∣ sigma 1 (647 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 647), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 211 (by norm_num) (by norm_num) euler_bad_211 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 647) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_653_3 {b : ℕ} (hb0 : b ≠ 0) (hd : 653 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    77650574495881843 * 653 ^ (2 * b.factorization 653) ≤ 77531660905535929 * sigma 1 (653 ^ (2 * b.factorization 653)) := by
  have he1 : 1 ≤ b.factorization 653 := ((by norm_num : Nat.Prime 653).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 653 := by
    by_contra hlt
    have heqk : b.factorization 653 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (653 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 653), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 653 := by
    by_contra hlt
    have heqk : b.factorization 653 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (653 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 653), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.2.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 653) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_661_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 661 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    15946747540943146154917110311 * 661 ^ (2 * b.factorization 661) ≤ 15922622355555940184939928601 * sigma 1 (661 ^ (2 * b.factorization 661)) := by
  have he1 : 1 ≤ b.factorization 661 := ((by norm_num : Nat.Prime 661).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 661 := by
    by_contra hlt
    have heqk : b.factorization 661 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (661 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 661), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 661 := by
    by_contra hlt
    have heqk : b.factorization 661 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (661 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 661), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 661 := by
    by_contra hlt
    have heqk : b.factorization 661 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (661 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 661), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) euler_bad_29 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 661 := by
    by_contra hlt
    have heqk : b.factorization 661 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (661 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 661), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 661) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_673_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 673 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    205449953861 * 673 ^ (2 * b.factorization 673) ≤ 205144679041 * sigma 1 (673 ^ (2 * b.factorization 673)) := by
  have he1 : 1 ≤ b.factorization 673 := ((by norm_num : Nat.Prime 673).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 673 := by
    by_contra hlt
    have heqk : b.factorization 673 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (673 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 673), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 673) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_683_2 {b : ℕ} (hb0 : b ≠ 0) (hd : 683 ∣ b)
    (_hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    217931066281 * 683 ^ (2 * b.factorization 683) ≤ 217611987121 * sigma 1 (683 ^ (2 * b.factorization 683)) := by
  have he1 : 1 ≤ b.factorization 683 := ((by norm_num : Nat.Prime 683).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 683 := by
    by_contra hlt
    have heqk : b.factorization 683 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 7 ∣ sigma 1 (683 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 683), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 683) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_691_5 {b : ℕ} (hb0 : b ≠ 0) (hd : 691 ∣ b)
    (hs_e : ∀ q : ℕ, q.Prime → q ≠ 2 → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (b ^ 2))
    (hbads : BadSigHyps b) :
    24854751785966517721989384461 * 691 ^ (2 * b.factorization 691) ≤ 24818782535914467768701411401 * sigma 1 (691 ^ (2 * b.factorization 691)) := by
  have he1 : 1 ≤ b.factorization 691 := ((by norm_num : Nat.Prime 691).dvd_iff_one_le_factorization hb0).mp hd
  have he2 : 2 ≤ b.factorization 691 := by
    by_contra hlt
    have heqk : b.factorization 691 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 3 ∣ sigma 1 (691 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 691), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he3 : 3 ≤ b.factorization 691 := by
    by_contra hlt
    have heqk : b.factorization 691 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (691 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 691), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.2.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ b.factorization 691 := by
    by_contra hlt
    have heqk : b.factorization 691 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (691 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 691), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) euler_bad_29 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ b.factorization 691 := by
    by_contra hlt
    have heqk : b.factorization 691 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (691 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 691), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hbads.1 (dvd_sigma_of_factorization_eq hb0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 691) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma gap_691_701 {q : ℕ} (hq : q.Prime) : q ≤ 691 ∨ 701 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_701_709 {q : ℕ} (hq : q.Prime) : q ≤ 701 ∨ 709 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_709_719 {q : ℕ} (hq : q.Prime) : q ≤ 709 ∨ 719 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_719_727 {q : ℕ} (hq : q.Prime) : q ≤ 719 ∨ 727 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_727_733 {q : ℕ} (hq : q.Prime) : q ≤ 727 ∨ 733 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_733_739 {q : ℕ} (hq : q.Prime) : q ≤ 733 ∨ 739 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_751_757 {q : ℕ} (hq : q.Prime) : q ≤ 751 ∨ 757 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_761_769 {q : ℕ} (hq : q.Prime) : q ≤ 761 ∨ 769 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_769_773 {q : ℕ} (hq : q.Prime) : q ≤ 769 ∨ 773 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_773_787 {q : ℕ} (hq : q.Prime) : q ≤ 773 ∨ 787 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_787_797 {q : ℕ} (hq : q.Prime) : q ≤ 787 ∨ 797 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_811_821 {q : ℕ} (hq : q.Prime) : q ≤ 811 ∨ 821 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_823_827 {q : ℕ} (hq : q.Prime) : q ≤ 823 ∨ 827 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_829_839 {q : ℕ} (hq : q.Prime) : q ≤ 829 ∨ 839 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_839_853 {q : ℕ} (hq : q.Prime) : q ≤ 839 ∨ 853 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_863_877 {q : ℕ} (hq : q.Prime) : q ≤ 863 ∨ 877 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_887_907 {q : ℕ} (hq : q.Prime) : q ≤ 887 ∨ 907 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_911_919 {q : ℕ} (hq : q.Prime) : q ≤ 911 ∨ 919 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_919_929 {q : ℕ} (hq : q.Prime) : q ≤ 919 ∨ 929 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_929_937 {q : ℕ} (hq : q.Prime) : q ≤ 929 ∨ 937 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_953_967 {q : ℕ} (hq : q.Prime) : q ≤ 953 ∨ 967 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_983_991 {q : ℕ} (hq : q.Prime) : q ≤ 983 ∨ 991 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_997_1009 {q : ℕ} (hq : q.Prime) : q ≤ 997 ∨ 1009 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1069_1087 {q : ℕ} (hq : q.Prime) : q ≤ 1069 ∨ 1087 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1129_1151 {q : ℕ} (hq : q.Prime) : q ≤ 1129 ∨ 1151 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1163_1171 {q : ℕ} (hq : q.Prime) : q ≤ 1163 ∨ 1171 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1187_1193 {q : ℕ} (hq : q.Prime) : q ≤ 1187 ∨ 1193 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1237_1249 {q : ℕ} (hq : q.Prime) : q ≤ 1237 ∨ 1249 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1259_1277 {q : ℕ} (hq : q.Prime) : q ≤ 1259 ∨ 1277 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1321_1327 {q : ℕ} (hq : q.Prime) : q ≤ 1321 ∨ 1327 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1423_1427 {q : ℕ} (hq : q.Prime) : q ≤ 1423 ∨ 1427 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1459_1471 {q : ℕ} (hq : q.Prime) : q ≤ 1459 ∨ 1471 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1481_1483 {q : ℕ} (hq : q.Prime) : q ≤ 1481 ∨ 1483 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1523_1531 {q : ℕ} (hq : q.Prime) : q ≤ 1523 ∨ 1531 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1621_1627 {q : ℕ} (hq : q.Prime) : q ≤ 1621 ∨ 1627 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1699_1709 {q : ℕ} (hq : q.Prime) : q ≤ 1699 ∨ 1709 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1759_1777 {q : ℕ} (hq : q.Prime) : q ≤ 1759 ∨ 1777 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1873_1877 {q : ℕ} (hq : q.Prime) : q ≤ 1873 ∨ 1877 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_1907_1913 {q : ℕ} (hq : q.Prime) : q ≤ 1907 ∨ 1913 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2137_2141 {q : ℕ} (hq : q.Prime) : q ≤ 2137 ∨ 2141 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2179_2203 {q : ℕ} (hq : q.Prime) : q ≤ 2179 ∨ 2203 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2503_2521 {q : ℕ} (hq : q.Prime) : q ≤ 2503 ∨ 2521 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_2861_2879 {q : ℕ} (hq : q.Prime) : q ≤ 2861 ∨ 2879 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3083_3089 {q : ℕ} (hq : q.Prime) : q ≤ 3083 ∨ 3089 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_3673_3677 {q : ℕ} (hq : q.Prime) : q ≤ 3673 ∨ 3677 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4297_4327 {q : ℕ} (hq : q.Prime) : q ≤ 4297 ∨ 4327 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_4889_4903 {q : ℕ} (hq : q.Prime) : q ≤ 4889 ∨ 4903 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_6173_6197 {q : ℕ} (hq : q.Prime) : q ≤ 6173 ∨ 6197 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_8501_8513 {q : ℕ} (hq : q.Prime) : q ≤ 8501 ∨ 8513 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_17627_17657 {q : ℕ} (hq : q.Prime) : q ≤ 17627 ∨ 17657 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_108139_108161 {q : ℕ} (hq : q.Prime) : q ≤ 108139 ∨ 108161 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_108187_108191 {q : ℕ} (hq : q.Prime) : q ≤ 108187 ∨ 108191 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma primes_55_134 {q : ℕ} (h1 : 55 ≤ q) (h2 : q ≤ 134) (hq : q.Prime) :
    q ∈ ({59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_135_214 {q : ℕ} (h1 : 135 ≤ q) (h2 : q ≤ 214) (hq : q.Prime) :
    q ∈ ({137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_55_214 {q : ℕ} (h1 : 55 ≤ q) (h2 : q ≤ 214) (hq : q.Prime) :
    q ∈ ({59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211} : Finset ℕ) := by
  by_cases hm : q ≤ 134
  · have h := primes_55_134 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_135_214 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_215_294 {q : ℕ} (h1 : 215 ≤ q) (h2 : q ≤ 294) (hq : q.Prime) :
    q ∈ ({223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_295_373 {q : ℕ} (h1 : 295 ≤ q) (h2 : q ≤ 373) (hq : q.Prime) :
    q ∈ ({307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_215_373 {q : ℕ} (h1 : 215 ≤ q) (h2 : q ≤ 373) (hq : q.Prime) :
    q ∈ ({223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373} : Finset ℕ) := by
  by_cases hm : q ≤ 294
  · have h := primes_215_294 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_295_373 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_55_373 {q : ℕ} (h1 : 55 ≤ q) (h2 : q ≤ 373) (hq : q.Prime) :
    q ∈ ({59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373} : Finset ℕ) := by
  by_cases hm : q ≤ 214
  · have h := primes_55_214 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_215_373 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_374_453 {q : ℕ} (h1 : 374 ≤ q) (h2 : q ≤ 453) (hq : q.Prime) :
    q ∈ ({379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_454_532 {q : ℕ} (h1 : 454 ≤ q) (h2 : q ≤ 532) (hq : q.Prime) :
    q ∈ ({457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_374_532 {q : ℕ} (h1 : 374 ≤ q) (h2 : q ≤ 532) (hq : q.Prime) :
    q ∈ ({379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523} : Finset ℕ) := by
  by_cases hm : q ≤ 453
  · have h := primes_374_453 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_454_532 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_533_612 {q : ℕ} (h1 : 533 ≤ q) (h2 : q ≤ 612) (hq : q.Prime) :
    q ∈ ({541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_613_691 {q : ℕ} (h1 : 613 ≤ q) (h2 : q ≤ 691) (hq : q.Prime) :
    q ∈ ({613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_533_691 {q : ℕ} (h1 : 533 ≤ q) (h2 : q ≤ 691) (hq : q.Prime) :
    q ∈ ({541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691} : Finset ℕ) := by
  by_cases hm : q ≤ 612
  · have h := primes_533_612 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_613_691 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_374_691 {q : ℕ} (h1 : 374 ≤ q) (h2 : q ≤ 691) (hq : q.Prime) :
    q ∈ ({379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691} : Finset ℕ) := by
  by_cases hm : q ≤ 532
  · have h := primes_374_532 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_533_691 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_55_691 {q : ℕ} (h1 : 55 ≤ q) (h2 : q ≤ 691) (hq : q.Prime) :
    q ∈ ({59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691} : Finset ℕ) := by
  by_cases hm : q ≤ 373
  · have h := primes_55_373 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_374_691 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro b hodd h3b h5b hc7 h49 h11d h13d h121 h169 h17n h19d hge53 h53d
    hs17_sq hs19_sq hs23_sq hs29_sq hs31_sq hs37_sq hs41_sq hs43_sq hs53_sq
    hs3 hs5 hs7 hs17 hs19 hs31 hs67 hs307 hs1723 _hmod4 heq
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
  have hp5_o := hodd_p hp5 h5d; have hp6_o := hodd_p hp6 h6d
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
      interval_cases p1 <;> first | exact absurd hp1_o (by decide) | exact absurd hp1 (by norm_num) | linarith only [h01]
    exact le_antisymm hle hge11
  subst hp1_eq
  have hp2_eq : p2 = 13 := by
    have hm : 13 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13d, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : p2 ≤ 13 := by rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h23, h34, h45, h56]
    exact le_antisymm hle (odd_ge_of_gt h12 (by decide) (hodd_p hp2 h2d))
  subst hp2_eq
  have hp3_eq : p3 = 19 := by
    have hm : 19 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19d, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : p3 ≤ 19 := by rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h34, h45, h56]
    have hp3_o := hodd_p hp3 h3d
    have hge19 : 19 ≤ p3 := by
      by_contra hlt; push Not at hlt
      interval_cases p3 <;> first | exact h17n h3d | exact absurd hp3_o (by decide) | exact absurd hp3 (by norm_num) | linarith only [h23]
    exact le_antisymm hle hge19
  subst hp3_eq
  have hp4_eq : p4 = 53 := by
    have hm : 53 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h53d, hb0⟩
    rw [hpf] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hle : p4 ≤ 53 := by rcases hm with h | h | h | h | h | h | h <;> linarith only [h, h45, h56]
    exact le_antisymm hle (hge53 p4 hp4 h34 h4d)
  subst hp4_eq
  by_cases h5_cut : 701 ≤ p5
  · have h6_cut : 709 ≤ p6 := (gap_701_709 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_b7 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6
      (by norm_num) (by norm_num) (by norm_num) h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hl0 := lo_7_6 hb0 h49 heq hs_e hbads
    have hl1 := lo_11_6 hb0 h121 heq hs_e hbads
    have hl2 := lo_13_7 hb0 h169 heq hs_e hbads
    have hl3 := lo_19_5 hb0 h3d hsq heq hs_e hbads
    have hl4 := lo_53_2 hb0 h4d hsq
    have hp5_lo : 55 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hp5_hi : p5 ≤ 691 := (gap_691_701 hp5).resolve_right h5_cut
    have hp5_list := primes_55_691 hp5_lo hp5_hi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp5_list
    rcases hp5_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_61_3 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_67_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_73_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_79_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_83_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_97_8 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_103_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_107_6 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_109_5 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_127_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_137_3 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_139_6 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_149_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_151_3 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_157_3 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_163_3 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_179_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_181_5 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_191_5 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_193_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_197_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_199_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_211_5 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_223_8 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_229_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_233_5 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_239_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_241_3 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_251_3 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_263_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_269_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_271_3 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_277_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_283_3 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_307_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_311_5 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_313_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_317_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_331_3 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_337_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_347_2 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_349_3 hb0 h5d hs_e hbads
      exact close_lo6 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        hl0 hl1 hl2 hl3 hl4 hl5 (by norm_num)
    ·
      have hl5 := lo_353_2 hb0 h5d hs_e hbads
      by_cases hp4e : b.factorization 53 = 2
      · have hu4 := up_exact_k (by norm_num : Nat.Prime 53) hp4e (by rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num : (∑ i ∈ Finset.range (2 * 2 + 1), 53 ^ i) = 8042221) (by norm_num : (53 : ℕ) ^ (2 * 2) = 7890481)
        exact close_mono_b7_u4 108139 108161 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
          (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl0 hl1 hl2 hl3 hl4 hu4 (by rw [hp4e]; norm_num) hl5 (gap_108139_108161 hp6) (by norm_num) (by norm_num)
      · have hge4 : 2 ≤ b.factorization 53 := by have hsqp := hsq.2.2.2.2.2.2.2.2 h4d; rw [show (2809 : ℕ) = 53 ^ 2 by norm_num] at hsqp; exact ((by norm_num : Nat.Prime 53).pow_dvd_iff_le_factorization hb0).mp hsqp
        have hl4_hi := lo_gt_k (by norm_num : Nat.Prime 53) hge4 hp4e (by rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num : (∑ i ∈ Finset.range (2 * (2 + 1) + 1), 53 ^ i) = 22590598843) (by norm_num : (53 : ℕ) ^ (2 * (2 + 1)) = 22164361129)
        exact close_mono_b7 108187 108191 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
          (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl0 hl1 hl2 hl3 hl4_hi hl5 (gap_108187_108191 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_359_2 hb0 h5d hs_e hbads
      exact close_mono_b7 17627 17657 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_17627_17657 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_367_5 hb0 h5d hs_e hbads
      exact close_mono_b7 8501 8513 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_8501_8513 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_373_2 hb0 h5d hs_e hbads
      exact close_mono_b7 6173 6197 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_6173_6197 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_379_5 hb0 h5d hs_e hbads
      exact close_mono_b7 4889 4903 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_4889_4903 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_mono_b7 4297 4327 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_4297_4327 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_389_2 hb0 h5d hs_e hbads
      exact close_mono_b7 3673 3677 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_3673_3677 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_397_2 hb0 h5d hs_e hbads
      exact close_mono_b7 3083 3089 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_3083_3089 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_401_6 hb0 h5d hs_e hbads
      exact close_mono_b7 2861 2879 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_2861_2879 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_409_2 hb0 h5d hs_e hbads
      exact close_mono_b7 2503 2521 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_2503_2521 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_mono_b7 2179 2203 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_2179_2203 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_421_5 hb0 h5d hs_e hbads
      exact close_mono_b7 2137 2141 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_2137_2141 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_431_5 hb0 h5d hs_e hbads
      exact close_mono_b7 1907 1913 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1907_1913 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_433_2 hb0 h5d hs_e hbads
      exact close_mono_b7 1873 1877 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1873_1877 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_439_2 hb0 h5d hs_e hbads
      exact close_mono_b7 1759 1777 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1759_1777 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_443_2 hb0 h5d hs_e hbads
      exact close_mono_b7 1699 1709 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1699_1709 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_mono_b7 1621 1627 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1621_1627 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_457_2 hb0 h5d hs_e hbads
      exact close_mono_b7 1523 1531 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1523_1531 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_mono_b7 1481 1483 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1481_1483 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_463_2 hb0 h5d hs_e hbads
      exact close_mono_b7 1459 1471 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1459_1471 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_467_5 hb0 h5d hs_e hbads
      exact close_mono_b7 1423 1427 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1423_1427 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_479_2 hb0 h5d hs_e hbads
      exact close_mono_b7 1321 1327 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1321_1327 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_487_2 hb0 h5d hs_e hbads
      exact close_mono_b7 1259 1277 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1259_1277 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_mono_b7 1237 1249 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1237_1249 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_499_3 hb0 h5d hs_e hbads
      exact close_mono_b7 1187 1193 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1187_1193 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_mono_b7 1163 1171 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1163_1171 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_509_2 hb0 h5d hs_e hbads
      exact close_mono_b7 1129 1151 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1129_1151 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_521_3 hb0 h5d hs_e hbads
      exact close_mono_b7 1069 1087 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1069_1087 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_523_2 hb0 h5d hs_e hbads
      exact close_mono_b7 1069 1087 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_1069_1087 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_541_3 hb0 h5d hs_e hbads
      exact close_mono_b7 997 1009 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_997_1009 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_547_2 hb0 h5d hs_e hbads
      exact close_mono_b7 983 991 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_983_991 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_557_2 hb0 h5d hs_e hbads
      exact close_mono_b7 953 967 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_953_967 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_563_2 hb0 h5d hs_e hbads
      exact close_mono_b7 929 937 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_929_937 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_569_2 hb0 h5d hs_e hbads
      exact close_mono_b7 919 929 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_919_929 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_571_5 hb0 h5d hs_e hbads
      exact close_mono_b7 911 919 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_911_919 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_577_2 hb0 h5d hs_e hbads
      exact close_mono_b7 887 907 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_887_907 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_mono_b7 863 877 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_863_877 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_593_5 hb0 h5d hs_e hbads
      exact close_mono_b7 863 877 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_863_877 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_599_2 hb0 h5d hs_e hbads
      exact close_mono_b7 839 853 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_839_853 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_601_3 hb0 h5d hs_e hbads
      exact close_mono_b7 839 853 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_839_853 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_607_2 hb0 h5d hs_e hbads
      exact close_mono_b7 829 839 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_829_839 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_613_2 hb0 h5d hs_e hbads
      exact close_mono_b7 823 827 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_823_827 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_mono_b7 811 821 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_811_821 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_619_2 hb0 h5d hs_e hbads
      exact close_mono_b7 811 821 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_811_821 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_631_6 hb0 h5d hs_e hbads
      exact close_mono_b7 787 797 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_787_797 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_641_5 hb0 h5d hs_e hbads
      exact close_mono_b7 773 787 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_773_787 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_643_2 hb0 h5d hs_e hbads
      exact close_mono_b7 773 787 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_773_787 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_647_2 hb0 h5d hs_e hbads
      exact close_mono_b7 769 773 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_769_773 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_653_3 hb0 h5d hs_e hbads
      exact close_mono_b7 761 769 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_761_769 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_mono_b7 751 757 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_751_757 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_661_5 hb0 h5d hs_e hbads
      exact close_mono_b7 751 757 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_751_757 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_673_2 hb0 h5d hs_e hbads
      exact close_mono_b7 733 739 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_733_739 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_base1 hb0 (by norm_num) h5d
      exact close_mono_b7 727 733 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_727_733 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_683_2 hb0 h5d hs_e hbads
      exact close_mono_b7 719 727 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_719_727 hp6) (by norm_num) (by norm_num)
    ·
      have hl5 := lo_691_5 hb0 h5d hs_e hbads
      exact close_mono_b7 709 719 hb0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl0 hl1 hl2 hl3 hl4 hl5 (gap_709_719 hp6) (by norm_num) (by norm_num)
