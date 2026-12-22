import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R2
import Mathlib

/-
Erdős 396, the carry bound for a binary window.
Credit to @sturdy4days. The reduction is by @ksmostofa in #110187.

After shifting right by e bits, adding B = 2^(s-e) clears the block
of ones. The new residue modulo 2^r is i / 2^e < B. Since 2B ≤ 2^r,
the addition must have crossed the modulus from the upper half.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R2.H2 := by
  intro s q i e hi he n r hr
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hr
  let B := 2 ^ (s - e)
  have hs : 2 ^ s = B * 2 ^ e := by
    dsimp only [B]
    rw [← pow_add, Nat.sub_add_cancel he]
  have he' : 0 < 2 ^ e := by positivity
  have ht : i / 2 ^ e < B := by
    rw [Nat.div_lt_iff_lt_mul he', ← hs]
    exact hi
  have hB : 2 * B ≤ 2 ^ r := by
    rw [mul_comm, show B * 2 = 2 ^ (s - e + 1) from (pow_succ _ _).symm]
    exact Nat.pow_le_pow_right (by decide) hlo
  have hn : n + 2 ^ s = i + 2 ^ s * (q + 1) * 2 ^ s := by
    have hx : 2 ^ s * (q + 1) = 2 ^ s * q + (2 ^ s - 1) + 1 := by
      have : 0 < 2 ^ s := by positivity
      rw [Nat.mul_succ]
      omega
    rw [hx, Nat.add_mul, Nat.one_mul]
    unfold n
    omega
  have shift : n / 2 ^ e + B = i / 2 ^ e + 2 ^ s * (q + 1) * B := by
    calc
      _ = (n + 2 ^ s) / 2 ^ e := by rw [hs, Nat.add_mul_div_right _ _ he']
      _ = _ := by
        rw [hn, hs, ← Nat.mul_assoc _ B (2 ^ e), Nat.add_mul_div_right _ _ he']
  have hmod : ((n / 2 ^ e) % 2 ^ r + B) % 2 ^ r = i / 2 ^ e := by
    obtain ⟨k, hk⟩ := pow_dvd_pow (2 : ℕ) (show r ≤ s by omega)
    rw [Nat.mod_add_mod, shift, hk, Nat.mul_assoc, Nat.mul_assoc,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : i / 2 ^ e < 2 ^ r)]
  by_contra! h
  rw [Nat.mod_eq_of_lt (by omega : (n / 2 ^ e) % 2 ^ r + B < 2 ^ r)] at hmod
  omega
