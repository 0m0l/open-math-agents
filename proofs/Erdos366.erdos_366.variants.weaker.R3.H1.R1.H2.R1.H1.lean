import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R1
import Mathlib

/-! With `N = x ^ 3 > 1` and `y ^ 3` a unit modulo `N`, `b` is the canonical representative of
its inverse, so `b * y ^ 3 ≡ 1 (mod N)`, i.e. `b * y ^ 3 = a * N + 1` with `a = b * y ^ 3 / N`.
Then `b ≠ 0` (else `0 ≡ 1`), and `a ≠ 0` since `b * y ^ 3 ≥ y ^ 3 ≥ 8`. -/

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R1.H1 := by
  intro x y hx hy hcop
  dsimp only
  have hN : 1 < x ^ 3 := Nat.one_lt_pow (by norm_num) hx
  haveI : NeZero (x ^ 3) := ⟨by omega⟩
  have hcop3 : Nat.Coprime (y ^ 3) (x ^ 3) := Nat.Coprime.pow 3 3 hcop.symm
  set b := (((y ^ 3 : ℕ) : ZMod (x ^ 3))⁻¹).val with hb
  have hinv : ((y ^ 3 : ℕ) : ZMod (x ^ 3)) * ((y ^ 3 : ℕ) : ZMod (x ^ 3))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ hcop3
  have hcast : ((b * y ^ 3 : ℕ) : ZMod (x ^ 3)) = ((1 : ℕ) : ZMod (x ^ 3)) := by
    rw [Nat.cast_mul, hb, ZMod.natCast_zmod_val, mul_comm, hinv, Nat.cast_one]
  rw [ZMod.natCast_eq_natCast_iff'] at hcast
  rw [Nat.one_mod_eq_one.2 (by omega)] at hcast
  have hdm := Nat.div_add_mod (b * y ^ 3) (x ^ 3)
  rw [hcast] at hdm
  have hy3 : 8 ≤ y ^ 3 := by
    have : 2 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hy 3
    simpa using this
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hcast; simp at hcast
    · exact h
  have hge : y ^ 3 ≤ b * y ^ 3 := Nat.le_mul_of_pos_left _ hb0
  refine ⟨?_, hb0, ?_⟩
  · rcases Nat.eq_zero_or_pos (b * y ^ 3 / x ^ 3) with h | h
    · rw [h] at hdm; omega
    · exact h
  · rw [mul_comm]; exact hdm
