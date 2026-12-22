import OMAStatements.S_mo_332222
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332222.main := by
  intro K _ H2 _ _ cl h
  by_contra hne
  have hp : 0 < ringChar K := Nat.pos_of_ne_zero hne
  have hz : cl ((ringChar K : ℕ) : ℤ) = 0 := by
    rw [show ((ringChar K : ℕ) : ℤ) = (ringChar K) • (1:ℤ) by simp, map_nsmul,
      ← Nat.cast_smul_eq_nsmul K, ringChar.Nat.cast_ringChar, zero_smul]
  have := (h _ hp).1 (a₁ := (0:K)) (a₂ := 1) (by simp [hz])
  exact zero_ne_one this
