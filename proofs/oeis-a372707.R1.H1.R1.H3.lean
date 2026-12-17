import OMAReductions.R_oeis_a372707_R1_H1_R1
import Mathlib.Tactic.ReduceModChar
import Mathlib.Data.ZMod.Basic

/-! `2 ^ 4700063497 ≡ 3 (mod 4700063497)`. The power is evaluated in `ZMod 4700063497` by
`reduce_mod_char` (binary exponentiation with certified residues, `Mathlib.Tactic.NormNum.PowMod`),
then transported back with `ZMod.val_natCast`. -/

theorem OMA.solution : OMA.R_oeis_a372707_R1_H1_R1.H3 := by
  unfold OMA.R_oeis_a372707_R1_H1_R1.H3
  refine ⟨4700063497, rfl, ?_⟩
  have h : ((2 ^ 4700063497 : ℕ) : ZMod 4700063497) = 3 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    reduce_mod_char
  have h2 := congrArg ZMod.val h
  rw [ZMod.val_natCast] at h2
  rw [h2]
  rfl
