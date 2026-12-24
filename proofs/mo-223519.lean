import OMAStatements.S_mo_223519
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.Rat

open OMA.S_mo_223519

theorem OMA.solution : type_of% @OMA.S_mo_223519.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp [aHat1, aHat2, hirzebruchL1, hirzebruchL2]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · norm_num
  · intro p
    unfold aHat1 hirzebruchL1
    ring
  · intro a b p ha hp h
    have e : b + a * aHat1 p = b + a * hirzebruchL1 p := congrArg Prod.fst h
    have d := mul_left_cancel₀ ha (add_left_cancel e)
    apply hp
    calc
      p = (8 / 3 : ℚ) * (hirzebruchL1 p - aHat1 p) := by
        unfold hirzebruchL1 aHat1
        ring
      _ = 0 := by rw [d, sub_self, mul_zero]
  · norm_num [hirzebruchL1, aHat1]
  · refine ⟨by norm_num [aHat1], by norm_num [phStarAHat, aHat1], ?_⟩
    intro n
    rw [← mul_pow]
    norm_num [aHat1]
