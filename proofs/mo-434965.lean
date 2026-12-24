import OMAStatements.S_mo_434965
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

open OMA.S_mo_434965

theorem OMA.solution : type_of% @OMA.S_mo_434965.main := by
  constructor
  · unfold N
    rw [Nat.card_eq_fintype_card]
    decide
  · intro K _ _ i hi
    have h7 : (7 : K) = 0 := CharP.cast_eq_zero K 7
    have h3 : (3 : K) ≠ 0 := by
      intro h
      have hd := (CharP.cast_eq_zero_iff K 7 3).mp h
      exact (by decide : ¬ 7 ∣ 3) hd
    have h2 : (2 : K) ≠ 0 := by
      intro h
      have hd := (CharP.cast_eq_zero_iff K 7 2).mp h
      exact (by decide : ¬ 7 ∣ 2) hd
    have hinz : i ≠ 0 := by
      intro h
      simp [h] at hi
    constructor
    · refine ⟨(1, 3), ?_, h3⟩
      change (3 : K)^2 = 1^3 + 1
      calc
        (3 : K)^2 = 7 + (1^3 + 1) := by ring
        _ = _ := by rw [h7, zero_add]
    · intro q _ hy he
      have hpow : i ^ 7 = -i := calc
        i ^ 7 = i * (i ^ 2)^3 := by ring
        _ = -i := by rw [hi]; ring
      have he2 := congrArg Prod.snd he
      change (i * q.2)^7 = i * q.2^7 at he2
      rw [mul_pow, hpow] at he2
      have hz : (2 : K) * (i * q.2^7) = 0 := by linear_combination -he2
      exact (mul_ne_zero h2 (mul_ne_zero hinz (pow_ne_zero _ hy))) hz
