import OMAStatements.S_mo_33741
import Mathlib.Tactic.Ring

open OMA.S_mo_33741

theorem OMA.solution : type_of% @OMA.S_mo_33741.main := by
  refine ⟨rfl, rfl, ?_, ?_, ⟨rfl, rfl, rfl⟩, ?_, ⟨rfl, rfl, rfl⟩, ?_, ⟨rfl, rfl⟩⟩
  · intro A Q
    simp only [gysinPush, ptMul, ptLift, htSub, htAdd, htNeg, htMul, htZero,
      cp2Add, cp2Neg, cp2Mul, cp2Zero, zero_mul, mul_zero, add_zero, zero_add, neg_zero]
  all_goals
    intro d
    simp only [integrateHT, thomA1, thomA2, thomA3, classU, critClass, gysinPush,
      ptMul, ptAdd, ptLift, ptScale, ptX, c1TCP2, c2TCP2, chernTCP2,
      htMul, htAdd, htSub, htNeg, htScale, htFromCP2, htT, htOne, htZero,
      cp2Mul, cp2Add, cp2Neg, cp2Scale, cp2One, cp2H, cp2Zero,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, neg_zero]
    ring
