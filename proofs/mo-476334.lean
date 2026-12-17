import OMAStatements.S_mo_476334
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_476334.main := by
  intro n hn
  have := congrArg (fun f => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply_ne (by omega : n ≠ 1)] at this
  exact this
