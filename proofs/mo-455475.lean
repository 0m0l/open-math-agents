import OMAStatements.S_mo_455475
import Mathlib

/-
We take `p = 53`. With `u ^ 3 = 1`, `u ≠ 1` (so `u ^ 2 + u + 1 = 0`), the two cubes are
`x = (44163111 + 43400767 * u) / 10125882` and `y = (-35245697 - 45721232 * u) / 10125882`,
found from the small solution `r = 12 + 23 u`, `s = 42 + 30 u`, `t = -5 + 7 u` of
`r ^ 3 + u * s ^ 3 + 53 * t ^ 3 = 0`. For `x = a + b u`, `y = c + d u` the difference
`x ^ 3 + y ^ 3 - 53 u` equals `(b ^ 3 + d ^ 3) (u ^ 3 - 1) + 3 (a b ^ 2 + c d ^ 2) (u ^ 2 + u + 1)`.
-/

open IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_455475.main := by
  refine ⟨53, by norm_num, by norm_num, fun u hu hu1 => ?_⟩
  have h : u ^ 2 + u + 1 = 0 :=
    (mul_eq_zero.1 (by linear_combination hu : (u - 1) * _ = 0)).resolve_left (sub_ne_zero.2 hu1)
  have hmem (a b : ℚ) : (a : ℂ) + b * u ∈ ℚ⟮u⟯ :=
    add_mem (SubfieldClass.ratCast_mem _ a) (mul_mem (SubfieldClass.ratCast_mem _ b) (mem_adjoin_simple_self ℚ u))
  refine ⟨_, hmem (44163111 / 10125882) (43400767 / 10125882), _,
    hmem (-35245697 / 10125882) (-45721232 / 10125882), ?_⟩
  push_cast
  linear_combination ((43400767 / 10125882) ^ 3 + (-45721232 / 10125882) ^ 3 : ℂ) * hu
    + 3 * ((44163111 / 10125882) * (43400767 / 10125882) ^ 2
      + (-35245697 / 10125882) * (-45721232 / 10125882) ^ 2 : ℂ) * h
