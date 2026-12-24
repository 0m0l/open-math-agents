import OMAStatements.S_mo_225402
import Mathlib
open OMA.S_mo_225402
theorem OMA.solution : type_of% @OMA.S_mo_225402.main := by
  intro n _ a b s k
  have hσ : ∀ y : ZMod n, signedIndex s y * k = y * signedIndex s k := by
    intro y
    cases s <;> simp [signedIndex]
  simp only [ZMod.dft_apply, correlation, smul_eq_mul, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact Fintype.sum_equiv (Equiv.addRight (signedIndex s y)) _ _ fun x => by
    simp only [Equiv.coe_addRight]
    rw [show (ZMod.stdAddChar (-(x * k)) : ℂ) = ZMod.stdAddChar (-(y * -signedIndex s k)) *
        ZMod.stdAddChar (-((x + signedIndex s y) * k)) by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      linear_combination hσ y]
    ring
