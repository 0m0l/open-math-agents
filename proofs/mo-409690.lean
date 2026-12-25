import OMAStatements.S_mo_409690
import Mathlib.Algebra.Category.Grp.Injective

open OMA.S_mo_409690

theorem OMA.solution : type_of% @OMA.S_mo_409690.main := by
  letI : DivisibleBy (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ℤ :=
    divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
      refine QuotientAddGroup.induction_on x fun q => ?_
      refine ⟨QuotientAddGroup.mk (q / (n : ℚ)), ?_⟩
      change QuotientAddGroup.mk (n • (q / (n : ℚ))) = QuotientAddGroup.mk q
      rw [zsmul_eq_mul, mul_div_cancel₀ q (Int.cast_ne_zero.mpr hn)]
  have hbaer : Module.Baer ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
    Module.Baer.of_divisible _
  refine ⟨hbaer.injective, ?_⟩
  intro A B _ _ f hf g
  exact hbaer.extension_property f hf g
