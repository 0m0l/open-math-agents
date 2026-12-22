import OMAStatements.S_mo_409690
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.Divisible

private noncomputable instance : DivisibleBy (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ℤ where
  div x n := QuotientAddGroup.mk (Quotient.out x / (n : ℚ))
  div_zero x := by simp
  div_cancel {n} x hn := by
    have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hn']
    exact Quotient.out_eq x

theorem OMA.solution : type_of% @OMA.S_mo_409690.main := by
  have hinj : Module.Injective ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
    (Module.Baer.of_divisible (A := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))).injective
  refine ⟨hinj, ?_⟩
  intro A B _ _ f hf g
  obtain ⟨h, hh⟩ := hinj.out f hf g
  exact ⟨h, LinearMap.ext hh⟩
