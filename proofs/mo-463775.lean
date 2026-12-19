import OMAStatements.S_mo_463775
import Mathlib

/-!
On basis elements the second convolution is `square (single a 1) (single b 1) = single (a * b) 1`,
so both distributivity laws follow from `mul_add` and `add_mul`. Over `ℤ`, with `x = single 1 2`
and `y = z = single 0 1`, the left side is `single 0 2` and the right side is `single 0 4`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_463775.main := by
  refine ⟨fun R _ r s t => ?_, AddMonoidAlgebra.single 1 2, AddMonoidAlgebra.single 0 1,
    AddMonoidAlgebra.single 0 1, ?_⟩
  · simp [OMA.S_mo_463775.square, MonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, mul_add, add_mul]
  · intro h
    simp only [OMA.S_mo_463775.square, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.coeff_single, MonoidAlgebra.ofCoeff_single, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.coeff_single, AddMonoidAlgebra.ofCoeff_single] at h
    have h2 := congrArg (fun p : AddMonoidAlgebra ℤ ℤ => p.coeff 0) h
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h2
    norm_num at h2
