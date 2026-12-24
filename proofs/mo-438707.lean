import OMAStatements.S_mo_438707

-- Credit: @yhay81

open OMA.S_mo_438707
open scoped ComplexOrder Matrix

theorem OMA.solution : type_of% @OMA.S_mo_438707.main := by
  intro N A B C c
  refine ⟨?_, ?_, ?_, ?_, fun hA hB => hA.add hB, ?_⟩
  · rw [Matrix.trace_mul_comm A B]
  · rw [add_mul, Matrix.trace_add, Complex.add_re]
  · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  · intro hA
    have hHerm : Aᴴ = A := hA
    have hTrace : 0 ≤ (Aᴴ * A).trace :=
      (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
    have hEq : Aᴴ * A = A * A := by rw [hHerm]
    rw [← hEq]
    refine ⟨(Complex.nonneg_iff.mp hTrace).1, ?_⟩
    constructor
    · intro hRe
      have hZero : (Aᴴ * A).trace = 0 :=
        Complex.ext hRe (Complex.nonneg_iff.mp hTrace).2.symm
      exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hZero
    · intro hZero
      simp [hZero]
  · intro hA hc
    exact hA.smul (Complex.zero_le_real.mpr hc)
