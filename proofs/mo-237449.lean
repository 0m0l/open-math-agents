import OMAStatements.S_mo_237449
import Mathlib

/-! An isomorphism would send the unit `T` back to a unit of `ℂ[X]`, that is a nonzero constant `c`;
applying the isomorphism gives `T = C c`, but `T` has degree `1` and `C c` has degree `0`. -/

theorem OMA.solution : type_of% @OMA.S_mo_237449.main := by
  rintro ⟨ψ⟩
  have hu : IsUnit (ψ.symm (LaurentPolynomial.T 1)) := (LaurentPolynomial.isUnit_T 1).map ψ.symm
  obtain ⟨c, hc, hc2⟩ := Polynomial.isUnit_iff.1 hu
  have h := congrArg ψ hc2
  rw [AlgEquiv.apply_symm_apply, ← Polynomial.algebraMap_eq, AlgEquiv.commutes,
    ← LaurentPolynomial.C_eq_algebraMap] at h
  have hd := congrArg LaurentPolynomial.degree h
  rw [LaurentPolynomial.degree_C hc.ne_zero, LaurentPolynomial.degree_T] at hd
  exact one_ne_zero (WithBot.coe_eq_zero.1 hd.symm)
