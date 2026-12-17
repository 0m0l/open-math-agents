import OMAStatements.S_mo_188290
import Mathlib

open OMA.S_mo_188290 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188290.main) := by
  rintro ⟨solve, _, h⟩
  have hI : IsIntegral ℚ Complex.I :=
    ⟨.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp⟩
  have hmw : minpoly ℚ (1 - Complex.I) = minpoly ℚ (1 + Complex.I) := by
    simpa [sub_eq_add_neg] using minpoly.algEquiv_eq (Complex.conjAe.restrictScalars ℚ) (1 + Complex.I)
  have hz : HasDegreeBound ((minpoly ℚ (1 + Complex.I)).natDegree + 1) (1 + Complex.I) :=
    ⟨isIntegral_one.add hI, by omega⟩
  have hw : HasDegreeBound ((minpoly ℚ (1 + Complex.I)).natDegree + 1) (1 - Complex.I) := ⟨isIntegral_one.sub hI, by rw [hmw]; omega⟩
  have h1 := (h _ _ _ _ hz hz hz 1).2 ⟨by norm_num, 1, 0, by simp⟩
  rw [← show inputOf _ hz hw hw = inputOf _ hz hz hz from Subtype.ext (by simp [inputOf, hmw])] at h1
  obtain ⟨-, r, s, hrs⟩ := (h _ _ _ _ hz hw hw 1).1 h1
  have hre := congrArg Complex.re hrs
  have him := congrArg Complex.im hrs
  simp at hre him
  linarith
