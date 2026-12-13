import OMAStatements.S_mo_270401
import Mathlib

open scoped Classical

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270401.main) := by
  intro H
  obtain ⟨r, hr, ⟨e⟩⟩ := H 1 1 (by simp)
  have hsub : Subsingleton (MvPolynomial (Fin 2) ℝ ⧸
      Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) ((1 : MvPolynomial (Fin 2) ℚ) * 1)}) := by
    simp only [mul_one, map_one, Ideal.span_singleton_one]
    infer_instance
  have hs2 : Subsingleton (MvPolynomial (Fin 2) ℝ ⧸
      Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) r}) := e.toEquiv.subsingleton
  have htop : Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) r} = ⊤ :=
    Ideal.Quotient.subsingleton_iff.mp hs2
  have hu : IsUnit (MvPolynomial.map (algebraMap ℚ ℝ) r) := by
    rwa [Ideal.span_singleton_eq_top] at htop
  obtain ⟨u, hu1, hu2⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hu
  apply hr.not_isUnit
  have hr0 : r = MvPolynomial.C (r.coeff 0) := by
    ext m
    have := congrArg (MvPolynomial.coeff m) hu2
    rw [MvPolynomial.coeff_map] at this
    by_cases hm : m = 0
    · subst hm; simp
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)] at this
      rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
      simpa using this
  have hc : IsUnit (r.coeff 0) := isUnit_iff_ne_zero.mpr (fun h0 => hr.ne_zero (by rw [hr0, h0, map_zero]))
  rw [hr0]
  exact hc.map _
