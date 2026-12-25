import OMAReductions.R_mo_496608_R1_H2_R1
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : OMA.R_mo_496608_R1_H2_R1.H2 := by
  intro n m K _ _ x hx
  -- Extend the ideal of rational relations among the coordinates to a maximal ideal.
  let u : Fin m × Fin n → K := fun t => x t.1 t.2
  let I := MvPolynomial.vanishingIdeal ℚ {u}
  have hI : I.IsPrime := by unfold I; infer_instance
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I hI.ne_top
  -- The Nullstellensatz gives a point over the algebraic closure with all these relations.
  obtain ⟨v, hv⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal
    (AlgebraicClosure ℚ) hJ
  rw [hv] at hIJ
  refine ⟨fun i a => v (i, a), ?_⟩
  intro i j hij
  let p : MvPolynomial (Fin m × Fin n) ℚ :=
    (∏ a, (MvPolynomial.X (i, a) - MvPolynomial.X (j, a)))^2 - 1
  have hp : p ∈ I := by
    apply (MvPolynomial.mem_vanishingIdeal_singleton_iff u p).mpr
    simp [p, u, hx i j hij]
  have hz := (MvPolynomial.mem_vanishingIdeal_singleton_iff v p).mp (hIJ hp)
  simpa [p, sub_eq_zero] using hz
