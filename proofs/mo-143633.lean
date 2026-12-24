import OMAStatements.S_mo_143633
import Mathlib
-- Credit: @pankajarm

open AlgebraicGeometry CategoryTheory

theorem OMA.mo143633_real_not_finiteType : ¬ Algebra.FiniteType ℚ ℝ := by
  intro h
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 h
  have hc : Countable (MvPolynomial (Fin n) ℚ) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    refine le_trans MvPolynomial.cardinalMk_le_max ?_
    simp
  have : Countable ℝ := hf.countable
  exact Cardinal.not_countable_real Set.countable_univ

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143633.main) := by
  intro H
  obtain ⟨Y, g, hg, i, hi, hcomp⟩ := H ℚ ℝ (fun M _ _ _ => Module.Finite.exists_fin' ℝ M)
  have h1 : LocallyOfFiniteType (i ≫ g) := inferInstance
  rw [hcomp, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h1
  apply OMA.mo143633_real_not_finiteType
  exact h1
