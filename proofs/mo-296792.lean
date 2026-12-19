import OMAStatements.S_mo_296792
import Mathlib
-- Credit: @pankajarm

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_296792.main := by
  intro X J _ A H B R inc res alg hol hcomp halg hhol hres
  have key : QuasiIso (inc ≫ res) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro U
    have h1 := halg U
    have h2 := hhol U
    have h3 := hres U
    rw [← hcomp, Functor.map_comp] at h1
    have : QuasiIso ((((evaluation X.affineOpensᵒᵖ (ModuleCat.{0} ℂ)).obj U).mapHomologicalComplex
      (ComplexShape.up ℕ)).map inc) := quasiIso_of_comp_right _ (((((evaluation X.affineOpensᵒᵖ (ModuleCat.{0} ℂ)).obj U).mapHomologicalComplex (ComplexShape.up ℕ)).map hol))
    rw [Functor.map_comp]
    infer_instance
  infer_instance
