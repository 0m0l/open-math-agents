import OMAStatements.S_mo_98434
import Mathlib

open scoped BigOperators ZMod

theorem OMA.solution : type_of% @OMA.S_mo_98434.main := by
  intro n _ a d C lam _ _ z
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  have key : (n : ℂ)⁻¹ * ∑ k : ZMod n, ZMod.stdAddChar (k * (j - i)) * lam k = (a (j - i) : ℂ) := by
    have h := congrFun (LinearEquiv.symm_apply_apply (ZMod.dft (N := n) (E := ℂ)) (fun j => (a j : ℂ))) (j - i)
    rw [ZMod.invDFT_apply] at h
    simpa [smul_eq_mul] using h
  rw [Matrix.of_apply, key]
  have hC : ∀ i j, C i j = a (j - i) := fun _ _ => rfl
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply, hC]
  by_cases hij : i = j
  · subst hij
    simp
    ring
  · simp [hij]
