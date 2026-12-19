import OMAStatements.S_mo_268115
import Mathlib

open scoped ComplexOrder

noncomputable def OMA.Jc : (Fin 2 → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun v := fun x => (v 0 + v 1) + (v 0 - v 1) * (x : ℂ)
  map_add' a b := by funext x; simp; ring
  map_smul' c a := by funext x; simp; ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268115.main) := by
  intro h
  have hinj : Function.Injective OMA.Jc := by
    intro v w hvw
    have h0 := congrFun hvw 0
    have h1 := congrFun hvw 1
    simp [OMA.Jc] at h0 h1
    funext i; fin_cases i
    · simp; linear_combination h1/2
    · simp; linear_combination h0 - h1/2
  have hS : (Matrix.diagonal ![(1:ℂ), 0]).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i; fin_cases i <;> simp
  have hu : OMA.S_mo_268115.Radial (OMA.Jc ![1, 1]) := by
    intro x y _; simp [OMA.Jc]
  have key := h 2 OMA.Jc hinj _ hS ![1,1] hu Real.pi 1 (-1) (by norm_num)
  have e1 : (((Real.pi : ℂ) * Complex.I) • (Matrix.diagonal ![(1:ℂ), 0])) = Matrix.diagonal ![(Real.pi : ℂ) * Complex.I, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have e2 : NormedSpace.exp (Matrix.diagonal ![(Real.pi : ℂ) * Complex.I, 0]) = Matrix.diagonal ![-1, 1] := by
    rw [Matrix.exp_diagonal]
    congr 1
    funext i
    fin_cases i
    · simp [← Complex.exp_eq_exp_ℂ]
    · simp
  rw [e1, e2] at key
  simp [OMA.Jc] at key
  norm_num at key
