import OMAStatements.S_mo_451125
import Mathlib

-- Problem: mo-451125
-- Upstream: https://mathoverflow.net/questions/451125
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_451125

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451125.main) := by
  intro H
  obtain ⟨h, _, _, hp⟩ := H 1 (by simp)
  let z : DelignePoints := (-1, 1)
  have hz : z * z = 1 := by ext <;> simp [z]
  obtain ⟨c, hc⟩ := hp z
  have hg : (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 1 := by
    ext i j
    simp [Matrix.one_apply, apply_ite Complex.ofReal]
  rw [hg, Matrix.mul_one, Matrix.one_mul] at hc
  have hr : rotationRep z = !![0, -Complex.I; Complex.I, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotationRep, z]
  rw [hr] at hc
  have hd := (h z).property
  change (h z : Matrix (Fin 2) (Fin 2) ℂ).det = 1 at hd
  rw [hc, Matrix.det_smul, Matrix.det_fin_two] at hd
  have hs : (h z : Matrix (Fin 2) (Fin 2) ℂ) * (h z : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    change ((h z * h z : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [← map_mul, hz, map_one]
    rfl
  rw [hc, Matrix.smul_mul, Matrix.mul_smul] at hs
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hs
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I] at he hd
  apply one_ne_zero (α := ℂ)
  linear_combination - (he + hd) / 2
