import OMAStatements.S_mo_468371
import Mathlib

open OMA.S_mo_468371 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  intro h
  have hVf : V (fun p : ℂ × ℂ => p.1) = fun p => p.1 * Complex.exp p.2 := by
    funext p
    simp [V, dx, dy]
  have hUf : U (fun p : ℂ × ℂ => p.1) = fun p => Complex.exp p.2 := by
    funext p
    simp [U, dx]
  have := congrFun (h.1 (fun p : ℂ × ℂ => p.1) differentiable_fst) (0, 0)
  rw [hVf, hUf] at this
  simp [U, V, dx, dy] at this
  norm_num at this
