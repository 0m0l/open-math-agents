import OMAStatements.S_mo_381019
import Mathlib
open OMA.S_mo_381019
theorem OMA.solution : type_of% @OMA.S_mo_381019.main := by
  intro h
  let g : Mat := !![(-1 : ℝ), 0; 0, 1]
  have hg : g.det = -1 := by norm_num [g, Matrix.det_fin_two]
  obtain ⟨s, hs, c, _, he⟩ := h g (by rw [hg]; norm_num)
  rw [he, Matrix.det_smul, hs] at hg
  norm_num at hg
  nlinarith [sq_nonneg c]
