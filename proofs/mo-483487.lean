import OMAStatements.S_mo_483487
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_483487.main := by
  intro n T _ ⟨e⟩ h
  let a : OMA.S_mo_483487.StdSphere n ≃ₜ OMA.S_mo_483487.StdSphere n := Homeomorph.neg _
  have h1 := h.elim (e.trans a) e
  have v : OMA.S_mo_483487.StdSphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h2 := DFunLike.congr_fun h1 (e.symm v)
  simp [a] at h2
  exact ne_neg_of_mem_unit_sphere ℝ v h2.symm
