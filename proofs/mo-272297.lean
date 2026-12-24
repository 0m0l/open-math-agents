import OMAStatements.S_mo_272297
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272297.main := by
  intro G Q H _ _ _ q ρ k₁ k₂ φ S hS ⟨t, ht⟩ hq hn
  apply hn
  have h : ρ k₁ = t.comp q := MonoidHom.eq_of_eqOn_dense hS (fun y hy => ht y hy)
  rw [h, MonoidHom.comp_apply, hq, map_one]
