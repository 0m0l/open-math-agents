import OMAStatements.S_mo_352286
import Mathlib

/-!
The statement fails for `v = 0`, `w = 1`: the hypothesis holds because `1 / 1 = 1` is an integer, but
a linear equivalence `ℂ⁰ × ℂˢ ≃ (ℂⁿ × ℂ¹) × ℂˢ` would give `0 + s = n + 1 + s` on dimensions.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352286.main) := by
  intro h
  obtain ⟨n, s, ⟨e⟩⟩ := h 0 1 ⟨1, by simp [OMA.S_mo_352286.totalChernPoint]⟩
  have h1 := e.finrank_eq
  simp only [OMA.S_mo_352286.Fiber, Module.finrank_prod, Module.finrank_fin_fun] at h1
  omega
