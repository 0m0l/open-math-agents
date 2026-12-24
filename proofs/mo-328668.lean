import OMAStatements.S_mo_328668
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328668.main) := by
  intro h
  obtain ⟨D, hD⟩ := h (Fin 2 → ZMod 2)
  let a : Module.Dual (ZMod 2) (Fin 2 → ZMod 2) := LinearMap.proj 0
  let b : Module.Dual (ZMod 2) (Fin 2 → ZMod 2) := LinearMap.proj 1
  have h1 := (D a b).map_add (Pi.single 0 1) (Pi.single 1 1)
  rw [hD, hD, hD] at h1
  simp [a, b] at h1
