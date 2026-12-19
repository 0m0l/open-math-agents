import OMAStatements.S_mo_321007
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321007.main) := by
  intro h
  obtain ⟨e⟩ := h 4 le_rfl
  have hS : Module.finrank ℚ (OMA.S_mo_321007.Standard 4) = 3 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (∑ i : Fin 4, LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) i)
    have h2 : LinearMap.range (∑ i : Fin 4, LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) i) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro c
      refine ⟨Pi.single 0 c, ?_⟩
      simp [Fin.sum_univ_four]
    rw [h2, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
    simp only [OMA.S_mo_321007.Standard]
    omega
  have hW : Module.finrank ℚ (OMA.S_mo_321007.WedgeCoords 4) = 3 := by
    rw [Module.finrank_fintype_fun_eq_card]
    rfl
  have := e.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    hS, hW, Module.finrank_self] at this
  omega
