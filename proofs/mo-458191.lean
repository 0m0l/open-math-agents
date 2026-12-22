import OMAStatements.S_mo_458191
open OMA.S_mo_458191

-- At n = 4 both cores are empty, so simpleDim of the row (at most 1) would equal simpleDim of the
-- hook, which is at least 3 - 1: the kernel has dimension 3 and its radical embeds into K via x 0.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458191.main) := fun ⟨F, h⟩ => by
  have := h 4 le_rfl
  have := (aug 4).finrank_range_add_finrank_ker
  have := (aug 4).range.finrank_le
  have := (rad (aug 4).ker).finrank_quotient_add_finrank
  have := (rad (⊤ : Submodule K (Fin 1 → K))).finrank_quotient_le
  have := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.proj 0 ∘ₗ (aug 4).ker.subtype ∘ₗ (rad _).subtype) <|
    (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext <| Subtype.ext <|
      (by decide : ∀ x : Fin 4 → K, (∀ y, aug 4 y = 0 → x ⬝ᵥ y = 0) → x 0 = 0 → x = 0) _ (x.2 ⟨·, ·⟩) hx
  simp [simpleDim, core₂] at *
  omega
