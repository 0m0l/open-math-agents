import OMAStatements.S_mo_478461

open CategoryTheory SimplexCategory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478461.main) := by
  intro hmain
  let α : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 := SimplexCategory.δ (0 : Fin 2)
  let φ : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 2 := SimplexCategory.δ (0 : Fin 3)
  have hiff := hmain (SimplexCategory.mk 0) (SimplexCategory.mk 1) (SimplexCategory.mk 1)
    (SimplexCategory.mk 2) α α φ φ rfl
  have hrb := hiff.mp rfl
  haveI : IsIso φ :=
    hrb.2.2 (SimplexCategory.mk 1) φ (𝟙 (SimplexCategory.mk 1)) (𝟙 (SimplexCategory.mk 1))
      inferInstance (Category.id_comp φ) (Category.id_comp φ)
  have hlen : (SimplexCategory.mk 1).len = (SimplexCategory.mk 2).len :=
    SimplexCategory.len_eq_of_isIso φ
  exact absurd hlen (by decide)
