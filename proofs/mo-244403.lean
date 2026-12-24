import OMAStatements.S_mo_244403
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_244403.Aux
open CategoryTheory CategoryTheory.PreGaloisCategory

theorem galois_of_iso {C : Type*} [Category C] [GaloisCategory C] {A X : C} [IsGalois A]
    [IsConnected X] (e : A ≅ X) : IsGalois X := by
  let F := GaloisCategory.getFiberFunctor C
  rw [isGalois_iff_pretransitive F]
  constructor
  intro a b
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Aut A) (F.map e.inv a) (F.map e.inv b)
  refine ⟨e.symm ≪≫ σ ≪≫ e, ?_⟩
  change F.map (e.inv ≫ σ.hom ≫ e.hom) a = b
  change F.map σ.hom (F.map e.inv a) = F.map e.inv b at hσ
  rw [F.map_comp, F.map_comp]
  simp only [FintypeCat.comp_apply]
  rw [hσ]
  change (F.map e.inv ≫ F.map e.hom) b = b
  rw [← F.map_comp, e.inv_hom_id, F.map_id]
  rfl

theorem key {C : Type*} [Category C] [GaloisCategory C] (X : C) [IsConnected X] :
    let closed := ∀ (Y : C) [IsConnected Y] (f : Y ⟶ X) [Epi f],
      ∃ s : X ⟶ Y, s ≫ f = 𝟙 X
    (closed ↔ ∀ (A : C) [IsGalois A] (f : A ⟶ X), IsIso f) ∧
      (closed → IsGalois X) := by
  intro closed
  let F := GaloisCategory.getFiberFunctor C
  have h1 : closed → ∀ (A : C) [IsGalois A] (f : A ⟶ X), IsIso f := by
    intro hc A _ f
    have : Epi f := epi_of_nonempty_of_isConnected F f
    obtain ⟨s, hs⟩ := hc A f
    have : Mono s := mono_of_mono_fac hs
    have : IsIso s := IsConnected.noTrivialComponent X s IsConnected.notInitial
    have : f = inv s := by
      rw [← Category.id_comp f, ← IsIso.inv_hom_id s, Category.assoc, hs, Category.comp_id]
    rw [this]; infer_instance
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · intro h Y _ f _
    obtain ⟨A, g, hA⟩ := exists_hom_from_galois_of_connected F Y
    have : IsIso (g ≫ f) := h A (g ≫ f)
    exact ⟨inv (g ≫ f) ≫ g, by simp⟩
  · intro hc
    obtain ⟨A, g, hA⟩ := exists_hom_from_galois_of_connected F X
    have : IsIso g := h1 hc A g
    exact galois_of_iso (asIso g)

end OMA.S_mo_244403.Aux

theorem OMA.solution : type_of% @OMA.S_mo_244403.main := by
  intro C _ _ X _
  exact OMA.S_mo_244403.Aux.key X
