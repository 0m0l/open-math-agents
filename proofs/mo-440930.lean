import OMAStatements.S_mo_440930
import Mathlib

namespace OMA.P_mo_440930

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable def negIso {C D : Type*} [Category C] [Category D] [Preadditive D] (F : C ⥤ D) :
    F ≅ F :=
  NatIso.ofComponents (fun X => ⟨-𝟙 _, -𝟙 _, by simp, by simp⟩) (by intros; simp)

lemma isZero_of_eq_neg {X Y : ModuleCat.{0} ℚ} (f : X ⟶ Y) [IsIso f] (h : f = -f) : IsZero Y := by
  have h2 : (2 : ℚ) • f = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel f
  have hf : f = 0 := by
    have := congrArg (fun g => (1 / 2 : ℚ) • g) h2
    simpa [smul_smul] using this
  subst hf
  rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : X ⟶ Y), comp_zero]

lemma unit_not_zero : ¬ IsZero (𝟙_ (ModuleCat.{0} ℚ)) := by
  intro h
  rw [ModuleCat.isZero_iff_subsingleton] at h
  haveI : Subsingleton ℚ := h
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

end OMA.P_mo_440930

open CategoryTheory CategoryTheory.Limits MonoidalCategory OMA.P_mo_440930 in
theorem OMA.solution : type_of% @OMA.S_mo_440930.main := by
  refine ⟨ModuleCat.{0} ℚ, inferInstance, inferInstance, ⟨inferInstance⟩, ⟨inferInstance⟩,
    ⟨inferInstance⟩, ⟨inferInstance⟩, ?_⟩
  refine ⟨associatorNatIso _ ≪≫ negIso _, leftUnitorNatIso _, 𝟙_ _, 𝟙_ _, ?_⟩
  intro h
  have e : (associatorNatIso (ModuleCat.{0} ℚ) ≪≫ negIso _).hom.app (𝟙_ _, 𝟙_ _, 𝟙_ _) ≫
      (𝟙_ (ModuleCat.{0} ℚ) ◁ (leftUnitorNatIso (ModuleCat.{0} ℚ)).hom.app (𝟙_ _)) =
      -((ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ▷ 𝟙_ _) := by
    have h1 : (associatorNatIso (ModuleCat.{0} ℚ) ≪≫ negIso _).hom.app (𝟙_ _, 𝟙_ _, 𝟙_ _) =
        (α_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _) (𝟙_ _)).hom ≫ (-𝟙 _) := rfl
    have h2 : (leftUnitorNatIso (ModuleCat.{0} ℚ)).hom.app (𝟙_ _) = (λ_ (𝟙_ _)).hom := rfl
    rw [h1, h2, ← MonoidalCategory.triangle]
    simp
  rw [e] at h
  exact unit_not_zero (IsZero.of_iso (isZero_of_eq_neg _ h.symm) (λ_ (𝟙_ _)).symm)
