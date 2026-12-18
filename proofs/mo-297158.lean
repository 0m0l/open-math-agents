import OMAStatements.S_mo_297158
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_297158.main := by
  intro X
  constructor
  · intro hX I _ R g hg
    let e := X.isoSpec
    let f : ∀ i, Γ(X, ⊤) ⟶ R.obj i := fun i => Spec.preimage (g i ≫ e.hom)
    have hf : ∀ i, Spec.map (f i) = g i ≫ e.hom := fun i => Spec.map_preimage _
    have hcompat : ∀ (i j : I) (φ : i ⟶ j), f i ≫ R.map φ = f j := by
      intro i j φ
      apply Spec.map_injective
      rw [Spec.map_comp, hf i, hf j, ← Category.assoc, hg]
    let c : Cone R := ⟨Γ(X, ⊤), { app := f, naturality := fun i j φ => by simp [hcompat] }⟩
    let ℓ := limit.lift R c
    refine ⟨Spec.map ℓ ≫ e.inv, fun i => ?_, fun h' hh' => ?_⟩
    · rw [← Category.assoc, ← Spec.map_comp, limit.lift_π]
      show Spec.map (f i) ≫ e.inv = g i
      rw [hf, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · have key : Spec.preimage (h' ≫ e.hom) = ℓ := by
        apply limit.hom_ext
        intro i
        rw [limit.lift_π]
        apply Spec.map_injective
        show _ = Spec.map (f i)
        rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, hh' i, hf]
      calc h' = (h' ≫ e.hom) ≫ e.inv := by simp
        _ = Spec.map ℓ ≫ e.inv := by rw [← key, Spec.map_preimage]
  · intro H
    let R : (X.AffineZariskiSite)ᵒᵖ ⥤ CommRingCat :=
      (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf
    let g : ∀ i : (X.AffineZariskiSite)ᵒᵖ, Spec (R.obj i) ⟶ X := fun i => i.unop.2.fromSpec
    have hg : ∀ (i j : (X.AffineZariskiSite)ᵒᵖ) (φ : i ⟶ j), Spec.map (R.map φ) ≫ g i = g j := by
      intro i j φ
      exact (Scheme.AffineZariskiSite.cocone X).w φ.unop
    obtain ⟨h, hh, -⟩ := H (X.AffineZariskiSite)ᵒᵖ R g hg
    let L := limit R
    have nat : ∀ (U V : X.AffineZariskiSite) (f : U ⟶ V),
        (Scheme.AffineZariskiSite.toOpensFunctor X ⋙ X.presheaf.rightOp ⋙ Scheme.Spec).map f ≫
          Spec.map (limit.π R (op V)) = Spec.map (limit.π R (op U)) ≫ 𝟙 (Spec L) := by
      intro U V f
      rw [Category.comp_id]
      show Spec.map (R.map f.op) ≫ _ = _
      rw [← Spec.map_comp, limit.w]
    let cc : Cocone (Scheme.AffineZariskiSite.toOpensFunctor X ⋙ X.presheaf.rightOp ⋙ Scheme.Spec) :=
      ⟨Spec L, ⟨fun U => Spec.map (limit.π R (op U)), nat⟩⟩
    let ψ : X ⟶ Spec L := (Scheme.AffineZariskiSite.isColimitCocone X).desc cc
    have hψ : ∀ U : X.AffineZariskiSite, U.2.fromSpec ≫ ψ = Spec.map (limit.π R (op U)) :=
      fun U => (Scheme.AffineZariskiSite.isColimitCocone X).fac cc U
    have h1 : ψ ≫ h = 𝟙 X := by
      apply (Scheme.AffineZariskiSite.isColimitCocone X).hom_ext
      intro U
      show U.2.fromSpec ≫ ψ ≫ h = U.2.fromSpec ≫ 𝟙 X
      rw [← Category.assoc, hψ, Category.comp_id]
      exact hh (op U)
    have h2 : h ≫ ψ = 𝟙 (Spec L) := by
      rw [← Spec.map_preimage (h ≫ ψ), ← Spec.map_id]
      congr 1
      apply limit.hom_ext
      intro i
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Category.id_comp, ← Category.assoc, hh i]
      exact hψ i.unop
    haveI : IsIso ψ := ⟨⟨h, h1, h2⟩⟩
    exact IsAffine.of_isIso ψ
