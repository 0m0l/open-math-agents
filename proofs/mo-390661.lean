import OMAStatements.S_mo_390661
import Mathlib
-- Credit: @pankajarm

namespace OMA.X286w1b
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits

theorem kdimLe (T : Type*) [TopologicalSpace T] [QuasiSober T]
    (H : ∀ a b : T, a ⤳ b → a = b) : topologicalKrullDim T ≤ 0 := by
  refine Order.krullDim_nonpos_iff_forall_isMax.mpr fun Z Y h ↦ ?_
  obtain ⟨z, hz⟩ := Z.isIrreducible'.nonempty
  have hY : IsGenericPoint Y.isIrreducible'.genericPoint (Y : Set T) := by
    have := Y.isIrreducible'.isGenericPoint_genericPoint_closure
    rwa [Y.isClosed'.closure_eq] at this
  intro x hx
  have h1 := (isGenericPoint_iff_specializes.mp hY z).mpr (h hz)
  have h2 := (isGenericPoint_iff_specializes.mp hY x).mpr hx
  have e1 := H _ _ h1
  have e2 := H _ _ h2
  show x ∈ Z
  rw [← e2, e1]; exact hz

theorem fibNoeth {X Y : Scheme} (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Y) :
    IsLocallyNoetherian (f.fiber y) := by
  have := (LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f (Y.fromSpecResidueField y)))
  exact this

theorem gDiscrete {X : Scheme.{0}}
    (Hs : ∀ x y : X, X.toSpecΓ x = X.toSpecΓ y → x ⤳ y → x = y)
    [LocallyOfFiniteType X.toSpecΓ] (p : Spec Γ(X, ⊤)) :
    _root_.IsDiscrete (X.toSpecΓ ⁻¹' {p}) := by
  rw [isDiscrete_iff_discreteTopology]
  let g := X.toSpecΓ
  have : IsLocallyNoetherian (g.fiber p) := fibNoeth g p
  have hk : topologicalKrullDim (g.fiber p) ≤ 0 := by
    apply kdimLe
    intro a b hab
    have hab' := hab.map (g.fiberι p).continuous
    have ha : g (g.fiberι p a) = p := by
      have := (g.fiberHomeo p a).2
      simpa [Scheme.Hom.fiberHomeo_apply] using this
    have hb : g (g.fiberι p b) = p := by
      have := (g.fiberHomeo p b).2
      simpa [Scheme.Hom.fiberHomeo_apply] using this
    exact (g.fiberι p).isEmbedding.injective (Hs _ _ (ha.trans hb.symm) hab')
  have : IsLocallyArtinian (g.fiber p) := .of_topologicalKrullDim_le_zero hk
  exact (g.fiberHomeo p).discreteTopology

end OMA.X286w1b

open OMA.X286w1b AlgebraicGeometry CategoryTheory TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_390661.main := by
  intro X S f _ _ _ _
  constructor
  · intro H
    let g := X.toSpecΓ
    let h : Spec Γ(X, ⊤) ⟶ S := Spec.map f.appTop ≫ inv S.toSpecΓ
    have hfac : f = g ≫ h := by
      simp only [g, h, ← Scheme.toSpecΓ_naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
    have i1 : LocallyOfFiniteType (g ≫ h) := hfac ▸ inferInstance
    have i2 : IsSeparated (g ≫ h) := hfac ▸ inferInstance
    have i3 : QuasiCompact (g ≫ h) := hfac ▸ inferInstance
    have j1 : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g h
    have j2 : IsSeparated g := IsSeparated.of_comp g h
    have j3 : QuasiCompact g := QuasiCompact.of_comp g h
    have Hs : ∀ x y : X, X.toSpecΓ x = X.toSpecΓ y → x ⤳ y → x = y := by
      intro x y hg hxy
      by_contra hne
      have hf : f x = f y := by
        rw [hfac, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        exact congrArg h hg
      obtain ⟨r, hx, hy⟩ := H x y hf hxy hne
      rw [← Scheme.toSpecΓ_preimage_basicOpen] at hx hy
      apply hy
      change X.toSpecΓ y ∈ PrimeSpectrum.basicOpen r
      rw [← hg]
      exact hx
    have j4 : LocallyQuasiFinite g :=
      locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr (gDiscrete Hs)
    have : IsAffine g.normalization := isAffine_of_isAffineHom g.fromNormalization
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    have : X.IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion g.toNormalization
    exact Scheme.IsQuasiAffine.isBasis_basicOpen X
  · intro hB x y _ hxy hne
    have hn : ¬ y ⤳ x := fun h => hne (hxy.antisymm h).eq
    rw [specializes_iff_forall_open] at hn
    push Not at hn
    obtain ⟨s, hs, hxs, hys⟩ := hn
    obtain ⟨_, ⟨r, hr, rfl⟩, hxr, hle⟩ :=
      Opens.isBasis_iff_nbhd.mp hB (show x ∈ (⟨s, hs⟩ : X.Opens) from hxs)
    exact ⟨r, hxr, fun h => hys (hle h)⟩
