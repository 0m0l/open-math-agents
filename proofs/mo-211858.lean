import OMAStatements.S_mo_211858

namespace OMA.Acyclic211858

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open OMA.S_mo_211858

noncomputable section

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ

private lemma integers_not_injective : ¬ Injective Z := by
  intro h
  letI : Injective Z := h
  let f : Z ⟶ Z := ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  letI : Mono f := (ModuleCat.mono_iff_injective f).2 (by
    intro a b hab
    change (2 : ℤ) * a = (2 : ℤ) * b at hab
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hab)
  let g := Injective.factorThru (𝟙 Z) f
  have he : f ≫ g = 𝟙 Z := Injective.comp_factorThru _ _
  have h₁ : g (2 : ℤ) = 1 := by
    have hx := ConcreteCategory.congr_hom he (1 : ℤ)
    change g (2 * 1) = 1 at hx
    simpa using hx
  have h₂ : g (2 : ℤ) = 2 * g (1 : ℤ) := by
    simpa using (g.hom.map_smul (2 : ℤ) (1 : ℤ))
  let k : ℤ := g (1 : ℤ)
  have hk : 2 * k = 1 := h₂.symm.trans h₁
  omega

private lemma identity_acyclic (A : C) (n : ℕ) :
    IsZero (((𝟭 C).rightDerived (n + 1)).obj A) := by
  let I : InjectiveResolution A := (HasInjectiveResolution.out (Z := A)).some
  let e := (Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℕ)).app I.cocomplex
  let e' := (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) (n + 1)).mapIso e
  have hh := (I.cocomplex_exactAt_succ n).isZero_homology
  exact IsZero.of_iso hh (I.isoRightDerivedObj (𝟭 C) (n + 1) ≪≫ e')

private def oneTerm : AcyclicResolution (𝟭 C) Z where
  complex := (CochainComplex.single₀ C).obj Z
  ι := 𝟙 _
  exactness := inferInstance
  acyclic j k := identity_acyclic _ k

private lemma split_augmentation (I : InjectiveResolution Z)
    (H : HomotopyEquiv (Augmented oneTerm.ι) (Augmented I.ι)) : Injective Z := by
  let a : Z ⟶ I.cocomplex.X 0 := I.ι.f 0
  let q : Z ⟶ Z := H.inv.f 0
  let q₁ : I.cocomplex.X 0 ⟶ Z := H.inv.f 1
  let p : Z ⟶ Z := H.hom.f 0
  let k : I.cocomplex.X 0 ⟶ Z := H.homotopyInvHomId.hom 1 0
  have hq : q = a ≫ q₁ := by
    have he : q ≫ 𝟙 Z = a ≫ q₁ := H.inv.comm 0 1
    simpa only [comp_id] using he
  have hhom := H.homotopyInvHomId.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 by rfl),
    prevD_eq_zero _ _ (by decide)] at hhom
  have hh : q ≫ p = a ≫ k + 0 + 𝟙 Z := hhom
  let r : Retract Z (I.cocomplex.X 0) :=
    ⟨a, q₁ ≫ p - k, by
      rw [Preadditive.comp_sub, ← assoc, ← hq, hh]
      abel⟩
  exact r.injective

end

end OMA.Acyclic211858

open CategoryTheory OMA.Acyclic211858 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211858.main) := by
  intro h
  obtain ⟨I, ⟨H⟩⟩ := h C C (𝟭 C) Z oneTerm
  exact integers_not_injective (split_augmentation I H)
