import OMAStatements.S_mo_352207
import Mathlib

open CategoryTheory Limits HomologicalComplex MonoidalCategory

namespace OMA.S_mo_352207_Aux

universe u

private lemma flat_iff_preservesHomology {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    Module.Flat R M ↔ (tensorLeft M).PreservesHomology := by
  constructor
  · intro hF
    have hmap : ∀ (S : ShortComplex (ModuleCat.{u} R)), S.Exact → (S.map (tensorLeft M)).Exact :=
      (Module.Flat.iff_lTensor_preserves_shortComplex_exact M).mp hF
    exact Functor.preservesHomology_of_map_exact (tensorLeft M) fun S hS => hmap S hS
  · intro _
    rw [Module.Flat.iff_lTensor_preserves_shortComplex_exact]
    intro S hS
    exact hS.map (tensorLeft M)

private lemma tensorRight_preservesHomology {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    [Module.Flat R M] : (tensorRight M).PreservesHomology := by
  have hmap : ∀ (S : ShortComplex (ModuleCat.{u} R)), S.Exact → (S.map (tensorRight M)).Exact :=
    (Module.Flat.iff_rTensor_preserves_shortComplex_exact M).mp inferInstance
  exact Functor.preservesHomology_of_map_exact (tensorRight M) fun S hS => hmap S hS

private lemma isZero_punit {R : Type u} [CommRing R] :
    IsZero (ModuleCat.of R PUnit) :=
  ModuleCat.isZero_of_subsingleton _

private lemma eqToHom_symm_apply {R : Type u} [CommRing R] {A B : ModuleCat.{u} R}
    (h : A = B) (x : A) : (eqToHom h.symm) ((eqToHom h) x) = x := by
  subst h; simp

private lemma eqToHom_apply_symm {R : Type u} [CommRing R] {A B : ModuleCat.{u} R}
    (h : A = B) (y : B) : (eqToHom h) ((eqToHom h.symm) y) = y := by
  subst h; simp

private lemma quasiIsoAt_of_exactAt {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (φ : K ⟶ L) (i : ℤ)
    (hK : K.ExactAt i) (hL : L.ExactAt i) : QuasiIsoAt φ i := by
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hzK : IsZero (K.homology i) := (HomologicalComplex.exactAt_iff_isZero_homology K i).mp hK
  have hzL : IsZero (L.homology i) := (HomologicalComplex.exactAt_iff_isZero_homology L i).mp hL
  exact ⟨⟨0, hzK.eq_of_src _ _, hzL.eq_of_src _ _⟩⟩

private def twoTermCpx {R : Type u} [CommRing R]
    {A B : ModuleCat.{u} R} (g : A ⟶ B) : CochainComplex (ModuleCat.{u} R) ℤ where
  X i := if i = 0 then A else if i = 1 then B else ModuleCat.of R PUnit
  d i j :=
    if h : i = 0 ∧ j = 1 then
      eqToHom (by simp [h.1]) ≫ g ≫ eqToHom (by simp [h.2])
    else 0
  shape i j hij := by
    change i + 1 ≠ j at hij
    have h : ¬ (i = 0 ∧ j = 1) := by omega
    simp [h]
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    by_cases h0 : i = 0 ∧ j = 1
    · simp [h0]
    · simp [h0]

private def singleOneCpx {R : Type u} [CommRing R]
    (C : ModuleCat.{u} R) : CochainComplex (ModuleCat.{u} R) ℤ where
  X i := if i = 1 then C else ModuleCat.of R PUnit
  d _ _ := 0

private lemma quasiIso_implies_flat {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    (hQ : ∀ {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L),
      QuasiIso f →
        QuasiIso (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :
    Module.Flat R M := by
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  let g : I →ₗ[R] R := I.subtype
  have hg : Function.Injective g := Subtype.val_injective
  let a : ModuleCat.{u} R := ModuleCat.of R I
  let b : ModuleCat.{u} R := ModuleCat.of R R
  let c : ModuleCat.{u} R := ModuleCat.of R (R ⧸ I)
  let q : b ⟶ c := ModuleCat.ofHom (Submodule.mkQ I)
  let gm : a ⟶ b := ModuleCat.ofHom g
  let K := twoTermCpx gm
  let L := singleOneCpx c
  have hgq : gm ≫ q = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Submodule.Quotient.mk (x : R) = 0
    exact (Submodule.Quotient.mk_eq_zero I).mpr x.2
  have hK0 : K.X 0 = a := by simp [K, twoTermCpx]
  have hK1 : K.X 1 = b := by simp [K, twoTermCpx]
  have hL1 : L.X 1 = c := by simp [L, singleOneCpx]
  have hKd01 : K.d 0 1 = eqToHom hK0 ≫ gm ≫ eqToHom hK1.symm := by
    dsimp only [K, twoTermCpx]
    rw [dif_pos ⟨rfl, rfl⟩]
  let φ : K ⟶ L :=
    { f := fun i =>
        if h : i = 1 then
          eqToHom (by rw [h, hK1]) ≫ q ≫ eqToHom (by rw [h, hL1])
        else 0
      comm' := fun i j hij => by
        change i + 1 = j at hij
        by_cases h0 : i = 0 ∧ j = 1
        · obtain ⟨rfl, rfl⟩ := h0
          rw [dif_pos rfl, dif_neg (by decide : ¬ (0 : ℤ) = 1), hKd01]
          change 0 ≫ L.d 0 1 =
            (eqToHom hK0 ≫ gm ≫ eqToHom hK1.symm) ≫ (eqToHom hK1 ≫ q ≫ eqToHom hL1.symm)
          rw [zero_comp]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc gm q _, hgq, zero_comp, comp_zero]
        · by_cases h1 : j = 1
          · subst h1
            have hi : i ≠ 0 := by omega
            have hKd : K.d i 1 = 0 := by
              dsimp only [K, twoTermCpx]
              rw [dif_neg (by omega)]
              rfl
            have hLd : L.d i 1 = 0 := rfl
            rw [hKd, hLd, comp_zero, zero_comp]
          · have hLd : L.d i j = 0 := rfl
            rw [dif_neg h1, hLd, comp_zero, comp_zero] }
  have hφ : QuasiIso φ := by
    rw [quasiIso_iff]
    intro i
    by_cases h0 : i = 0
    · subst h0
      apply quasiIsoAt_of_exactAt φ 0
      · exact (HomologicalComplex.exactAt_iff' K (-1) 0 1 (by simp) (by simp)).mpr (by
          rw [ShortComplex.moduleCat_exact_iff]
          intro x hx
          change K.X 0 at x
          refine ⟨0, ?_⟩
          have hdx : (K.d 0 1) x = 0 := hx
          rw [hKd01] at hdx
          have hgx : gm ((eqToHom hK0) x) = 0 := by
            have := congrArg (eqToHom hK1) hdx
            rw [map_zero] at this
            change (eqToHom hK1) ((eqToHom hK1.symm) (gm ((eqToHom hK0) x))) = 0 at this
            rwa [eqToHom_apply_symm] at this
          have hzero : (eqToHom hK0) x = 0 := hg hgx
          have hx0 : x = 0 := by
            have := congrArg (eqToHom hK0.symm) hzero
            rw [map_zero] at this
            exact (eqToHom_symm_apply hK0 x).symm.trans this
          change (K.d (-1) 0) 0 = x
          rw [map_zero, hx0])
      · exact (HomologicalComplex.exactAt_iff' L (-1) 0 1 (by simp) (by simp)).mpr
          (ShortComplex.exact_of_isZero_X₂ _ (by
            change IsZero (L.X 0)
            simpa [L, singleOneCpx] using (isZero_punit (R := R))))
    · by_cases h1 : i = 1
      · subst h1
        rw [quasiIsoAt_iff' φ 0 1 2 (by simp) (by simp)]
        let S₁ := K.sc' 0 1 2
        let S₂ := L.sc' 0 1 2
        let ψ : S₁ ⟶ S₂ := (shortComplexFunctor' _ _ 0 1 2).map φ
        have hg₁ : S₁.g = 0 := by
          change K.d 1 2 = 0
          dsimp only [K, twoTermCpx]
          rw [dif_neg (by decide)]
          rfl
        have hf₂ : S₂.f = 0 := rfl
        have hg₂ : S₂.g = 0 := rfl
        change ShortComplex.QuasiIso ψ
        rw [ShortComplex.quasiIso_iff_isIso_descOpcycles ψ hg₁ hf₂ hg₂]
        have hp_app : ∀ x : K.X 1,
            (S₁.descOpcycles ψ.τ₂ (by rw [← ψ.comm₁₂, hf₂, comp_zero])) (S₁.pOpcycles x) =
              (φ.f 1) x := fun x =>
          congrArg (fun f : S₁.X₂ ⟶ S₂.X₂ => f x)
            (S₁.p_descOpcycles ψ.τ₂ (by rw [← ψ.comm₁₂, hf₂, comp_zero]))
        have hφ1_app : ∀ x : K.X 1, (φ.f 1) x = (eqToHom hL1.symm) (q ((eqToHom hK1) x)) := by
          intro x
          change ((if h : (1 : ℤ) = 1 then eqToHom (by rw [h, hK1]) ≫ q ≫ eqToHom (by rw [h, hL1]) else 0)) x = _
          rw [dif_pos rfl]
          rfl
        have hlift_surj :
            Function.Surjective (S₁.descOpcycles ψ.τ₂ (by rw [← ψ.comm₁₂, hf₂, comp_zero])) := by
          intro y
          change L.X 1 at y
          obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective I ((eqToHom hL1) y)
          refine ⟨S₁.pOpcycles ((eqToHom hK1.symm) r), ?_⟩
          have := hp_app ((eqToHom hK1.symm) r)
          rw [this, hφ1_app, eqToHom_apply_symm]
          have hqr : q r = (eqToHom hL1) y := hr
          rw [hqr]
          exact eqToHom_symm_apply hL1 y
        have hlift_inj :
            Function.Injective (S₁.descOpcycles ψ.τ₂ (by rw [← ψ.comm₁₂, hf₂, comp_zero])) := by
          rw [injective_iff_map_eq_zero]
          intro z hz
          obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective S₁.pOpcycles).mp inferInstance z
          change K.X 1 at x
          have hpx : (S₁.descOpcycles ψ.τ₂ (by rw [← ψ.comm₁₂, hf₂, comp_zero])) (S₁.pOpcycles x) =
              (φ.f 1) x := hp_app x
          rw [hpx, hφ1_app] at hz
          have hqx : q ((eqToHom hK1) x) = 0 := by
            have := congrArg (eqToHom hL1) hz
            exact (eqToHom_apply_symm hL1 (q ((eqToHom hK1) x))).symm.trans
              (this.trans ((eqToHom hL1).hom.map_zero))
          have hmem : ((eqToHom hK1) x : R) ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hqx
          refine (ShortComplex.moduleCat_pOpcycles_eq_zero_iff S₁ x).mpr ?_
          refine ⟨(eqToHom hK0.symm) ⟨(eqToHom hK1) x, hmem⟩, ?_⟩
          change (K.d 0 1) ((eqToHom hK0.symm) ⟨(eqToHom hK1) x, hmem⟩) = x
          rw [hKd01]
          change (eqToHom hK1.symm) (gm ((eqToHom hK0) ((eqToHom hK0.symm) ⟨(eqToHom hK1) x, hmem⟩))) = x
          rw [eqToHom_apply_symm]
          change (eqToHom hK1.symm) ((eqToHom hK1) x) = x
          exact eqToHom_symm_apply hK1 x
        exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hlift_inj, hlift_surj⟩
      · apply quasiIsoAt_of_exactAt φ i
        · exact (HomologicalComplex.exactAt_iff' K (i - 1) i (i + 1) (by simp) (by simp)).mpr
            (ShortComplex.exact_of_isZero_X₂ _ (by
              change IsZero (K.X i)
              simpa [K, twoTermCpx, h0, h1] using (isZero_punit (R := R))))
        · exact (HomologicalComplex.exactAt_iff' L (i - 1) i (i + 1) (by simp) (by simp)).mpr
            (ShortComplex.exact_of_isZero_X₂ _ (by
              change IsZero (L.X i)
              simpa [L, singleOneCpx, h1] using (isZero_punit (R := R))))
  let φM := ((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).map φ
  have hMφ : QuasiIso φM := hQ φ hφ
  have hM0 : QuasiIsoAt φM 0 := hMφ.quasiIsoAt 0
  have hML0 : (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).obj L).ExactAt 0 := by
    rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp)]
    exact ShortComplex.exact_of_isZero_X₂ _ (by
      change IsZero ((tensorLeft M).obj (L.X 0))
      exact Functor.map_isZero (tensorLeft M) (by
        simpa [L, singleOneCpx] using (isZero_punit (R := R))))
  have hMK0 : (((tensorLeft M).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).ExactAt 0 := by
    haveI : IsIso (homologyMap φM 0) := (quasiIsoAt_iff_isIso_homologyMap φM 0).mp hM0
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ 0).mpr
      (IsZero.of_iso ((HomologicalComplex.exactAt_iff_isZero_homology _ 0).mp hML0)
        (asIso (homologyMap φM 0)))
  rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp)] at hMK0
  rw [ShortComplex.moduleCat_exact_iff] at hMK0
  rw [injective_iff_map_eq_zero]
  intro x hx
  let e0 : (tensorLeft M).obj a ≅ (tensorLeft M).obj (K.X 0) :=
    (tensorLeft M).mapIso (eqToIso hK0.symm)
  let e1 : (tensorLeft M).obj (K.X 1) ≅ (tensorLeft M).obj b :=
    (tensorLeft M).mapIso (eqToIso hK1)
  have hd_eq : (tensorLeft M).map (K.d 0 1) = e0.inv ≫ (tensorLeft M).map gm ≫ e1.inv := by
    rw [hKd01, Functor.map_comp, Functor.map_comp]
    rfl
  have hx' : (tensorLeft M).map (K.d 0 1) (e0.hom x) = 0 := by
    rw [hd_eq]
    have hgm_x : (tensorLeft M).map gm x = 0 := hx
    change e1.inv ((tensorLeft M).map gm (e0.inv (e0.hom x))) = 0
    have he : e0.inv (e0.hom x) = x := by simp
    rw [he, hgm_x, map_zero]
  obtain ⟨y, hy⟩ := hMK0 (e0.hom x) hx'
  have hy0 : (tensorLeft M).map (K.d (-1) 0) y = 0 := by
    have : K.d (-1) 0 = 0 := by
      dsimp only [K, twoTermCpx]
      rw [dif_neg (by decide)]
      rfl
    rw [this, Functor.map_zero]
    rfl
  have he0 : e0.hom x = 0 := hy.symm.trans hy0
  have := congrArg e0.inv he0
  simpa using this

private lemma twoComplex_exact (n : ℤ) :
    OMA.S_mo_352207.twoComplex.ExactAt n := by
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  let x4 : ZMod 4 := x
  have hdx : (OMA.S_mo_352207.twoComplex.d n (n + 1)) x4 = 0 := hx
  have hmul : (2 : ZMod 4) * x4 = 0 := by
    change ((if n + 1 = n + 1 then ModuleCat.ofHom (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4))
      else 0) : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ ModuleCat.of (ZMod 4) (ZMod 4)) x4 = 0 at hdx
    rw [if_pos rfl] at hdx
    exact hdx
  have hmem : ∀ y : ZMod 4, (2 : ZMod 4) * y = 0 → ∃ z : ZMod 4, (2 : ZMod 4) * z = y := by
    decide
  obtain ⟨z, hz⟩ := hmem x4 hmul
  refine ⟨z, ?_⟩
  change ((if n - 1 + 1 = n then ModuleCat.ofHom (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4))
    else 0) : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ ModuleCat.of (ZMod 4) (ZMod 4)) z = x4
  rw [if_pos (by omega)]
  exact hz

private lemma twoComplex_zero_quasiIso :
    QuasiIso (0 : OMA.S_mo_352207.zeroComplex ⟶ OMA.S_mo_352207.twoComplex) := by
  rw [quasiIso_iff]
  intro n
  apply quasiIsoAt_of_exactAt _ n
  · exact (HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)).mpr
      (ShortComplex.exact_of_isZero_X₂ _ (by
        change IsZero (ModuleCat.of (ZMod 4) PUnit)
        exact isZero_punit))
  · exact twoComplex_exact n

private lemma twoComplex_tensor_not_quasiIso :
    ¬ QuasiIso (((tensorRight OMA.S_mo_352207.mod2Module).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
        (0 : OMA.S_mo_352207.zeroComplex ⟶ OMA.S_mo_352207.twoComplex)) := by
  intro hQ
  let fM := ((tensorRight OMA.S_mo_352207.mod2Module).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (0 : OMA.S_mo_352207.zeroComplex ⟶ OMA.S_mo_352207.twoComplex)
  have h0 : QuasiIsoAt fM 0 := hQ.quasiIsoAt 0
  have hZ : (((tensorRight OMA.S_mo_352207.mod2Module).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj OMA.S_mo_352207.zeroComplex).ExactAt 0 :=
    (HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp)).mpr
      (ShortComplex.exact_of_isZero_X₂ _ (by
        change IsZero ((tensorRight OMA.S_mo_352207.mod2Module).obj (ModuleCat.of (ZMod 4) PUnit))
        exact Functor.map_isZero _ isZero_punit))
  have hE : (((tensorRight OMA.S_mo_352207.mod2Module).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj OMA.S_mo_352207.twoComplex).ExactAt 0 := by
    haveI : IsIso (homologyMap fM 0) := (quasiIsoAt_iff_isIso_homologyMap fM 0).mp h0
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ 0).mpr
      (IsZero.of_iso ((HomologicalComplex.exactAt_iff_isZero_homology _ 0).mp hZ)
        (asIso (homologyMap fM 0)).symm)
  rw [HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp)] at hE
  rw [ShortComplex.moduleCat_exact_iff] at hE
  letI : Module (ZMod 4) (ZMod 2) :=
    Module.compHom (ZMod 2) (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
  let x : TensorProduct (ZMod 4) (ZMod 4) (ZMod 2) := (1 : ZMod 4) ⊗ₜ[ZMod 4] (1 : ZMod 2)
  have hmul0 : ∀ (a : ZMod 4) (b : ZMod 2),
      ((2 : ZMod 4) * a) ⊗ₜ[ZMod 4] b = (0 : TensorProduct (ZMod 4) (ZMod 4) (ZMod 2)) := by
    intro a b
    have hsm : (2 : ZMod 4) * a = (2 : ZMod 4) • a := rfl
    rw [hsm, TensorProduct.smul_tmul]
    have hb0 : (2 : ZMod 4) • b = 0 := by
      change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2) * b = 0
      have : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 := by decide
      rw [this, zero_mul]
    rw [hb0, TensorProduct.tmul_zero]
  have hd_zero : ∀ z : TensorProduct (ZMod 4) (ZMod 4) (ZMod 2),
      LinearMap.rTensor (ZMod 2) (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)) z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa using hmul0 a b
    | add u v hu hv => simp [map_add, hu, hv]
  have hx_ker : (((tensorRight OMA.S_mo_352207.mod2Module).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj OMA.S_mo_352207.twoComplex |>.d 0 1) x = 0 :=
    hd_zero x
  obtain ⟨y, hy⟩ := hE x hx_ker
  have hy0 : (((tensorRight OMA.S_mo_352207.mod2Module).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj OMA.S_mo_352207.twoComplex |>.d (-1) 0) y = 0 :=
    hd_zero y
  have hx0 : x = 0 := hy.symm.trans hy0
  have hne : TensorProduct.lid (ZMod 4) (ZMod 2) x ≠ 0 := by
    simp [x]
  exact hne (by rw [hx0, map_zero])

end OMA.S_mo_352207_Aux

theorem OMA.solution : type_of% @OMA.S_mo_352207.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ M
    refine ⟨OMA.S_mo_352207_Aux.flat_iff_preservesHomology M, ?_⟩
    constructor
    · intro hF K L f hf
      haveI : (tensorLeft M).PreservesHomology :=
        (OMA.S_mo_352207_Aux.flat_iff_preservesHomology M).mp hF
      haveI : QuasiIso f := hf
      exact inferInstance
    · exact OMA.S_mo_352207_Aux.quasiIso_implies_flat M
  · intro K _ M
    have hF : Module.Flat K M := inferInstance
    haveI : (tensorLeft M).PreservesHomology :=
      (OMA.S_mo_352207_Aux.flat_iff_preservesHomology M).mp hF
    haveI : (tensorRight M).PreservesHomology :=
      OMA.S_mo_352207_Aux.tensorRight_preservesHomology M
    refine ⟨hF, fun f hf => by haveI : QuasiIso f := hf; exact inferInstance, fun C hC n => ?_⟩
    have hSC := (HomologicalComplex.exactAt_iff' C (n - 1) n (n + 1) (by simp) (by simp)).mp (hC n)
    exact (HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)).mpr
      (hSC.map (tensorRight M))
  · refine ⟨fun _ => ?_, OMA.S_mo_352207_Aux.twoComplex_zero_quasiIso,
      OMA.S_mo_352207_Aux.twoComplex_tensor_not_quasiIso⟩
    change Module.Flat (ZMod 4) (ZMod 4)
    infer_instance
