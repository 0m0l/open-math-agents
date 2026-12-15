import OMAStatements.S_mo_437618

open OMA.S_mo_437618
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology
open scoped TensorProduct

namespace OMA.P_mo_437618

universe u

lemma schemeHomOfYoneda_yoneda_map {P T : Scheme.{u}} (f : P ⟶ T) :
    schemeHomOfYoneda (yoneda.map f) = f := by
  simp [schemeHomOfYoneda]

lemma yoneda_map_schemeHomOfYoneda {P T : Scheme.{u}} (φ : yoneda.obj P ⟶ yoneda.obj T) :
    yoneda.map (schemeHomOfYoneda φ) = φ := by
  simp [schemeHomOfYoneda]

lemma exists_lift_of_epi {F : Scheme.{u}ᵒᵖ ⥤ Type u} {Y : Scheme.{u}}
    (π : yoneda.obj Y ⟶ F) [Epi π] {T : Scheme.{u}} (h : yoneda.obj T ⟶ F) :
    ∃ s : T ⟶ Y, yoneda.map s ≫ π = h := by
  have hSurj : Function.Surjective (π.app (op T)) := (epi_iff_surjective _).mp inferInstance
  obtain ⟨s, hs⟩ := hSurj (yonedaEquiv h)
  refine ⟨s, yonedaEquiv.injective ?_⟩
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  exact hs

lemma locallyQuasiFinite_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  constructor
  intro U hU V hV e
  have het : (f.appLE U V e).hom.Etale := f.etale_appLE hU hV e
  letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  have : Algebra.Etale Γ(Y, U) Γ(X, V) := het
  have : Algebra.FormallyUnramified Γ(Y, U) Γ(X, V) := inferInstance
  have : Algebra.FinitePresentation Γ(Y, U) Γ(X, V) := inferInstance
  have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := inferInstance
  have : Algebra.EssFiniteType Γ(Y, U) Γ(X, V) := inferInstance
  exact inferInstanceAs (Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

lemma etale_fst_of_pullback {F : Scheme.{u}ᵒᵖ ⥤ Type u}
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)]
    {Y : Scheme.{u}} (π : yoneda.obj Y ⟶ F)
    (hEtale : ∀ (T : Scheme.{u}) (h : yoneda.obj T ⟶ F) (P' : Scheme.{u})
      (e : yoneda.obj P' ≅ pullback π h),
      Etale (schemeHomOfYoneda (e.hom ≫ pullback.snd π h)))
    (R : Scheme.{u}) (e : yoneda.obj R ≅ pullback π π) :
    Etale (schemeHomOfYoneda (e.hom ≫ pullback.fst π π)) := by
  have h := hEtale Y π R (e ≪≫ pullbackSymmetry π π)
  have heq : schemeHomOfYoneda ((e ≪≫ pullbackSymmetry π π).hom ≫ pullback.snd π π) =
      schemeHomOfYoneda (e.hom ≫ pullback.fst π π) := by
    congr 1
    simp
  rwa [heq] at h

lemma p1_eq_genericPoint_of_p2_eq {Y R : Scheme.{u}} [IsIntegral Y]
    (p₁ p₂ : R ⟶ Y) [Etale p₁] [Etale p₂] {r : R}
    (hr : p₂.base r = genericPoint Y) : p₁.base r = genericPoint Y := by
  have hgen : GeneralizingMap p₁.base := Flat.generalizingMap p₁
  have hspec : genericPoint Y ⤳ p₁.base r := (genericPoint_spec Y).specializes trivial
  obtain ⟨r', hr'r, hr'1⟩ := hgen hspec
  have hspec2 : p₂.base r' ⤳ genericPoint Y := hr ▸ hr'r.map p₂.continuous
  have hr'2 : p₂.base r' = genericPoint Y := by
    have hgp : IsGenericPoint (p₂.base r') Set.univ :=
      Set.univ_subset_iff.mp ((genericPoint_spec Y).symm.subset.trans
        (closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hspec2))
          isClosed_closure))
    exact hgp.eq (genericPoint_spec Y)
  have : LocallyQuasiFinite p₂ := locallyQuasiFinite_of_etale p₂
  have hdisc : _root_.IsDiscrete (p₂ ⁻¹' {genericPoint Y}) := p₂.isDiscrete_preimage_singleton _
  have hmem1 : r' ∈ p₂ ⁻¹' {genericPoint Y} := hr'2
  have hmem2 : r ∈ p₂ ⁻¹' {genericPoint Y} := hr
  have hsub : (⟨r', hmem1⟩ : p₂ ⁻¹' {genericPoint Y}) ⤳ ⟨r, hmem2⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp hr'r
  have heq : (⟨r', hmem1⟩ : p₂ ⁻¹' {genericPoint Y}) = ⟨r, hmem2⟩ := by
    have : DiscreteTopology (p₂ ⁻¹' {genericPoint Y}) := hdisc.to_subtype
    exact specializes_iff_eq.mp hsub
  have hr'eq : r' = r := congrArg Subtype.val heq
  rw [← hr'eq, hr'1]

set_option maxHeartbeats 800000 in
lemma factor_through_fromSpecResidueField {Y Z : Scheme.{u}} [IsIntegral Y]
    (g : Z ⟶ Y) (hg : ∀ z : Z, g.base z = genericPoint Y) :
    ∃ g' : Z ⟶ Spec (Y.residueField (genericPoint Y)),
      g' ≫ Y.fromSpecResidueField (genericPoint Y) = g := by
  let η : Y := genericPoint Y
  obtain ⟨j, y₀, hy₀⟩ := Y.affineCover.exists_eq η
  let U : Scheme.{u} := Y.affineCover.X j
  let ιU : U ⟶ Y := Y.affineCover.f j
  have hrange : Set.range g.base ⊆ Set.range ιU.base := by
    rintro _ ⟨z, rfl⟩
    exact ⟨y₀, by rw [hy₀, hg z]⟩
  let gU : Z ⟶ U := IsOpenImmersion.lift ιU g hrange
  have hgU : gU ≫ ιU = g := IsOpenImmersion.lift_fac ιU g hrange
  have : Nonempty U := ⟨y₀⟩
  have : IsIntegral U := isIntegral_of_isOpenImmersion ιU
  have hηU : ιU.base (genericPoint U) = η := genericPoint_eq_of_isOpenImmersion ιU
  have hgU_base : ∀ z : Z, gU.base z = genericPoint U := by
    intro z
    apply ιU.injective
    rw [← Scheme.Hom.comp_apply, hgU, hg z, hηU]
  let B : CommRingCat.{u} := Γ(U, ⊤)
  let eU : U ≅ Spec B := U.isoSpec
  have : Nonempty (Spec B) := ⟨eU.hom.base y₀⟩
  have : IsIntegral (Spec B) := isIntegral_of_isOpenImmersion eU.inv
  have : IsDomain B := by
    have : IsDomain Γ(Spec B, ⊤) := inferInstance
    let eB := (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv
    have : Nontrivial B := eB.injective.nontrivial
    have : NoZeroDivisors B := ⟨fun {a b} hab ↦ by
      have h0 : eB.symm a * eB.symm b = 0 := by rw [← map_mul, hab, map_zero]
      rcases mul_eq_zero.mp h0 with ha | hb
      · left; exact eB.symm.injective (by simpa using ha)
      · right; exact eB.symm.injective (by simpa using hb)⟩
    exact NoZeroDivisors.to_isDomain B
  let gB : Z ⟶ Spec B := gU ≫ eU.hom
  let ηB : Spec B := (⊥ : PrimeSpectrum B)
  have hηB_eq : eU.hom.base (genericPoint U) = ηB := by
    dsimp only [ηB]
    rw [← genericPoint_eq_bot_of_affine B]
    exact genericPoint_eq_of_isOpenImmersion eU.hom
  have hgB_base : ∀ z : Z, gB.base z = ηB := by
    intro z
    change eU.hom.base (gU.base z) = ηB
    rw [hgU_base z, hηB_eq]
  let φ : B ⟶ Γ(Z, ⊤) := (Scheme.ΓSpecIso B).inv ≫ gB.appTop
  have hunit : ∀ b : B, b ≠ 0 → IsUnit (φ.hom b) := by
    intro b hb
    have hbasic : Z.basicOpen (φ.hom b) = ⊤ := by
      apply le_antisymm le_top
      intro z _
      have hmem : gB.base z ∈ PrimeSpectrum.basicOpen b := by
        rw [hgB_base z]
        exact hb
      have hpre := Scheme.preimage_basicOpen gB ((Scheme.ΓSpecIso B).inv.hom b)
      have hspec : ((Spec B).basicOpen ((Scheme.ΓSpecIso B).inv.hom b) : Set (Spec B)) =
          (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B)) :=
        congrArg SetLike.coe (basicOpen_eq_of_affine b)
      have hz : z ∈ gB ⁻¹ᵁ (Spec B).basicOpen ((Scheme.ΓSpecIso B).inv.hom b) := by
        change gB.base z ∈ ((Spec B).basicOpen ((Scheme.ΓSpecIso B).inv.hom b) : Set (Spec B))
        rw [hspec]
        exact hmem
      rw [hpre] at hz
      exact hz
    have hres : IsUnit (Z.presheaf.map (homOfLE (Z.basicOpen_le (φ.hom b))).op (φ.hom b)) :=
      Z.toRingedSpace.isUnit_res_basicOpen (φ.hom b)
    have hiso : IsIso (Z.presheaf.map (homOfLE (Z.basicOpen_le (φ.hom b))).op) := by
      have heq : homOfLE (Z.basicOpen_le (φ.hom b)) = eqToHom hbasic := rfl
      rw [heq, eqToHom_op, eqToHom_map]
      infer_instance
    exact (isUnit_map_iff
      (asIso (Z.presheaf.map (homOfLE (Z.basicOpen_le (φ.hom b))).op)).commRingCatIsoToRingEquiv
      (φ.hom b)).mp hres
  let stalkB : CommRingCat.{u} := (Spec B).presheaf.stalk ηB
  let toStalk : B ⟶ stalkB := StructureSheaf.toStalk B ηB
  let : Algebra B stalkB := toStalk.hom.toAlgebra
  have hloc : IsLocalization (ηB.asIdeal.primeCompl) stalkB :=
    StructureSheaf.IsLocalization.to_stalk B ηB
  have hloc_map : ∀ y : ηB.asIdeal.primeCompl, IsUnit (φ.hom y.1) := by
    intro y
    apply hunit y.1
    intro h0
    exact y.2 (by rw [h0]; exact Ideal.zero_mem _)
  let ψ_stalk : stalkB →+* Γ(Z, ⊤) := IsLocalization.lift (M := ηB.asIdeal.primeCompl) hloc_map
  have hψ_comp : toStalk ≫ CommRingCat.ofHom ψ_stalk = φ := by
    ext b
    change ψ_stalk (algebraMap B stalkB b) = φ.hom b
    exact IsLocalization.lift_eq hloc_map b
  have hfrac : IsFractionRing B stalkB := by
    change IsLocalization (nonZeroDivisors B) stalkB
    have hM : nonZeroDivisors B = ηB.asIdeal.primeCompl := by
      ext x
      simp [ηB, mem_nonZeroDivisors_iff_ne_zero]
    rw [hM]
    exact hloc
  have : IsIso ((Spec B).residue ηB) := by
    let : Field ((Spec B).presheaf.stalk ηB) := IsFractionRing.toField B
    have hsurj : Function.Surjective ((Spec B).residue ηB) :=
      (Spec B).residue_surjective ηB
    have hinj : Function.Injective ((Spec B).residue ηB) :=
      RingHom.injective ((Spec B).residue ηB).hom
    exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩
  let ψ_stalk_cat : (Spec B).presheaf.stalk ηB ⟶ Γ(Z, ⊤) := CommRingCat.ofHom ψ_stalk
  let ψ_res : (Spec B).residueField ηB ⟶ Γ(Z, ⊤) :=
    inv ((Spec B).residue ηB) ≫ ψ_stalk_cat
  let g_resB : Z ⟶ Spec ((Spec B).residueField ηB) :=
    Z.toSpecΓ ≫ Spec.map ψ_res
  have hg_resB : g_resB ≫ (Spec B).fromSpecResidueField ηB = gB := by
    have hcomp_ring : toStalk ≫ ((Spec B).residue ηB) ≫ ψ_res = φ := by
      dsimp [ψ_res]
      rw [IsIso.hom_inv_id_assoc]
      exact hψ_comp
    have hspec_eq : Spec.map ψ_res ≫ Spec.map ((Spec B).residue ηB) ≫ Spec.map toStalk =
        Spec.map φ := by
      rw [← Spec.map_comp, ← Spec.map_comp, Category.assoc, hcomp_ring]
    dsimp [g_resB]
    rw [Scheme.fromSpecResidueField, Spec.fromSpecStalk_eq', Category.assoc]
    change Z.toSpecΓ ≫ Spec.map ψ_res ≫ Spec.map ((Spec B).residue ηB) ≫ Spec.map toStalk = gB
    rw [hspec_eq]
    dsimp [φ]
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, ← SpecMap_ΓSpecIso_hom,
      ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  have hIso1 : IsIso (eU.hom.residueFieldMap (genericPoint U)) := inferInstance
  have hIso2 : IsIso (ιU.residueFieldMap (genericPoint U)) := inferInstance
  let eRes : (Spec B).residueField ηB ≅ Y.residueField η :=
    ((Spec B).residueFieldCongr hηB_eq.symm) ≪≫
      asIso (eU.hom.residueFieldMap (genericPoint U)) ≪≫
      (asIso (ιU.residueFieldMap (genericPoint U))).symm ≪≫
      Y.residueFieldCongr hηU
  refine ⟨g_resB ≫ Spec.map eRes.inv, ?_⟩
  have hcomm : Spec.map eRes.inv ≫ Y.fromSpecResidueField η =
      (Spec B).fromSpecResidueField ηB ≫ eU.inv ≫ ιU := by
    dsimp [eRes]
    simp only [Spec.map_comp, Category.assoc]
    have h1 : Spec.map (inv (eU.hom.residueFieldMap (genericPoint U))) ≫
        U.fromSpecResidueField (genericPoint U) =
        (Spec B).fromSpecResidueField (eU.hom.base (genericPoint U)) ≫ eU.inv := by
      rw [← cancel_mono eU.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Spec.map_comp_assoc,
        IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
    rw [Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      reassoc_of% h1, Scheme.residueFieldCongr_fromSpecResidueField_assoc]
  rw [Category.assoc, hcomm, ← Category.assoc, hg_resB]
  dsimp [gB]
  rw [Category.assoc, Iso.hom_inv_id_assoc, hgU]

/-- Helper to construct `K ⊗[K₀] K →ₐ[K₀] A` cleanly. -/
noncomputable def liftTensorMap {K A : Type u} [Field K] [CommRing A]
    (f₁ f₂ : K →+* A) (K₀ : Subfield K) (hK₀ : ∀ x : K, x ∈ K₀ ↔ f₁ x = f₂ x) :
    letI : Algebra K₀ A := (f₁.comp K₀.subtype).toAlgebra
    K ⊗[K₀] K →ₐ[K₀] A :=
  letI : Algebra K₀ A := (f₁.comp K₀.subtype).toAlgebra
  Algebra.TensorProduct.lift
    (AlgHom.mk' f₁ (fun (c : K₀) x ↦ by change f₁ (c.1 * x) = f₁ c.1 * f₁ x; exact map_mul f₁ c.1 x))
    (AlgHom.mk' f₂ (fun (c : K₀) x ↦ by
      change f₂ (c.1 * x) = f₁ c.1 * f₂ x
      rw [map_mul, (hK₀ c.1).mp c.2]))
    (fun _ _ ↦ Commute.all _ _)

@[simp]
lemma liftTensorMap_tmul {K A : Type u} [Field K] [CommRing A]
    (f₁ f₂ : K →+* A) (K₀ : Subfield K) (hK₀ : ∀ x : K, x ∈ K₀ ↔ f₁ x = f₂ x)
    (x y : K) :
    liftTensorMap f₁ f₂ K₀ hK₀ (x ⊗ₜ[K₀] y) = f₁ x * f₂ y := by
  let : Algebra K₀ A := (f₁.comp K₀.subtype).toAlgebra
  unfold liftTensorMap
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

lemma tmul_sum_lr {K A₁ A₂ : Type u} [CommRing K] [AddCommGroup A₁] [AddCommGroup A₂]
    [Module K A₁] [Module K A₂] {ι : Type*} (s : Finset ι) (x : A₁) (y : ι → A₂) :
    x ⊗ₜ[K] (∑ i ∈ s, y i) = ∑ i ∈ s, x ⊗ₜ[K] y i :=
  TensorProduct.tmul_sum x s y

lemma tmul_mul_tmul_lr {K A₁ A₂ : Type u} [CommRing K] [CommRing A₁] [CommRing A₂]
    [Algebra K A₁] [Algebra K A₂] (a : A₁) (b : A₂) :
    (a ⊗ₜ[K] (1 : A₂)) * ((1 : A₁) ⊗ₜ[K] b) = a ⊗ₜ[K] b := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

lemma tmul_algebraMap_mul_lr {K A₁ A₂ : Type u} [CommRing K] [CommRing A₁] [CommRing A₂]
    [Algebra K A₁] [Algebra K A₂] (k : K) (y : A₂) :
    (algebraMap K A₁ k) ⊗ₜ[K] y = (1 : A₁) ⊗ₜ[K] (algebraMap K A₂ k * y) := by
  rw [← mul_one (algebraMap K A₁ k), ← Algebra.smul_def, ← Algebra.smul_def,
    TensorProduct.smul_tmul]

lemma sub_tmul_lr {K A₁ A₂ : Type u} [CommRing K] [AddCommGroup A₁] [AddCommGroup A₂]
    [Module K A₁] [Module K A₂] (x₁ x₂ : A₁) (y : A₂) :
    (x₁ - x₂) ⊗ₜ[K] y = x₁ ⊗ₜ[K] y - x₂ ⊗ₜ[K] y :=
  TensorProduct.sub_tmul x₁ x₂ y

noncomputable def evalLR {K A₁ A₂ : Type u} [CommRing K] [AddCommGroup A₁] [CommRing A₂]
    [Module K A₁] [Algebra K A₂] (l : A₁ →ₗ[K] K) :
    A₁ ⊗[K] A₂ →ₗ[K] A₂ :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun y ↦ algebraMap K A₂ (l x) * y
          map_add' := fun y₁ y₂ ↦ mul_add _ _ _
          map_smul' := fun k y ↦ by
            rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
            ring }
      map_add' := fun x₁ x₂ ↦ by ext y; simp [map_add, add_mul]
      map_smul' := fun k x ↦ by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          map_smul, smul_eq_mul, map_mul]
        rw [Algebra.smul_def, mul_assoc] }

lemma exists_linearFunctional_ne_zero {K M : Type u} [Field K] [AddCommGroup M] [Module K M]
    {v : M} (hv : v ≠ 0) : ∃ l : M →ₗ[K] K, l v ≠ 0 := by
  let bM := Module.Basis.ofVectorSpace K M
  have hrepr : bM.repr v ≠ 0 := fun h0 ↦ hv (bM.repr.map_eq_zero_iff.mp h0)
  obtain ⟨k₀, hk₀⟩ := Finsupp.ne_iff.mp hrepr
  exact ⟨bM.coord k₀, hk₀⟩

lemma evalLR_tmul {K A₁ A₂ : Type u} [CommRing K] [AddCommGroup A₁] [CommRing A₂]
    [Module K A₁] [Algebra K A₂] (l : A₁ →ₗ[K] K) (x : A₁) (y : A₂) :
    evalLR l (x ⊗ₜ[K] y) = algebraMap K A₂ (l x) * y := rfl

/-- Core algebra lemma: given a field `K`, a commutative ring `A`, ring maps `f₁ f₂ : K →+* A`,
a diagonal `ε : A →+* K` with `ε ∘ f₁ = id = ε ∘ f₂`, and a comultiplication
`μ : A →+* A ⊗[K] A` (using `f₂` on the left and `f₁` on the right) with
`μ (f₁ a) = f₁ a ⊗ₜ 1` and `μ (f₂ b) = 1 ⊗ₜ f₂ b`, the map `K ⊗[K₀] K →+* A`
(where `K₀ = {x | f₁ x = f₂ x}`) is injective. -/
lemma tensorProduct_eq_injective {K A : Type u} [Field K] [CommRing A]
    (f₁ f₂ : K →+* A) (ε : A →+* K)
    (hε1 : ∀ x, ε (f₁ x) = x) (hε2 : ∀ x, ε (f₂ x) = x)
    (K₀ : Subfield K) (hK₀ : ∀ x : K, x ∈ K₀ ↔ f₁ x = f₂ x)
    (μ : A →+* @TensorProduct K _ A A _ _ f₂.toAlgebra.toModule f₁.toAlgebra.toModule)
    (hμ1 : ∀ a, μ (f₁ a) = @TensorProduct.tmul K _ A A _ _ f₂.toAlgebra.toModule f₁.toAlgebra.toModule (f₁ a) 1)
    (hμ2 : ∀ b, μ (f₂ b) = @TensorProduct.tmul K _ A A _ _ f₂.toAlgebra.toModule f₁.toAlgebra.toModule 1 (f₂ b)) :
    Function.Injective (liftTensorMap f₁ f₂ K₀ hK₀) := by
  classical
  let : Algebra K₀ A := (f₁.comp K₀.subtype).toAlgebra
  let φ : K ⊗[K₀] K →ₐ[K₀] A := liftTensorMap f₁ f₂ K₀ hK₀
  let b := Module.Basis.ofVectorSpace K₀ K
  -- Show no nonempty finite linear combination of basis elements with nonzero coefficients is in ker φ
  have hmain : ∀ (n : ℕ) (s : Finset (Module.Basis.ofVectorSpaceIndex K₀ K))
      (a : Module.Basis.ofVectorSpaceIndex K₀ K → K),
      s.card = n →
      (∑ i ∈ s, f₁ (a i) * f₂ (b i) = 0) →
      ∀ i ∈ s, a i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s a hcard hsum
      by_contra hne
      push Not at hne
      obtain ⟨i₀, hi₀s, ha₀⟩ := hne
      -- Normalize so coefficient at i₀ is 1
      let c : Module.Basis.ofVectorSpaceIndex K₀ K → K := fun i ↦ (a i₀)⁻¹ * a i
      have hc₀ : c i₀ = 1 := inv_mul_cancel₀ ha₀
      have hcsum : ∑ i ∈ s, f₁ (c i) * f₂ (b i) = 0 := by
        have h1 : f₁ (a i₀)⁻¹ * (∑ i ∈ s, f₁ (a i) * f₂ (b i)) = 0 := by
          rw [hsum, mul_zero]
        rw [Finset.mul_sum] at h1
        simpa [c, map_mul, mul_assoc] using h1
      -- Apply μ and compare with 1 ⊗ₜ hcsum
      let algL : Algebra K A := f₂.toAlgebra
      let algR : Algebra K A := f₁.toAlgebra
      let mL : Module K A := algL.toModule
      let mR : Module K A := algR.toModule
      have hμsum : ∑ i ∈ s,
          @TensorProduct.tmul K _ A A _ _ mL mR (f₁ (c i)) (f₂ (b i)) = 0 := by
        have h1 := congrArg μ hcsum
        rw [map_zero, map_sum] at h1
        refine Eq.trans ?_ h1
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul μ, hμ1, hμ2]
        exact (@tmul_mul_tmul_lr K A A _ _ _ algL algR (f₁ (c i)) (f₂ (b i))).symm
      have h1sum : ∑ i ∈ s,
          @TensorProduct.tmul K _ A A _ _ mL mR (f₂ (c i)) (f₂ (b i)) = 0 := by
        have h1 : @TensorProduct.tmul K _ A A _ _ mL mR 1 (∑ i ∈ s, f₁ (c i) * f₂ (b i)) = 0 := by
          rw [hcsum]
          exact @TensorProduct.tmul_zero K _ A A _ _ mL mR 1
        rw [@tmul_sum_lr K A A _ _ _ mL mR _ s 1 (fun i ↦ f₁ (c i) * f₂ (b i))] at h1
        refine Eq.trans ?_ h1
        apply Finset.sum_congr rfl
        intro i _
        exact @tmul_algebraMap_mul_lr K A A _ _ _ algL algR (c i) (f₂ (b i))
      have hdiff : ∑ i ∈ s.erase i₀,
          @TensorProduct.tmul K _ A A _ _ mL mR (f₁ (c i) - f₂ (c i)) (f₂ (b i)) = 0 := by
        have hsub : (∑ i ∈ s, @TensorProduct.tmul K _ A A _ _ mL mR (f₁ (c i)) (f₂ (b i))) -
            (∑ i ∈ s, @TensorProduct.tmul K _ A A _ _ mL mR (f₂ (c i)) (f₂ (b i))) = 0 := by
          rw [hμsum, h1sum, sub_self]
        rw [← Finset.sum_sub_distrib] at hsub
        have hsub' : ∑ i ∈ s,
            @TensorProduct.tmul K _ A A _ _ mL mR (f₁ (c i) - f₂ (c i)) (f₂ (b i)) = 0 := by
          refine Eq.trans ?_ hsub
          apply Finset.sum_congr rfl
          intro i _
          exact @sub_tmul_lr K A A _ _ _ mL mR (f₁ (c i)) (f₂ (c i)) (f₂ (b i))
        rw [← Finset.add_sum_erase _ _ hi₀s] at hsub'
        rw [hc₀, map_one, map_one, sub_self, @TensorProduct.zero_tmul K _ A A _ _ mL mR,
          zero_add] at hsub'
        exact hsub'
      -- Show f₁ (c i) = f₂ (c i) for all i ∈ s.erase i₀ using linear functionals
      have hceq : ∀ i ∈ s, f₁ (c i) = f₂ (c i) := by
        intro i hi
        by_cases hii₀ : i = i₀
        · subst hii₀; simp [hc₀]
        · have hi' : i ∈ s.erase i₀ := Finset.mem_erase.mpr ⟨hii₀, hi⟩
          by_contra hneq
          have hv : f₁ (c i) - f₂ (c i) ≠ 0 := sub_ne_zero.mpr hneq
          -- Find a K-linear functional (for mL) nonvanishing on f₁ (c i) - f₂ (c i)
          obtain ⟨l, hl⟩ := @exists_linearFunctional_ne_zero K A _ _ mL _ hv
          let eval := @evalLR K A A _ _ _ mL algR l
          have heval : ∑ j ∈ s.erase i₀, f₁ (l (f₁ (c j) - f₂ (c j))) * f₂ (b j) = 0 := by
            have h0 := congrArg eval hdiff
            rw [map_zero, map_sum] at h0
            refine Eq.trans ?_ h0
            apply Finset.sum_congr rfl
            intro j _
            exact (@evalLR_tmul K A A _ _ _ mL algR l (f₁ (c j) - f₂ (c j)) (f₂ (b j))).symm
          have hcard' : (s.erase i₀).card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hi₀s
          have hzero := ih (s.erase i₀).card hcard' (s.erase i₀)
            (fun j ↦ l (f₁ (c j) - f₂ (c j))) rfl heval i hi'
          exact hl hzero
      -- Now c i ∈ K₀ for all i ∈ s, apply ε to hcsum
      let g : _ → K₀ :=
        fun i ↦ if hi : i ∈ s then ⟨c i, (hK₀ (c i)).mpr (hceq i hi)⟩ else 0
      have hεsum : ∑ i ∈ s, g i • b i = 0 := by
        have h0 := congrArg ε hcsum
        rw [map_zero, map_sum] at h0
        refine Eq.trans ?_ h0
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_mul, hε1, hε2]
        simp [g, hi, Subfield.smul_def]
      have hg0 := (linearIndependent_iff'.mp b.linearIndependent) s g hεsum i₀ hi₀s
      have hc0_eq : c i₀ = 0 := by
        have := congrArg Subtype.val hg0
        simpa [g, hi₀s] using this
      rw [hc₀] at hc0_eq
      exact one_ne_zero hc0_eq
  -- Deduce injectivity of φ from hmain
  intro t₁ t₂ ht
  suffices h0 : t₁ - t₂ = 0 from sub_eq_zero.mp h0
  set t := t₁ - t₂
  have ht0 : φ t = 0 := by rw [map_sub, sub_eq_zero]; exact ht
  let bT := b.baseChange K
  have ht_eq : t = ∑ i ∈ (bT.repr t).support, (bT.repr t i) • bT i :=
    (bT.linearCombination_repr t).symm
  have hsum : ∑ i ∈ (bT.repr t).support, f₁ (bT.repr t i) * f₂ (b i) = 0 := by
    have h0 : φ t = ∑ i ∈ (bT.repr t).support, φ ((bT.repr t i) • bT i) := by
      conv_lhs => rw [ht_eq]
      rw [map_sum]
    rw [ht0] at h0
    refine Eq.trans ?_ h0.symm
    apply Finset.sum_congr rfl
    intro i _
    have h1 : (bT.repr t i) • bT i = (bT.repr t i) ⊗ₜ[K₀] b i := by
      rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1]
    exact (liftTensorMap_tmul f₁ f₂ K₀ hK₀ (bT.repr t i) (b i)).symm
  have hall := hmain (bT.repr t).support.card (bT.repr t).support (fun i ↦ bT.repr t i) rfl hsum
  rw [ht_eq]
  apply Finset.sum_eq_zero
  intro i hi
  rw [hall i hi, zero_smul]

lemma tmul_algebraMap_one {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (k : K) :
    (algebraMap K A k) ⊗ₜ[K] (1 : B) = (1 : A) ⊗ₜ[K] (algebraMap K B k) := by
  rw [← mul_one (algebraMap K A k), ← mul_one (algebraMap K B k),
    ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul]

set_option maxHeartbeats 800000 in
/-- Key Step A: Over the generic point `η` of `Y`, the only point of `R = Y ×_F Y`
mapping to `η` under `p₁` is `Δ(η)`. -/
lemma generic_fiber_unique
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)]
    (hSheaf : Presheaf.IsSheaf Scheme.etaleTopology F)
    (hRep : HasRepresentableSchemePullbacks F)
    (hSep : IsSeparatedAlgebraicSpace F)
    (Y : Scheme.{u}) [IsIntegral Y] (π : yoneda.obj Y ⟶ F) [Epi π]
    (hEtale : ∀ (T : Scheme.{u}) (h : yoneda.obj T ⟶ F) (P' : Scheme.{u})
      (e : yoneda.obj P' ≅ pullback π h),
      Etale (schemeHomOfYoneda (e.hom ≫ pullback.snd π h)))
    (R : Scheme.{u}) (eR : yoneda.obj R ≅ pullback π π) :
    let p₁ : R ⟶ Y := schemeHomOfYoneda (eR.hom ≫ pullback.fst π π)
    let _p₂ : R ⟶ Y := schemeHomOfYoneda (eR.hom ≫ pullback.snd π π)
    let Δ : Y ⟶ R := schemeHomOfYoneda (pullback.lift (𝟙 _) (𝟙 _) rfl ≫ eR.inv)
    ∀ r : R, p₁.base r = genericPoint Y → r = Δ.base (genericPoint Y) := by
  intro p₁ p₂ Δ
  have hp₁ : Etale p₁ := etale_fst_of_pullback π hEtale R eR
  have hp₂ : Etale p₂ := hEtale Y π R eR
  let η : Y := genericPoint Y
  let K : CommRingCat.{u} := Y.residueField η
  let iη : Spec K ⟶ Y := Y.fromSpecResidueField η
  let π_η : yoneda.obj (Spec K) ⟶ F := yoneda.map iη ≫ π
  -- Get R_η = Spec K ×_F Spec K with closed immersion into Spec K × Spec K
  obtain ⟨R_η, e_η, hClosed_η⟩ := hSep (Spec K) (Spec K) π_η π_η
  let q₁ : R_η ⟶ Spec K := schemeHomOfYoneda (e_η.hom ≫ pullback.fst π_η π_η)
  let q₂ : R_η ⟶ Spec K := schemeHomOfYoneda (e_η.hom ≫ pullback.snd π_η π_η)
  have hq_comm : yoneda.map q₁ ≫ π_η = yoneda.map q₂ ≫ π_η := by
    simp [q₁, q₂, yoneda_map_schemeHomOfYoneda, pullback.condition]
  -- Show R_η is affine and (q₁, q₂) is surjective on global sections
  have : IsAffine (Spec K ⨯ Spec K) := IsAffine.of_isIso (prodIsoPullback (Spec K) (Spec K)).hom
  have : IsAffine R_η := (IsClosedImmersion.isAffine_surjective_of_isAffine (prod.lift q₁ q₂)).1
  -- Show R_η ≅ pullback π π_η, hence q₁ and q₂ are Etale
  obtain ⟨P, ⟨eP⟩⟩ := hRep Y (Spec K) π π_η
  let gP : P ⟶ Y := schemeHomOfYoneda (eP.hom ≫ pullback.fst π π_η)
  let fP : P ⟶ Spec K := schemeHomOfYoneda (eP.hom ≫ pullback.snd π π_η)
  have hfP : Etale fP := hEtale (Spec K) π_η P eP
  have hgP_base : ∀ z : P, gP.base z = η := by
    intro z
    let m : P ⟶ R := schemeHomOfYoneda
      (pullback.lift (yoneda.map gP) (yoneda.map (fP ≫ iη)) (by
        rw [yoneda.map_comp, Category.assoc]
        simp [gP, fP, π_η, yoneda_map_schemeHomOfYoneda, pullback.condition]) ≫ eR.inv)
    have hm1 : m ≫ p₁ = gP := by
      apply yoneda.map_injective
      simp only [yoneda.map_comp, m, p₁, yoneda_map_schemeHomOfYoneda,
        Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
    have hm2 : m ≫ p₂ = fP ≫ iη := by
      apply yoneda.map_injective
      simp only [yoneda.map_comp, m, p₂, yoneda_map_schemeHomOfYoneda,
        Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
    have hp2z : p₂.base (m.base z) = η := by
      rw [← Scheme.Hom.comp_apply, hm2, Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply η (fP.base z)
    have hp1z := p1_eq_genericPoint_of_p2_eq p₁ p₂ hp2z
    rw [← Scheme.Hom.comp_apply, hm1] at hp1z
    exact hp1z
  obtain ⟨gP', hgP'⟩ := factor_through_fromSpecResidueField gP hgP_base
  -- Build isomorphism P ≅ R_η commuting with projections to Spec K
  let toR_η : P ⟶ R_η := schemeHomOfYoneda
    (pullback.lift (yoneda.map gP') (yoneda.map fP) (by
      rw [← Category.assoc, ← yoneda.map_comp, hgP']
      simp [gP, fP, π_η, yoneda_map_schemeHomOfYoneda, pullback.condition]) ≫ e_η.inv)
  let fromR_η : R_η ⟶ P := schemeHomOfYoneda
    (pullback.lift (yoneda.map (q₁ ≫ iη)) (yoneda.map q₂) (by
      rw [yoneda.map_comp, Category.assoc]
      exact hq_comm) ≫ eP.inv)
  have hPR : toR_η ≫ fromR_η = 𝟙 P := by
    apply yoneda.map_injective
    apply (cancel_mono eP.hom).mp
    apply pullback.hom_ext
    · simp only [yoneda.map_comp, yoneda.map_id, Category.id_comp, Category.assoc,
        fromR_η, yoneda_map_schemeHomOfYoneda, Iso.inv_hom_id_assoc, pullback.lift_fst]
      rw [← yoneda.map_comp_assoc]
      have h1 : toR_η ≫ q₁ = gP' := by
        apply yoneda.map_injective
        simp only [yoneda.map_comp, toR_η, q₁, yoneda_map_schemeHomOfYoneda,
          Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
      rw [h1, ← yoneda.map_comp, hgP']
      simp [gP, yoneda_map_schemeHomOfYoneda]
    · simp only [yoneda.map_comp, yoneda.map_id, Category.id_comp, Category.assoc,
        fromR_η, yoneda_map_schemeHomOfYoneda, Iso.inv_hom_id_assoc, pullback.lift_snd]
      have h2 : toR_η ≫ q₂ = fP := by
        apply yoneda.map_injective
        simp only [yoneda.map_comp, toR_η, q₂, yoneda_map_schemeHomOfYoneda,
          Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
      rw [← yoneda.map_comp, h2]
      simp [fP, yoneda_map_schemeHomOfYoneda]
  have hRP : fromR_η ≫ toR_η = 𝟙 R_η := by
    apply yoneda.map_injective
    apply (cancel_mono e_η.hom).mp
    apply pullback.hom_ext
    · simp only [yoneda.map_comp, yoneda.map_id, Category.id_comp, Category.assoc,
        toR_η, yoneda_map_schemeHomOfYoneda, Iso.inv_hom_id_assoc, pullback.lift_fst]
      rw [← yoneda.map_comp]
      have h1 : fromR_η ≫ gP' = q₁ := by
        apply (cancel_mono iη).mp
        rw [Category.assoc, hgP']
        apply yoneda.map_injective
        simp only [yoneda.map_comp, fromR_η, gP, yoneda_map_schemeHomOfYoneda,
          Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
      rw [h1]
      simp [q₁, yoneda_map_schemeHomOfYoneda]
    · simp only [yoneda.map_comp, yoneda.map_id, Category.id_comp, Category.assoc,
        toR_η, yoneda_map_schemeHomOfYoneda, Iso.inv_hom_id_assoc, pullback.lift_snd]
      have h2 : fromR_η ≫ fP = q₂ := by
        apply yoneda.map_injective
        simp only [yoneda.map_comp, fromR_η, fP, yoneda_map_schemeHomOfYoneda,
          Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
      rw [← yoneda.map_comp, h2]
      simp [q₂, yoneda_map_schemeHomOfYoneda]
  let isoPR : P ≅ R_η := ⟨toR_η, fromR_η, hPR, hRP⟩
  have hfrom_fP : fromR_η ≫ fP = q₂ := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, fromR_η, fP, yoneda_map_schemeHomOfYoneda,
      Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
  have hq₂ : Etale q₂ := by
    rw [← hfrom_fP]
    have : IsIso fromR_η := ⟨toR_η, hRP, hPR⟩
    infer_instance
  -- Symmetry on R_η gives Etale q₁
  let sym_η : R_η ≅ R_η :=
    Yoneda.fullyFaithful.preimageIso (e_η ≪≫ pullbackSymmetry π_η π_η ≪≫ e_η.symm)
  have hsym_q2 : sym_η.hom ≫ q₂ = q₁ := by
    apply yoneda.map_injective
    simp [sym_η, q₁, q₂, yoneda_map_schemeHomOfYoneda]
  have hq₁ : Etale q₁ := by
    rw [← hsym_q2]
    infer_instance
  -- Work on rings: A = Γ(R_η, ⊤), f₁ f₂ : K →+* A
  let A : CommRingCat.{u} := Γ(R_η, ⊤)
  let f₁_cat : K ⟶ A := (Scheme.ΓSpecIso K).inv ≫ q₁.appTop
  let f₂_cat : K ⟶ A := (Scheme.ΓSpecIso K).inv ≫ q₂.appTop
  let f₁ : K →+* A := f₁_cat.hom
  let f₂ : K →+* A := f₂_cat.hom
  -- Diagonal ε : A →+* K
  let Δ_η : Spec K ⟶ R_η := schemeHomOfYoneda (pullback.lift (𝟙 _) (𝟙 _) rfl ≫ e_η.inv)
  have hΔq1 : Δ_η ≫ q₁ = 𝟙 (Spec K) := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_id, Δ_η, q₁, yoneda_map_schemeHomOfYoneda,
      Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  have hΔq2 : Δ_η ≫ q₂ = 𝟙 (Spec K) := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_id, Δ_η, q₂, yoneda_map_schemeHomOfYoneda,
      Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
  let ε_cat : A ⟶ K := Δ_η.appTop ≫ (Scheme.ΓSpecIso K).hom
  let ε : A →+* K := ε_cat.hom
  have hε1 : ∀ x, ε (f₁ x) = x := by
    intro x
    have h : f₁_cat ≫ ε_cat = 𝟙 K := by
      dsimp [f₁_cat, ε_cat]
      rw [Category.assoc, ← Scheme.Hom.comp_appTop_assoc, hΔq1]
      simp
    exact ConcreteCategory.congr_hom h x
  have hε2 : ∀ x, ε (f₂ x) = x := by
    intro x
    have h : f₂_cat ≫ ε_cat = 𝟙 K := by
      dsimp [f₂_cat, ε_cat]
      rw [Category.assoc, ← Scheme.Hom.comp_appTop_assoc, hΔq2]
      simp
    exact ConcreteCategory.congr_hom h x
  -- Subfield K₀ = eq(f₁, f₂)
  let K₀ : Subfield K :=
    { carrier := { x | f₁ x = f₂ x }
      mul_mem' := fun hx hy ↦ by
        change f₁ (_ * _) = f₂ (_ * _)
        rw [map_mul, map_mul, hx, hy]
      one_mem' := by change f₁ 1 = f₂ 1; simp
      add_mem' := fun hx hy ↦ by
        change f₁ (_ + _) = f₂ (_ + _)
        rw [map_add, map_add, hx, hy]
      zero_mem' := by change f₁ 0 = f₂ 0; simp
      neg_mem' := fun hx ↦ by
        change f₁ (-_) = f₂ (-_)
        rw [map_neg, map_neg, hx]
      inv_mem' := fun {x} hx ↦ by
        by_cases h0 : x = 0
        · simp [h0]
        · have hu1 : IsUnit (f₁ x) := (isUnit_iff_ne_zero.mpr h0).map f₁
          change f₁ x⁻¹ = f₂ x⁻¹
          apply hu1.mul_left_cancel
          rw [← map_mul, mul_inv_cancel₀ h0, map_one]
          rw [hx, ← map_mul, mul_inv_cancel₀ h0, map_one] }
  have hK₀ : ∀ x : K, x ∈ K₀ ↔ f₁ x = f₂ x := fun _ ↦ Iff.rfl
  -- Transitivity map c : pullback q₂ q₁ ⟶ R_η giving μ : A →+* A ⊗[K] A
  let c : pullback q₂ q₁ ⟶ R_η := schemeHomOfYoneda
    (pullback.lift (yoneda.map (pullback.fst q₂ q₁ ≫ q₁)) (yoneda.map (pullback.snd q₂ q₁ ≫ q₂))
      (by
        rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, hq_comm,
          ← Category.assoc, ← yoneda.map_comp, pullback.condition, yoneda.map_comp, Category.assoc,
          hq_comm]) ≫ e_η.inv)
  have hc1 : c ≫ q₁ = pullback.fst q₂ q₁ ≫ q₁ := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, c, q₁, yoneda_map_schemeHomOfYoneda,
      Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  have hc2 : c ≫ q₂ = pullback.snd q₂ q₁ ≫ q₂ := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, c, q₂, yoneda_map_schemeHomOfYoneda,
      Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
  -- Identify pullback q₂ q₁ via a morphism from Spec (A ⊗[K] A)
  let algL : Algebra K A := f₂.toAlgebra
  let algR : Algebra K A := f₁.toAlgebra
  let eR_η : R_η ≅ Spec A := R_η.isoSpec
  have hq1_spec : eR_η.inv ≫ q₁ = Spec.map f₁_cat := by
    rw [Iso.inv_comp_eq]
    dsimp [eR_η, f₁_cat, Scheme.isoSpec]
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp
  have hq2_spec : eR_η.inv ≫ q₂ = Spec.map f₂_cat := by
    rw [Iso.inv_comp_eq]
    dsimp [eR_η, f₂_cat, Scheme.isoSpec]
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp
  let instT : CommRing (@TensorProduct K _ A A _ _ algL.toModule algR.toModule) :=
    @Algebra.TensorProduct.instCommRing K A A _ _ algL _ algR
  let T_ring : CommRingCat.{u} :=
    @CommRingCat.of (@TensorProduct K _ A A _ _ algL.toModule algR.toModule) instT
  let inl_cat : A ⟶ T_ring :=
    CommRingCat.ofHom (@Algebra.TensorProduct.includeLeftRingHom K A A _ _ algL _ algR)
  let inr_cat : A ⟶ T_ring :=
    CommRingCat.ofHom (@Algebra.TensorProduct.includeRight K A A _ _ algL _ algR).toRingHom
  let ePB_hom : Spec T_ring ⟶ pullback q₂ q₁ :=
    pullback.lift (Spec.map inl_cat ≫ eR_η.inv) (Spec.map inr_cat ≫ eR_η.inv) (by
      rw [Category.assoc, hq2_spec, Category.assoc, hq1_spec, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext k
      change @TensorProduct.tmul K _ A A _ _ algL.toModule algR.toModule (f₂ k) 1 =
        @TensorProduct.tmul K _ A A _ _ algL.toModule algR.toModule 1 (f₁ k)
      exact @tmul_algebraMap_one K A A _ _ _ algL algR k)
  let cSpec : Spec T_ring ⟶ Spec A := ePB_hom ≫ c ≫ eR_η.hom
  let μ_cat : A ⟶ T_ring := Spec.preimage cSpec
  have hμ_spec : Spec.map μ_cat = cSpec := Spec.map_preimage cSpec
  have hμ1_cat : f₁_cat ≫ μ_cat = f₁_cat ≫ inl_cat := by
    apply Spec.map_injective
    rw [Spec.map_comp, hμ_spec]
    dsimp [cSpec]
    rw [Category.assoc, Category.assoc, ← hq1_spec, Iso.hom_inv_id_assoc, hc1,
      ← Category.assoc, pullback.lift_fst, Category.assoc, hq1_spec, ← Spec.map_comp]
  have hμ2_cat : f₂_cat ≫ μ_cat = f₂_cat ≫ inr_cat := by
    apply Spec.map_injective
    rw [Spec.map_comp, hμ_spec]
    dsimp [cSpec]
    rw [Category.assoc, Category.assoc, ← hq2_spec, Iso.hom_inv_id_assoc, hc2,
      ← Category.assoc, pullback.lift_snd, Category.assoc, hq2_spec, ← Spec.map_comp]
  -- Now define φ : K ⊗[K₀] K →ₐ[K₀] A and show it is bijective
  let : Algebra K₀ A := (f₁.comp K₀.subtype).toAlgebra
  let φ : K ⊗[K₀] K →ₐ[K₀] A := liftTensorMap f₁ f₂ K₀ hK₀
  have hφ_inj : Function.Injective φ :=
    tensorProduct_eq_injective f₁ f₂ ε hε1 hε2 K₀ hK₀ μ_cat.hom
      (fun a ↦ ConcreteCategory.congr_hom hμ1_cat a)
      (fun b ↦ ConcreteCategory.congr_hom hμ2_cat b)
  -- Surjectivity of φ from IsClosedImmersion (prod.lift q₁ q₂)
  have hφ_surj : Function.Surjective φ := by
    -- Spec K ⨯ Spec K ≅ Spec (K ⊗[ULift ℤ] K)
    let Z_cat : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ)
    let : Algebra Z_cat K :=
      { algebraMap := (Int.castRingHom K).comp (ULift.ringEquiv (R := ℤ)).toRingHom
        commutes' := fun _ _ ↦ mul_comm _ _
        smul_def' := fun r x ↦ by
          change r.down • x = (r.down : K) * x
          exact zsmul_eq_mul x r.down }
    let pbZ := pullbackSpecIso Z_cat K K
    let pZ1 : Spec (CommRingCat.of (K ⊗[Z_cat] K)) ⟶ Spec K :=
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[Z_cat] K))
    let pZ2 : Spec (CommRingCat.of (K ⊗[Z_cat] K)) ⟶ Spec K :=
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : K →+* K ⊗[Z_cat] K))
    let eProd : Spec K ⨯ Spec K ≅ Spec (CommRingCat.of (K ⊗[Z_cat] K)) :=
      { hom := pullback.lift prod.fst prod.snd (specULiftZIsTerminal.hom_ext _ _) ≫ pbZ.hom
        inv := prod.lift pZ1 pZ2
        hom_inv_id := by
          apply prod.hom_ext
          · simp only [Category.assoc, prod.lift_fst, Category.id_comp]
            rw [show pbZ.hom ≫ pZ1 = pullback.fst _ _ from pullbackSpecIso_hom_fst Z_cat K K,
              pullback.lift_fst]
          · simp only [Category.assoc, prod.lift_snd, Category.id_comp]
            rw [show pbZ.hom ≫ pZ2 = pullback.snd _ _ from pullbackSpecIso_hom_snd Z_cat K K,
              pullback.lift_snd]
        inv_hom_id := by
          rw [← cancel_mono pbZ.inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
            Category.comp_id, Category.id_comp]
          apply pullback.hom_ext
          · exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
                ((prod.lift_fst pZ1 pZ2).trans (pullbackSpecIso_inv_fst Z_cat K K).symm))
          · exact (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
                ((prod.lift_snd pZ1 pZ2).trans (pullbackSpecIso_inv_snd Z_cat K K).symm)) }
    have hSurjTop : Function.Surjective (prod.lift q₁ q₂ ≫ eProd.hom).appTop := by
      have : IsClosedImmersion (prod.lift q₁ q₂) := hClosed_η
      have hSurj_eProd : Function.Surjective eProd.hom.appTop := by
        intro x
        refine ⟨eProd.inv.appTop x, ?_⟩
        have h := Scheme.Hom.comp_appTop eProd.hom eProd.inv
        rw [eProd.hom_inv_id] at h
        simpa using (ConcreteCategory.congr_hom h x).symm
      rw [Scheme.Hom.comp_appTop]
      exact (IsClosedImmersion.isAffine_surjective_of_isAffine (prod.lift q₁ q₂)).2.comp hSurj_eProd
    let ψℤ_cat : CommRingCat.of (K ⊗[Z_cat] K) ⟶ A :=
      (Scheme.ΓSpecIso _).inv ≫ (prod.lift q₁ q₂ ≫ eProd.hom).appTop
    have hψℤ_surj : Function.Surjective ψℤ_cat.hom :=
      hSurjTop.comp (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.surjective
    have hψℤ_eq : ∀ z : K ⊗[Z_cat] K, ∃ w : K ⊗[K₀] K, φ w = ψℤ_cat.hom z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul a b =>
        refine ⟨a ⊗ₜ[K₀] b, ?_⟩
        have hspec_ψ : Spec.map ψℤ_cat = eR_η.inv ≫ prod.lift q₁ q₂ ≫ eProd.hom := by
          rw [eq_comm, Iso.inv_comp_eq]
          change (prod.lift q₁ q₂ ≫ eProd.hom) = R_η.toSpecΓ ≫
            Spec.map ((Scheme.ΓSpecIso _).inv ≫ (prod.lift q₁ q₂ ≫ eProd.hom).appTop)
          rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, ← SpecMap_ΓSpecIso_hom,
            ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
        have h1 : ψℤ_cat.hom (a ⊗ₜ[Z_cat] 1) = f₁ a := by
          have hc : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[Z_cat] K) ≫
              ψℤ_cat = f₁_cat := by
            apply Spec.map_injective
            rw [Spec.map_comp, hspec_ψ, hq1_spec.symm]
            change eR_η.inv ≫ prod.lift q₁ q₂ ≫ eProd.hom ≫ pZ1 = eR_η.inv ≫ q₁
            have hp1 : eProd.hom ≫ pZ1 = prod.fst := by
              change pullback.lift prod.fst prod.snd _ ≫ pbZ.hom ≫ pZ1 = prod.fst
              rw [show pbZ.hom ≫ pZ1 = pullback.fst _ _ from pullbackSpecIso_hom_fst Z_cat K K,
                pullback.lift_fst]
            rw [hp1, prod.lift_fst]
          exact ConcreteCategory.congr_hom hc a
        have h2 : ψℤ_cat.hom (1 ⊗ₜ[Z_cat] b) = f₂ b := by
          have hc : CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : K →+* K ⊗[Z_cat] K) ≫
              ψℤ_cat = f₂_cat := by
            apply Spec.map_injective
            rw [Spec.map_comp, hspec_ψ, hq2_spec.symm]
            change eR_η.inv ≫ prod.lift q₁ q₂ ≫ eProd.hom ≫ pZ2 = eR_η.inv ≫ q₂
            have hp2 : eProd.hom ≫ pZ2 = prod.snd := by
              change pullback.lift prod.fst prod.snd _ ≫ pbZ.hom ≫ pZ2 = prod.snd
              rw [show pbZ.hom ≫ pZ2 = pullback.snd _ _ from pullbackSpecIso_hom_snd Z_cat K K,
                pullback.lift_snd]
            rw [hp2, prod.lift_snd]
          exact ConcreteCategory.congr_hom hc b
        have hmul : a ⊗ₜ[Z_cat] b = (a ⊗ₜ[Z_cat] 1) * (1 ⊗ₜ[Z_cat] b) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hmul, map_mul, h1, h2]
        simp [φ]
      | add x y ihx ihy =>
        obtain ⟨wx, hwx⟩ := ihx
        obtain ⟨wy, hwy⟩ := ihy
        exact ⟨wx + wy, by rw [map_add, map_add, hwx, hwy]⟩
    intro a
    obtain ⟨z, rfl⟩ := hψℤ_surj a
    exact hψℤ_eq z
  let eφ : K ⊗[K₀] K ≃+* A := (RingEquiv.ofBijective φ.toRingHom ⟨hφ_inj, hφ_surj⟩)
  -- Now descend π_η along q : Spec K ⟶ Spec K₀
  let K₀_cat : CommRingCat.{u} := CommRingCat.of K₀
  let q_ring : K₀_cat ⟶ K := CommRingCat.ofHom (algebraMap K₀_cat K)
  let q : Spec K ⟶ Spec K₀_cat := Spec.map q_ring
  -- Show q is Surjective, Flat, QuasiCompact
  have : Surjective q := by
    constructor
    intro x
    exact ⟨(⊥ : PrimeSpectrum K), Subsingleton.elim _ _⟩
  have : Flat q := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact Module.Flat.of_free (R := K₀) (M := K)
  have : QuasiCompact q := inferInstance
  -- Identify pullback q q with R_η via pullbackSpecIso and eφ
  let eQQ : pullback q q ≅ R_η :=
    pullbackSpecIso K₀_cat K K ≪≫ Scheme.Spec.mapIso eφ.symm.toCommRingCatIso.op ≪≫ eR_η.symm
  have heQQ_fst : eQQ.hom ≫ q₁ = pullback.fst q q := by
    have h1 : (Scheme.Spec.mapIso eφ.symm.toCommRingCatIso.op).hom ≫ eR_η.inv ≫ q₁ =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[K₀_cat] K)) := by
      rw [hq1_spec]
      change Spec.map eφ.symm.toCommRingCatIso.hom ≫ Spec.map f₁_cat = _
      rw [← Spec.map_comp]
      congr 1
      ext x
      change eφ.symm (f₁ x) = x ⊗ₜ[K₀] 1
      apply eφ.injective
      simp [eφ, φ]
    have hassoc : eQQ.hom ≫ q₁ = (pullbackSpecIso K₀_cat K K).hom ≫
        ((Scheme.Spec.mapIso eφ.symm.toCommRingCatIso.op).hom ≫ eR_η.inv ≫ q₁) := by
      change ((pullbackSpecIso K₀_cat K K).hom ≫
        (Scheme.Spec.mapIso eφ.symm.toCommRingCatIso.op).hom ≫ eR_η.inv) ≫ q₁ = _
      rw [Category.assoc, Category.assoc]
    rw [hassoc, h1]
    exact pullbackSpecIso_hom_fst K₀_cat K K
  have heQQ_snd : eQQ.hom ≫ q₂ = pullback.snd q q := by
    have h2 : (Scheme.Spec.mapIso eφ.symm.toCommRingCatIso.op).hom ≫ eR_η.inv ≫ q₂ =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : K →+* K ⊗[K₀_cat] K)) := by
      rw [hq2_spec]
      change Spec.map eφ.symm.toCommRingCatIso.hom ≫ Spec.map f₂_cat = _
      rw [← Spec.map_comp]
      congr 1
      ext x
      change eφ.symm (f₂ x) = 1 ⊗ₜ[K₀] x
      apply eφ.injective
      simp [eφ, φ]
    have hassoc : eQQ.hom ≫ q₂ = (pullbackSpecIso K₀_cat K K).hom ≫
        ((Scheme.Spec.mapIso eφ.symm.toCommRingCatIso.op).hom ≫ eR_η.inv ≫ q₂) := by
      change ((pullbackSpecIso K₀_cat K K).hom ≫
        (Scheme.Spec.mapIso eφ.symm.toCommRingCatIso.op).hom ≫ eR_η.inv) ≫ q₂ = _
      rw [Category.assoc, Category.assoc]
    rw [hassoc, h2]
    exact pullbackSpecIso_hom_snd K₀_cat K K
  -- Descend Etale from pullback.fst q q to q
  have : Etale (pullback.fst q q) := by
    rw [← heQQ_fst]
    infer_instance
  have hq_etale : Etale q :=
    MorphismProperty.of_pullback_fst_of_descendsAlong
      (P := @Etale) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := q) (g := q)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance
  -- Since q is Etale and Surjective, singleton q is a covering sieve in etaleTopology
  have hcov : Sieve.generate (Presieve.singleton q) ∈ Scheme.etaleTopology (Spec K₀_cat) := by
    let V : Scheme.Cover (Scheme.precoverage @Etale) (Spec K₀_cat) :=
      Scheme.Cover.mkOfCovers (Spec K₀_cat) (fun _ : Spec K₀_cat ↦ Spec K) (fun _ ↦ q)
        (fun x ↦ ⟨x, q.surjective x⟩) (fun _ ↦ hq_etale)
    have hV : Sieve.ofArrows V.X V.f ∈ Scheme.etaleTopology (Spec K₀_cat) :=
      V.mem_grothendieckTopology
    refine Scheme.etaleTopology.superset_covering ?_ hV
    rintro W g ⟨_, h, _, ⟨_⟩, rfl⟩
    exact ⟨Spec K, h, q, Presieve.singleton.mk, rfl⟩
  have hsheaf_q : Presieve.IsSheafFor F (Presieve.singleton q) :=
    ((isSheaf_iff_isSheaf_of_type _ _).mp hSheaf).isSheafFor (Presieve.singleton q) hcov
  -- Apply sheaf condition to yonedaEquiv π_η
  obtain ⟨x₀, hx₀, _⟩ := (Presieve.isSheafFor_singleton.mp hsheaf_q) (yonedaEquiv π_η) (by
    intro Z u₁ u₂ hu
    let lift_u : Z ⟶ pullback q q := pullback.lift u₁ u₂ hu
    have h1 : lift_u ≫ eQQ.hom ≫ q₁ = u₁ := by rw [heQQ_fst]; exact pullback.lift_fst u₁ u₂ hu
    have h2 : lift_u ≫ eQQ.hom ≫ q₂ = u₂ := by rw [heQQ_snd]; exact pullback.lift_snd u₁ u₂ hu
    have hcomm_u : yoneda.map u₁ ≫ π_η = yoneda.map u₂ ≫ π_η := by
      rw [← h1, ← h2]
      simp only [yoneda.map_comp, Category.assoc, hq_comm]
    have hye := congrArg yonedaEquiv hcomm_u
    simpa [yonedaEquiv_naturality] using hye)
  let h₀ : yoneda.obj (Spec K₀_cat) ⟶ F := yonedaEquiv.symm x₀
  have hh₀ : yoneda.map q ≫ h₀ = π_η := by
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality]
    simpa [h₀] using hx₀
  -- Lift h₀ to s : Spec K₀_cat ⟶ Y using Epi π
  obtain ⟨s, hs⟩ := exists_lift_of_epi π h₀
  -- Show s maps the unique point of Spec K₀_cat to η
  have hqs_π : yoneda.map (q ≫ s) ≫ π = yoneda.map iη ≫ π := by
    rw [yoneda.map_comp, Category.assoc, hs, hh₀]
  let σ : Spec K ⟶ R := schemeHomOfYoneda
    (pullback.lift (yoneda.map iη) (yoneda.map (q ≫ s)) hqs_π.symm ≫ eR.inv)
  have hσ1 : σ ≫ p₁ = iη := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, σ, p₁, yoneda_map_schemeHomOfYoneda,
      Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  have hσ2 : σ ≫ p₂ = q ≫ s := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, σ, p₂, yoneda_map_schemeHomOfYoneda,
      Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
  have hs_base : ∀ z : Spec K₀_cat, s.base z = η := by
    intro z
    let ptK : Spec K := (⊥ : PrimeSpectrum K)
    have hpt : z = q.base ptK := Subsingleton.elim _ _
    rw [hpt, ← Scheme.Hom.comp_apply, ← hσ2, Scheme.Hom.comp_apply]
    have hp1 : p₁.base (σ.base ptK) = η := by
      rw [← Scheme.Hom.comp_apply, hσ1]
      exact Scheme.fromSpecResidueField_apply η ptK
    exact p1_eq_genericPoint_of_p2_eq p₂ p₁ hp1
  obtain ⟨t, ht⟩ := factor_through_fromSpecResidueField s hs_base
  -- Now compare 𝟙 (Spec K) and q ≫ t via R_η
  have hqt_π : yoneda.map (𝟙 (Spec K)) ≫ π_η = yoneda.map (q ≫ t) ≫ π_η := by
    rw [yoneda.map_id, Category.id_comp]
    dsimp [π_η]
    rw [← Category.assoc, ← yoneda.map_comp, Category.assoc, ht]
    exact hqs_π.symm
  let σ' : Spec K ⟶ R_η := schemeHomOfYoneda
    (pullback.lift (yoneda.map (𝟙 (Spec K))) (yoneda.map (q ≫ t)) hqt_π ≫ e_η.inv)
  have hσ'1 : σ' ≫ q₁ = 𝟙 (Spec K) := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_id, σ', q₁, yoneda_map_schemeHomOfYoneda,
      Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  have hσ'2 : σ' ≫ q₂ = q ≫ t := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, σ', q₂, yoneda_map_schemeHomOfYoneda,
      Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
  -- Extract ring homs t♯ : K →+* K₀ and σ'♯ : A →+* K
  let t_ring : K ⟶ K₀_cat := Spec.preimage t
  have ht_spec : Spec.map t_ring = t := Spec.map_preimage t
  let σ'_ring : A ⟶ K := σ'.appTop ≫ (Scheme.ΓSpecIso K).hom
  have hσ'f1 : ∀ a : K, σ'_ring.hom (f₁ a) = a := by
    intro a
    have h : f₁_cat ≫ σ'_ring = 𝟙 K := by
      dsimp [f₁_cat, σ'_ring]
      rw [Category.assoc, ← Scheme.Hom.comp_appTop_assoc, hσ'1]
      simp
    exact ConcreteCategory.congr_hom h a
  have hσ'f2 : ∀ b : K, σ'_ring.hom (f₂ b) = (t_ring.hom b : K) := by
    intro b
    have h : f₂_cat ≫ σ'_ring = t_ring ≫ q_ring := by
      apply Spec.map_injective
      rw [Spec.map_comp (f := f₂_cat), Spec.map_comp (f := t_ring), ht_spec]
      change Spec.map σ'_ring ≫ Spec.map f₂_cat = q ≫ t
      rw [← hq2_spec, ← Category.assoc]
      have hσ' : Spec.map σ'_ring ≫ eR_η.inv = σ' := by
        rw [Iso.comp_inv_eq]
        dsimp [σ'_ring, eR_η, Scheme.isoSpec]
        rw [Spec.map_comp, SpecMap_ΓSpecIso_hom, ← Scheme.toSpecΓ_naturality]
      rw [hσ', hσ'2]
    exact ConcreteCategory.congr_hom h b
  -- Deduce t_ring (c) = c for all c ∈ K₀, hence K = K₀, hence f₁ = f₂
  have hf12 : f₁ = f₂ := by
    ext x
    have hfix : ∀ c : K₀, t_ring.hom c.1 = c := by
      intro c
      apply Subtype.ext
      have h1 := hσ'f1 c.1
      have h2 := hσ'f2 c.1
      rw [(hK₀ c.1).mp c.2] at h1
      rw [← h2, h1]
    have hx_eq : t_ring.hom (t_ring.hom x).1 = t_ring.hom x := hfix (t_ring.hom x)
    have htx : (t_ring.hom x).1 = x := (RingHom.injective t_ring.hom) hx_eq
    have hxmem : x ∈ K₀ := htx ▸ (t_ring.hom x).2
    exact (hK₀ x).mp hxmem
  -- Since f₁ = f₂ and φ : K ⊗[K₀] K ≃+* A is surjective, f₁ : K →+* A is bijective!
  have hf1_bij : Function.Bijective f₁ := by
    refine ⟨Function.LeftInverse.injective hε1, ?_⟩
    intro a
    obtain ⟨w, rfl⟩ := hφ_surj a
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul x y =>
      refine ⟨x * y, ?_⟩
      simp [φ, hf12, map_mul]
    | add u v ihu ihv =>
      obtain ⟨xu, hxu⟩ := ihu
      obtain ⟨xv, hxv⟩ := ihv
      exact ⟨xu + xv, by rw [map_add, map_add, hxu, hxv]⟩
  have : IsIso f₁_cat := (ConcreteCategory.isIso_iff_bijective f₁_cat).mpr hf1_bij
  have : IsIso q₁ := by
    have hq1_eq : q₁ = eR_η.hom ≫ Spec.map f₁_cat := by
      rw [← hq1_spec, Iso.hom_inv_id_assoc]
    rw [hq1_eq]
    infer_instance
  -- Therefore R_η has a unique point!
  have : Subsingleton R_η := (Scheme.homeoOfIso (asIso q₁)).injective.subsingleton
  -- Conclude that any r : R with p₁ r = η satisfies r = Δ η
  intro r hr
  have hp2r : p₂.base r = η := p1_eq_genericPoint_of_p2_eq p₂ p₁ hr
  let r_pt : Spec (R.residueField r) ⟶ R := R.fromSpecResidueField r
  have hr1_base : ∀ z, (r_pt ≫ p₁).base z = η := by
    intro z
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hr]
  have hr2_base : ∀ z, (r_pt ≫ p₂).base z = η := by
    intro z
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hp2r]
  obtain ⟨u₁, hu₁⟩ := factor_through_fromSpecResidueField (r_pt ≫ p₁) hr1_base
  obtain ⟨u₂, hu₂⟩ := factor_through_fromSpecResidueField (r_pt ≫ p₂) hr2_base
  have hu_π : yoneda.map u₁ ≫ π_η = yoneda.map u₂ ≫ π_η := by
    dsimp [π_η]
    rw [← Category.assoc, ← yoneda.map_comp, hu₁, ← Category.assoc, ← yoneda.map_comp, hu₂,
      yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc]
    congr 1
    simp [p₁, p₂, yoneda_map_schemeHomOfYoneda, pullback.condition]
  let m : Spec (R.residueField r) ⟶ R_η := schemeHomOfYoneda
    (pullback.lift (yoneda.map u₁) (yoneda.map u₂) hu_π ≫ e_η.inv)
  let j_η : R_η ⟶ R := schemeHomOfYoneda
    (pullback.lift (yoneda.map (q₁ ≫ iη)) (yoneda.map (q₂ ≫ iη)) (by
      rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc]
      exact hq_comm) ≫ eR.inv)
  have hjm : m ≫ j_η = r_pt := by
    apply yoneda.map_injective
    apply (cancel_mono eR.hom).mp
    apply pullback.hom_ext
    · simp only [yoneda.map_comp, Category.assoc, j_η, yoneda_map_schemeHomOfYoneda,
        Iso.inv_hom_id_assoc, pullback.lift_fst]
      rw [← yoneda.map_comp_assoc, ← Category.assoc, ← yoneda.map_comp]
      have h1 : m ≫ q₁ = u₁ := by
        apply yoneda.map_injective
        simp only [yoneda.map_comp, m, q₁, yoneda_map_schemeHomOfYoneda,
          Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
      rw [h1, hu₁]
      simp [p₁, yoneda_map_schemeHomOfYoneda]
    · simp only [yoneda.map_comp, Category.assoc, j_η, yoneda_map_schemeHomOfYoneda,
        Iso.inv_hom_id_assoc, pullback.lift_snd]
      rw [← yoneda.map_comp_assoc, ← Category.assoc, ← yoneda.map_comp]
      have h2 : m ≫ q₂ = u₂ := by
        apply yoneda.map_injective
        simp only [yoneda.map_comp, m, q₂, yoneda_map_schemeHomOfYoneda,
          Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
      rw [h2, hu₂]
      simp [p₂, yoneda_map_schemeHomOfYoneda]
  have hjΔ : Δ_η ≫ j_η = iη ≫ Δ := by
    apply yoneda.map_injective
    apply (cancel_mono eR.hom).mp
    apply pullback.hom_ext
    · simp only [yoneda.map_comp, Category.assoc, j_η, Δ, yoneda_map_schemeHomOfYoneda,
        Iso.inv_hom_id_assoc, pullback.lift_fst, Category.comp_id]
      rw [← yoneda.map_comp_assoc, hΔq1]
      simp
    · simp only [yoneda.map_comp, Category.assoc, j_η, Δ, yoneda_map_schemeHomOfYoneda,
        Iso.inv_hom_id_assoc, pullback.lift_snd, Category.comp_id]
      rw [← yoneda.map_comp_assoc, hΔq2]
      simp
  let ptR : Spec (R.residueField r) := (⊥ : PrimeSpectrum (R.residueField r))
  let ptK : Spec K := (⊥ : PrimeSpectrum K)
  have hpt_eq : m.base ptR = Δ_η.base ptK := Subsingleton.elim _ _
  calc r = r_pt.base ptR := (Scheme.fromSpecResidueField_apply r ptR).symm
    _ = j_η.base (m.base ptR) := by rw [← hjm]; rfl
    _ = j_η.base (Δ_η.base ptK) := by rw [hpt_eq]
    _ = Δ.base (iη.base ptK) := by
      rw [← Scheme.Hom.comp_apply, hjΔ, Scheme.Hom.comp_apply]
    _ = Δ.base η := by rw [Scheme.fromSpecResidueField_apply]

/-- Helper: pullback of `yoneda.map ι ≫ π` against `h` is étale over `T` when `ι` is an
open immersion and pullbacks of `π` are étale. -/
lemma etale_snd_comp_openImmersion
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)]
    (hRep : HasRepresentableSchemePullbacks F)
    {Y U : Scheme.{u}} (π : yoneda.obj Y ⟶ F) (ι : U ⟶ Y) [IsOpenImmersion ι]
    (hEtale : ∀ (T : Scheme.{u}) (h : yoneda.obj T ⟶ F) (P' : Scheme.{u})
      (e : yoneda.obj P' ≅ pullback π h),
      Etale (schemeHomOfYoneda (e.hom ≫ pullback.snd π h)))
    (T : Scheme.{u}) (h : yoneda.obj T ⟶ F)
    (P : Scheme.{u}) (e : yoneda.obj P ≅ pullback (yoneda.map ι ≫ π) h) :
    Etale (schemeHomOfYoneda (e.hom ≫ pullback.snd (yoneda.map ι ≫ π) h)) := by
  obtain ⟨Q, ⟨eQ⟩⟩ := hRep Y T π h
  let q₁ : Q ⟶ Y := schemeHomOfYoneda (eQ.hom ≫ pullback.fst π h)
  let q₂ : Q ⟶ T := schemeHomOfYoneda (eQ.hom ≫ pullback.snd π h)
  have : Etale q₂ := hEtale T h Q eQ
  let PB := pullback ι q₁
  have hPB_pb : IsPullback (yoneda.map (pullback.fst ι q₁))
      (yoneda.map (pullback.snd ι q₁ ≫ q₂)) (yoneda.map ι ≫ π) h := by
    have h1 : IsPullback (yoneda.map (pullback.fst ι q₁)) (yoneda.map (pullback.snd ι q₁))
        (yoneda.map ι) (yoneda.map q₁) := (IsPullback.of_hasPullback ι q₁).map yoneda
    have h2 : IsPullback (yoneda.map q₁) (yoneda.map q₂) π h := by
      have hpb := IsPullback.of_hasPullback π h
      have hq1 : yoneda.map q₁ = eQ.hom ≫ pullback.fst π h := yoneda_map_schemeHomOfYoneda _
      have hq2 : yoneda.map q₂ = eQ.hom ≫ pullback.snd π h := yoneda_map_schemeHomOfYoneda _
      rw [hq1, hq2]
      exact hpb.of_iso eQ.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp)
    rw [yoneda.map_comp]
    exact h1.paste_vert h2
  let iso : P ≅ PB :=
    Yoneda.fullyFaithful.preimageIso
      (e ≪≫ (hPB_pb.isoPullback).symm)
  have hfac : iso.hom ≫ pullback.snd ι q₁ ≫ q₂ =
      schemeHomOfYoneda (e.hom ≫ pullback.snd (yoneda.map ι ≫ π) h) := by
    apply yoneda.map_injective
    simp [iso, yoneda_map_schemeHomOfYoneda]
  rw [← hfac]
  infer_instance

/-- Step B: For every affine open `U ⟶ Y` in `Y.affineCover`, `yoneda.map ι_U ≫ π` is Mono. -/
lemma mono_affineCover_comp
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)]
    (hSheaf : Presheaf.IsSheaf Scheme.etaleTopology F)
    (hRep : HasRepresentableSchemePullbacks F)
    (hSep : IsSeparatedAlgebraicSpace F)
    (Y : Scheme.{u}) [IsIntegral Y] (π : yoneda.obj Y ⟶ F) [Epi π]
    (hEtale : ∀ (T : Scheme.{u}) (h : yoneda.obj T ⟶ F) (P' : Scheme.{u})
      (e : yoneda.obj P' ≅ pullback π h),
      Etale (schemeHomOfYoneda (e.hom ≫ pullback.snd π h)))
    (i : Y.affineCover.I₀) :
    Mono (yoneda.map (Y.affineCover.f i) ≫ π) := by
  let U : Scheme.{u} := Y.affineCover.X i
  let ιU : U ⟶ Y := Y.affineCover.f i
  let πU : yoneda.obj U ⟶ F := yoneda.map ιU ≫ π
  obtain ⟨RU, eRU, hClosedU⟩ := hSep U U πU πU
  let q₁ : RU ⟶ U := schemeHomOfYoneda (eRU.hom ≫ pullback.fst πU πU)
  let q₂ : RU ⟶ U := schemeHomOfYoneda (eRU.hom ≫ pullback.snd πU πU)
  have hq₂ : Etale q₂ := etale_snd_comp_openImmersion F hRep π ιU hEtale U πU RU eRU
  have hq₁ : Etale q₁ := by
    have h := etale_snd_comp_openImmersion F hRep π ιU hEtale U πU RU
      (eRU ≪≫ pullbackSymmetry πU πU)
    have heq : schemeHomOfYoneda ((eRU ≪≫ pullbackSymmetry πU πU).hom ≫ pullback.snd πU πU) =
        q₁ := by
      congr 1; simp
    rwa [heq] at h
  let ΔU : U ⟶ RU := schemeHomOfYoneda (pullback.lift (𝟙 _) (𝟙 _) rfl ≫ eRU.inv)
  have hΔ1 : ΔU ≫ q₁ = 𝟙 U := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_id, ΔU, q₁, yoneda_map_schemeHomOfYoneda,
      Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  have hΔ2 : ΔU ≫ q₂ = 𝟙 U := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_id, ΔU, q₂, yoneda_map_schemeHomOfYoneda,
      Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
  -- ΔU is Etale and Mono, hence IsOpenImmersion
  have : Etale ΔU := by
    have : Etale (ΔU ≫ q₁) := by rw [hΔ1]; infer_instance
    exact Etale.of_comp ΔU q₁
  have : Mono ΔU := mono_of_mono_fac hΔ1
  have : IsOpenImmersion ΔU := IsOpenImmersion.of_flat_of_mono ΔU
  -- Range of ΔU is closed in RU because U is affine (hence separated)
  have : U.IsSeparated := inferInstance
  have hΔ_closed : IsClosed (Set.range ΔU.base) := by
    let φ : RU ⟶ U ⨯ U := prod.lift q₁ q₂
    have hφ_Δ : ΔU ≫ φ = prod.lift (𝟙 U) (𝟙 U) := by
      apply prod.hom_ext <;> simp [φ, hΔ1, hΔ2]
    have hrange : Set.range ΔU.base = φ.base ⁻¹' Set.range (prod.lift (𝟙 U) (𝟙 U)).base := by
      ext r
      simp only [Set.mem_range, Set.mem_preimage]
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨u, by rw [← Scheme.Hom.comp_apply, hφ_Δ]⟩
      · rintro ⟨u, hu⟩
        refine ⟨u, ?_⟩
        apply φ.injective
        rw [← Scheme.Hom.comp_apply, hφ_Δ, hu]
    rw [hrange]
    exact (prod.lift (𝟙 U) (𝟙 U)).isClosedEmbedding.isClosed_range.preimage φ.continuous
  -- Show ΔU is surjective on points using generic_fiber_unique
  by_cases hUne : Nonempty U
  swap
  · have : IsEmpty U := not_nonempty_iff.mp hUne
    constructor
    intro X a b _
    ext T x
    have : IsEmpty T.unop := (a.app T x).base.hom.1.isEmpty
    exact isInitialOfIsEmpty.hom_ext _ _
  have : IsIntegral U := isIntegral_of_isOpenImmersion ιU
  obtain ⟨R, ⟨eR⟩⟩ := hRep Y Y π π
  let p₁ : R ⟶ Y := schemeHomOfYoneda (eR.hom ≫ pullback.fst π π)
  let p₂ : R ⟶ Y := schemeHomOfYoneda (eR.hom ≫ pullback.snd π π)
  let Δ : Y ⟶ R := schemeHomOfYoneda (pullback.lift (𝟙 _) (𝟙 _) rfl ≫ eR.inv)
  let j : RU ⟶ R := schemeHomOfYoneda
    (pullback.lift (yoneda.map (q₁ ≫ ιU)) (yoneda.map (q₂ ≫ ιU)) (by
      rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc]
      simp [q₁, q₂, πU, yoneda_map_schemeHomOfYoneda, pullback.condition]) ≫ eR.inv)
  have hj1 : j ≫ p₁ = q₁ ≫ ιU := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, j, p₁, yoneda_map_schemeHomOfYoneda, Category.assoc,
      Iso.inv_hom_id_assoc, pullback.lift_fst]
  have hj2 : j ≫ p₂ = q₂ ≫ ιU := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, j, p₂, yoneda_map_schemeHomOfYoneda, Category.assoc,
      Iso.inv_hom_id_assoc, pullback.lift_snd]
  have hjΔ : ΔU ≫ j = ιU ≫ Δ := by
    apply yoneda.map_injective
    apply (cancel_mono eR.hom).mp
    apply pullback.hom_ext
    · simp only [yoneda.map_comp, Category.assoc, j, Δ, yoneda_map_schemeHomOfYoneda,
        Iso.inv_hom_id_assoc, pullback.lift_fst, Category.comp_id]
      rw [← yoneda.map_comp_assoc, hΔ1]
      simp
    · simp only [yoneda.map_comp, Category.assoc, j, Δ, yoneda_map_schemeHomOfYoneda,
        Iso.inv_hom_id_assoc, pullback.lift_snd, Category.comp_id]
      rw [← yoneda.map_comp_assoc, hΔ2]
      simp
  have hj_inj : Function.Injective j.base := by
    have : Mono j := by
      constructor
      intro Z a b hab
      apply yoneda.map_injective
      apply (cancel_mono eRU.hom).mp
      apply pullback.hom_ext
      · have h1 : a ≫ q₁ ≫ ιU = b ≫ q₁ ≫ ιU := by
          rw [← hj1, ← Category.assoc, hab, Category.assoc]
        have h1' : a ≫ q₁ = b ≫ q₁ := (cancel_mono ιU).mp (by simpa [Category.assoc] using h1)
        simpa [q₁, yoneda_map_schemeHomOfYoneda] using congrArg yoneda.map h1'
      · have h2 : a ≫ q₂ ≫ ιU = b ≫ q₂ ≫ ιU := by
          rw [← hj2, ← Category.assoc, hab, Category.assoc]
        have h2' : a ≫ q₂ = b ≫ q₂ := (cancel_mono ιU).mp (by simpa [Category.assoc] using h2)
        simpa [q₂, yoneda_map_schemeHomOfYoneda] using congrArg yoneda.map h2'
    have : Etale j := by
      have : Etale p₁ := etale_fst_of_pullback π hEtale R eR
      have : Etale (j ≫ p₁) := by rw [hj1]; infer_instance
      exact Etale.of_comp j p₁
    have : IsOpenImmersion j := IsOpenImmersion.of_flat_of_mono j
    exact j.injective
  have hΔ_surj : Function.Surjective ΔU.base := by
    intro r
    have hgen : GeneralizingMap q₁.base := Flat.generalizingMap q₁
    have hspec : genericPoint U ⤳ q₁.base r := (genericPoint_spec U).specializes trivial
    obtain ⟨r₀, hr₀r, hr₀1⟩ := hgen hspec
    have hηU : ιU.base (genericPoint U) = genericPoint Y := genericPoint_eq_of_isOpenImmersion ιU
    have hp1_r0 : p₁.base (j.base r₀) = genericPoint Y := by
      rw [← Scheme.Hom.comp_apply, hj1, Scheme.Hom.comp_apply, hr₀1, hηU]
    have hjr0 : j.base r₀ = Δ.base (genericPoint Y) :=
      generic_fiber_unique F hSheaf hRep hSep Y π hEtale R eR (j.base r₀) hp1_r0
    have hr0_eq : r₀ = ΔU.base (genericPoint U) := by
      apply hj_inj
      rw [hjr0, ← hηU, ← Scheme.Hom.comp_apply, ← hjΔ, Scheme.Hom.comp_apply]
    have hmem : r₀ ∈ Set.range ΔU.base := ⟨genericPoint U, hr0_eq.symm⟩
    exact hr₀r.mem_closed hΔ_closed hmem
  have : IsIso ΔU := isIso_of_isOpenImmersion_of_opensRange_eq_top ΔU (by
    ext r
    simpa [Scheme.Hom.opensRange] using hΔ_surj r)
  have hq12 : q₁ = q₂ := by
    rw [← cancel_epi ΔU, hΔ1, hΔ2]
  -- Deduce Mono πU from q₁ = q₂
  constructor
  intro T a b hab
  have hl : pullback.lift a b hab ≫ pullback.fst πU πU =
      pullback.lift a b hab ≫ pullback.snd πU πU := by
    have hfst : eRU.hom ≫ pullback.fst πU πU = eRU.hom ≫ pullback.snd πU πU := by
      rw [← yoneda_map_schemeHomOfYoneda (eRU.hom ≫ pullback.fst πU πU),
        ← yoneda_map_schemeHomOfYoneda (eRU.hom ≫ pullback.snd πU πU)]
      exact congrArg yoneda.map hq12
    have heq : pullback.fst πU πU = pullback.snd πU πU := (cancel_epi eRU.hom).mp hfst
    rw [heq]
  rw [pullback.lift_fst, pullback.lift_snd] at hl
  exact hl

theorem main_proof :
    ∀ (F : Scheme.{u}ᵒᵖ ⥤ Type u)
      [HasPullbacks (Scheme.{u}ᵒᵖ ⥤ Type u)],
      IsAlgebraicSpace F →
        IsSeparatedAlgebraicSpace F →
          HasEtaleSchemeCoverSatisfying F IsIntegralNoetherianRegularSurface →
            IsRepresentableByScheme F := by
  intro F _ hAlg hSep hCover
  obtain ⟨hSheaf, hRep, _⟩ := hAlg
  obtain ⟨Y, π, hEpi, hEtale, hY⟩ := hCover
  have : IsIntegral Y := hY.1
  have : Epi π := hEpi
  -- F is a Zariski sheaf
  let Fzar : Sheaf Scheme.zariskiTopology.{u} (Type u) :=
    ⟨F, (isSheaf_iff_isSheaf_of_type _ _).mpr
      (Presieve.isSheaf_of_le F Scheme.zariskiTopology_le_etaleTopology
        ((isSheaf_iff_isSheaf_of_type _ _).mp hSheaf))⟩
  -- Family of affine opens of Y mapping into F
  let 𝒰 := Y.affineCover
  let f : (i : 𝒰.I₀) → yoneda.obj (𝒰.X i) ⟶ Fzar.1 := fun i ↦ yoneda.map (𝒰.f i) ≫ π
  -- Each f i is relatively representable by open immersions
  have hf : ∀ i, IsOpenImmersion.presheaf (f i) := by
    intro i
    have hmono_i : Mono (f i) :=
      mono_affineCover_comp F hSheaf hRep hSep Y π hEtale i
    apply MorphismProperty.relative.of_exists
    intro T g
    obtain ⟨P, ⟨e⟩⟩ := hRep (𝒰.X i) T (f i) g
    let p₁ : P ⟶ 𝒰.X i := schemeHomOfYoneda (e.hom ≫ pullback.fst (f i) g)
    let p₂ : P ⟶ T := schemeHomOfYoneda (e.hom ≫ pullback.snd (f i) g)
    have hp₂_etale : Etale p₂ :=
      etale_snd_comp_openImmersion F hRep π (𝒰.f i) hEtale T g P e
    have hp₂_mono : Mono p₂ := by
      have : Mono (e.hom ≫ pullback.snd (f i) g) := inferInstance
      have : Mono (yoneda.map p₂) := by
        rwa [yoneda_map_schemeHomOfYoneda]
      exact yoneda.mono_of_mono_map this
    have hp₂_open : IsOpenImmersion p₂ := IsOpenImmersion.of_flat_of_mono p₂
    refine ⟨P, yoneda.map p₁, p₂, ?_, hp₂_open⟩
    have hpb := IsPullback.of_hasPullback (f i) g
    rw [yoneda_map_schemeHomOfYoneda, yoneda_map_schemeHomOfYoneda]
    exact hpb.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  -- Sigma.desc f is locally surjective for the Zariski topology
  have hsurj_π : Presheaf.IsLocallySurjective Scheme.zariskiTopology π := by
    apply Presheaf.isLocallySurjective_of_surjective
    intro T
    exact (epi_iff_surjective (π.app T)).mp inferInstance
  have hsurj_cov : Presheaf.IsLocallySurjective Scheme.zariskiTopology
      (Sigma.desc (fun i : 𝒰.I₀ ↦ yoneda.map (𝒰.f i))) := by
    constructor
    intro T s
    have hmem : Sieve.pullback s (Sieve.ofArrows 𝒰.X 𝒰.f) ∈ Scheme.zariskiTopology T :=
      Scheme.zariskiTopology.pullback_stable s 𝒰.mem_grothendieckTopology
    refine Scheme.zariskiTopology.superset_covering ?_ hmem
    rintro W g ⟨_, h, _, ⟨i⟩, hfac⟩
    refine ⟨(Sigma.ι (fun i : 𝒰.I₀ ↦ yoneda.obj (𝒰.X i)) i).app (op W) h, ?_⟩
    have hcomp : ((Sigma.ι (fun i : 𝒰.I₀ ↦ yoneda.obj (𝒰.X i)) i) ≫
        Sigma.desc (fun i : 𝒰.I₀ ↦ yoneda.map (𝒰.f i))).app (op W) h =
        (yoneda.map (𝒰.f i)).app (op W) h := by
      rw [Sigma.ι_desc]
    change ((Sigma.ι (fun i : 𝒰.I₀ ↦ yoneda.obj (𝒰.X i)) i) ≫
        Sigma.desc (fun i : 𝒰.I₀ ↦ yoneda.map (𝒰.f i))).app (op W) h = g ≫ s
    rw [hcomp]
    exact hfac
  have hfac_desc : Sigma.desc f = Sigma.desc (fun i : 𝒰.I₀ ↦ yoneda.map (𝒰.f i)) ≫ π := by
    apply Sigma.hom_ext
    intro i
    simp [f]
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) := by
    rw [hfac_desc]
    infer_instance
  -- Conclude via Scheme.LocalRepresentability.yonedaIsoSheaf
  exact ⟨(Scheme.LocalRepresentability.glueData hf).glued,
    ⟨((sheafToPresheaf Scheme.zariskiTopology (Type u)).mapIso
      (Scheme.LocalRepresentability.yonedaIsoSheaf hf)).symm⟩⟩

end OMA.P_mo_437618

theorem OMA.solution : type_of% @OMA.S_mo_437618.main :=
  OMA.P_mo_437618.main_proof
