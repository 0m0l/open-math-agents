import OMAStatements.S_mo_96688

open OMA.S_mo_96688

namespace OMA.P_mo_96688

open TensorProduct CategoryTheory

theorem tensor_cond_iff {A : Type*} [CommRing A] {Q P2 P1 P0 M : Type*}
    [AddCommGroup Q] [Module A Q] [AddCommGroup P2] [Module A P2] [AddCommGroup P1] [Module A P1]
    [AddCommGroup P0] [Module A P0] [AddCommGroup M] [Module A M]
    (d2 : P2 →ₗ[A] P1) (d1 : P1 →ₗ[A] P0) (e : P0 →ₗ[A] M)
    (h21 : Function.Exact d2 d1) (h10 : Function.Exact d1 e) :
    (∀ t, d1.lTensor Q t = 0 → ∃ s, d2.lTensor Q s = t) ↔
      Function.Injective ((LinearMap.ker e).subtype.lTensor Q) := by
  set K := LinearMap.ker e
  let d1' : P1 →ₗ[A] K := d1.codRestrict K (fun p => by
    simp only [K, LinearMap.mem_ker]; exact h10.apply_apply_eq_zero p)
  have hd1 : K.subtype ∘ₗ d1' = d1 := rfl
  have hsurj : Function.Surjective d1' := by
    rintro ⟨y, hy⟩
    obtain ⟨p, hp⟩ := (h10 y).mp hy
    exact ⟨p, Subtype.ext hp⟩
  have hex : Function.Exact d2 d1' := by
    intro y
    rw [← h21 y]
    constructor
    · intro h
      have := congrArg Subtype.val h
      simpa [d1'] using this
    · intro h
      exact Subtype.ext (by simpa [d1'] using h)
  have key : ∀ t, d1.lTensor Q t = K.subtype.lTensor Q (d1'.lTensor Q t) := by
    intro t
    rw [← hd1, LinearMap.lTensor_comp]
    rfl
  constructor
  · intro H
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨t, rfl⟩ := LinearMap.lTensor_surjective Q hsurj u
    obtain ⟨s, rfl⟩ := H t (by rw [key, hu])
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hex.linearMap_comp_eq_zero]
    simp
  · intro H t ht
    rw [key, ← map_zero (K.subtype.lTensor Q)] at ht
    exact (lTensor_exact Q hex hsurj t).mp (H ht)

theorem inj_iff {A : Type*} [CommRing A] (I : Ideal A) {Q P0 M : Type*}
    [AddCommGroup Q] [Module A Q]
    [AddCommGroup P0] [Module A P0] [Module.Flat A P0] [AddCommGroup M] [Module A M]
    (q : A →ₗ[A] Q) (hq : Function.Exact I.subtype q) (hqs : Function.Surjective q)
    (K : Submodule A P0) (e : P0 →ₗ[A] M) (hK : Function.Exact K.subtype e)
    (he : Function.Surjective e) :
    Function.Injective (K.subtype.lTensor Q) ↔ Function.Injective (I.subtype.rTensor M) := by
  constructor
  · intro H
    rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
    exact lTensor_injective_of_exact_of_exact_of_rTensor_injective hK he hq hqs
      ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp H)
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)
  · intro H
    exact lTensor_injective_of_exact_of_exact_of_rTensor_injective hq hqs hK he H
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)

theorem inj_iff_freeLocus {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
    [Module.FinitePresentation A M] (x : Ideal A) [hx : x.IsMaximal] :
    Function.Injective (x.subtype.rTensor M) ↔
      (⟨x, hx.isPrime⟩ : PrimeSpectrum A) ∈ Module.freeLocus A M := by
  obtain ⟨n, K, eqv, hKfg⟩ := Module.FinitePresentation.exists_fin A M
  have : Module.Finite A K := Module.Finite.iff_fg.mpr hKfg
  let kk := x.ResidueField
  let R := Localization.AtPrime x
  let q : A →ₗ[A] kk := Algebra.linearMap A kk
  have hq : Function.Exact x.subtype q := by
    intro a
    rw [show q a = algebraMap A x.ResidueField a from rfl, Ideal.algebraMap_residueField_eq_zero]
    simp
  have hqs : Function.Surjective q := Ideal.algebraMap_residueField_surjective x
  let g : (Fin n → A) →ₗ[A] M := eqv.symm.toLinearMap ∘ₗ K.mkQ
  have hg : Function.Surjective g := eqv.symm.surjective.comp K.mkQ_surjective
  have hKg : Function.Exact K.subtype g := by
    intro y
    simp [g]
  rw [← inj_iff x q hq hqs K g hKg hg]
  rw [Module.mem_freeLocus_iff_tensor _ R]
  let f := K.subtype.baseChange R
  let gR := g.baseChange R
  have hex : Function.Exact f gR := by
    have := lTensor_exact R hKg hg
    simpa [f, gR, Function.Exact, LinearMap.baseChange_eq_ltensor] using this
  have hsur : Function.Surjective gR := by
    have := LinearMap.lTensor_surjective R hg
    simpa [gR, LinearMap.baseChange_eq_ltensor] using this
  have hfinj : Function.Injective f := by
    have := Module.Flat.lTensor_preserves_injective_linearMap (M := R) _ K.subtype_injective
    simpa [f, LinearMap.baseChange_eq_ltensor] using this
  have hT : ∀ t : kk ⊗[R] (R ⊗[A] K),
      AlgebraTensorModule.cancelBaseChange A R R kk (Fin n → A) (f.lTensor kk t) =
        K.subtype.lTensor kk (AlgebraTensorModule.cancelBaseChange A R R kk K t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | tmul r m => simp [f]
      | add u v hu hv => simp_all [tmul_add]
    | add u v hu hv => simp_all
  have htr : Function.Injective (f.lTensor kk) ↔ Function.Injective (K.subtype.lTensor kk) := by
    have : ⇑(f.lTensor kk) = (AlgebraTensorModule.cancelBaseChange A R R kk (Fin n → A)).symm ∘
        ⇑(K.subtype.lTensor kk) ∘ (AlgebraTensorModule.cancelBaseChange A R R kk K) := by
      funext t
      simp [← hT]
    rw [this, EquivLike.comp_injective, EquivLike.injective_comp]
  rw [← htr]
  constructor
  · intro H
    exact Module.free_of_lTensor_residueField_injective f gR hsur hex H
  · intro hfree
    obtain ⟨s, hs⟩ := Module.projective_lifting_property gR LinearMap.id hsur
    let φ : (R ⊗[A] (Fin n → A)) →ₗ[R] LinearMap.range f :=
      (LinearMap.id - s ∘ₗ gR).codRestrict (LinearMap.range f) (fun y => by
        rw [← hex.linearMap_ker_eq, LinearMap.mem_ker]
        have := congrArg (fun h => h (gR y)) hs
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
        simp [this])
    let l' := (LinearEquiv.ofInjective f hfinj).symm.toLinearMap ∘ₗ φ
    apply (IsLocalRing.split_injective_iff_lTensor_residueField_injective f).mp
    refine ⟨l', LinearMap.ext fun z => ?_⟩
    apply hfinj
    have h1 : (φ (f z) : R ⊗[A] (Fin n → A)) = f z := by
      simp [φ, hex.apply_apply_eq_zero]
    simp only [l', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    rw [← LinearEquiv.ofInjective_apply (h := hfinj), LinearEquiv.apply_symm_apply, h1]

end OMA.P_mo_96688

theorem OMA.solution : type_of% @OMA.S_mo_96688.main := by
  intro k _ _ _ A _ _ _ M _ _ _
  refine ⟨PrimeSpectrum.vanishingIdeal (Module.freeLocus A M)ᶜ, fun x => ?_⟩
  have hxm : x.asIdeal.IsMaximal := x.isMaximal
  have hclosed : IsClosed (Module.freeLocus A M)ᶜ := Module.isOpen_freeLocus.isClosed_compl
  have hz : PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal (Module.freeLocus A M)ᶜ :
      Set A) = (Module.freeLocus A M)ᶜ := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hclosed.closure_eq]
  have h1 : (PrimeSpectrum.vanishingIdeal (Module.freeLocus A M)ᶜ ≤ x.asIdeal) ↔
      (⟨x.asIdeal, hxm.isPrime⟩ : PrimeSpectrum A) ∉ Module.freeLocus A M := by
    rw [← Set.mem_compl_iff]
    conv_rhs => rw [← hz]
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  rw [h1, not_iff_not, ← OMA.P_mo_96688.inj_iff_freeLocus x.asIdeal]
  let P := CategoryTheory.projectiveResolution (ModuleCat.of A M)
  have : Module.Projective A (P.complex.X 0) :=
    (IsProjective.iff_projective (R := A) (P.complex.X 0)).mpr (P.projective 0)
  let e : (P.complex.X 0) →ₗ[A] M := (P.π.f 0).hom
  have he : Function.Surjective e := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have h10 : Function.Exact (P.complex.d 1 0).hom e := by
    have hS := CategoryTheory.ShortComplex.exact_of_g_is_cokernel
      (CategoryTheory.ShortComplex.mk _ _ P.complex_d_comp_π_f_zero) P.isColimitCokernelCofork
    rw [CategoryTheory.ShortComplex.moduleCat_exact_iff_range_eq_ker] at hS
    exact LinearMap.exact_iff.mpr hS.symm
  have h21 : Function.Exact (P.complex.d 2 1).hom (P.complex.d 1 0).hom := by
    have hS := P.exact_succ 0
    rw [CategoryTheory.ShortComplex.moduleCat_exact_iff_range_eq_ker] at hS
    exact LinearMap.exact_iff.mpr hS.symm
  rw [← OMA.P_mo_96688.inj_iff x.asIdeal x.asIdeal.mkQ (LinearMap.exact_subtype_mkQ _)
    (Submodule.mkQ_surjective _) (LinearMap.ker e) e (LinearMap.exact_subtype_ker_map e) he]
  rw [← OMA.P_mo_96688.tensor_cond_iff _ _ e h21 h10]
  refine ((P.isoLeftDerivedObj ((CategoryTheory.MonoidalCategory.tensoringLeft (ModuleCat A)).obj
    (ModuleCat.of A (A ⧸ x.asIdeal))) 1).isZero_iff).trans ?_
  rw [HomologicalComplex.homologyFunctor_obj, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    CategoryTheory.ShortComplex.moduleCat_exact_iff]
  rfl
