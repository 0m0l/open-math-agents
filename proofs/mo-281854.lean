import OMAStatements.S_mo_281854

open CategoryTheory Abelian Limits
open scoped TensorProduct
open OMA.S_mo_281854

namespace MO281854Proof

/-! ## Part 1: Homological Algebra Engine (Hilbert Syzygy, Rees Ext-Shifting, Gorenstein Transfer) -/

/-- Ring-isomorphism invariance of `IsGorensteinLocal`. -/
lemma isGorensteinLocal_of_ringEquiv {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) (h : IsGorensteinLocal A) : IsGorensteinLocal B := by
  rcases h with ⟨hNoeth, hLoc, d, hd⟩
  have hNoethB : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  have hLocB : IsLocalRing B := e.isLocalRing
  refine ⟨hNoethB, hLocB, d, ?_⟩
  have : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  have : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
  let se : ModuleCat.of A A ≃ₛₗ[e.toRingHom] ModuleCat.of B B :=
    { toAddEquiv := e.toAddEquiv
      map_smul' := fun r x => e.map_mul r x }
  exact (ModuleCat.hasInjectiveDimensionLE_iff_of_semiLinearEquiv e se d).mp hd

/-- Ring-isomorphism invariance of `IsGorensteinRing`. -/
lemma isGorensteinRing_of_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (h : IsGorensteinRing R) : IsGorensteinRing S := by
  intro Q
  have hP : IsGorensteinLocal (Localization.AtPrime (Q.asIdeal.comap e)) :=
    h ⟨Q.asIdeal.comap e, Q.isPrime.comap e.toRingHom⟩
  let eLoc : Localization.AtPrime (Q.asIdeal.comap e) ≃+*
      Localization.AtPrime Q.asIdeal :=
    IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime (Q.asIdeal.comap e)) (Localization.AtPrime Q.asIdeal)
      e (e.map_primeCompl_comap_eq Q.asIdeal)
  exact isGorensteinLocal_of_ringEquiv eLoc hP

/-- If a Noetherian ring `A` has finite self-injective dimension, then `A` is a Gorenstein ring. -/
lemma isGorensteinRing_of_hasInjectiveDimensionLE {A : Type} [CommRing A] [IsNoetherianRing A]
    {d : ℕ} (hd : HasInjectiveDimensionLE (ModuleCat.of A A) d) : IsGorensteinRing A := by
  intro P
  have : P.asIdeal.IsPrime := P.isPrime
  refine ⟨IsLocalization.isNoetherianRing P.asIdeal.primeCompl _ inferInstance, inferInstance, d, ?_⟩
  have hloc : HasInjectiveDimensionLE
      ((ModuleCat.of A A).localizedModule P.asIdeal.primeCompl) d :=
    ModuleCat.localizedModule_hasInjectiveDimensionLE d P.asIdeal.primeCompl (ModuleCat.of A A)
  let e1 : ((ModuleCat.of A A).localizedModule P.asIdeal.primeCompl) ≃ₗ[Localization.AtPrime P.asIdeal]
      LocalizedModule P.asIdeal.primeCompl A :=
    Shrink.linearEquiv (Localization.AtPrime P.asIdeal) _
  let e2 : LocalizedModule P.asIdeal.primeCompl A ≃ₗ[Localization.AtPrime P.asIdeal]
      Localization.AtPrime P.asIdeal :=
    LinearEquiv.extendScalarsOfIsLocalization P.asIdeal.primeCompl (Localization.AtPrime P.asIdeal)
      (IsLocalizedModule.iso P.asIdeal.primeCompl
        (Algebra.linearMap A (Localization.AtPrime P.asIdeal))).symm
  exact (ModuleCat.hasInjectiveDimensionLE_iff_of_linearEquiv (e1.trans e2) d).mp hloc

/-- If `Localization S` is a Gorenstein ring and `P` is disjoint from `S`, then `R_P` is Gorenstein. -/
lemma isGorensteinLocal_atPrime_of_localization {R : Type} [CommRing R]
    (S : Submonoid R) (hS : IsGorensteinRing (Localization S))
    (P : PrimeSpectrum R) (hdisj : Disjoint (S : Set R) (P.asIdeal : Set R)) :
    IsGorensteinLocal (Localization.AtPrime P.asIdeal) := by
  have : P.asIdeal.IsPrime := P.isPrime
  let Q : Ideal (Localization S) := P.asIdeal.map (algebraMap R (Localization S))
  have hQp : Q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint S _ P.asIdeal P.isPrime hdisj
  have : Q.IsPrime := hQp
  have hunder : Ideal.comap (algebraMap R (Localization S)) Q = P.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint S (Localization S) P.isPrime hdisj
  have hpc : (Ideal.comap (algebraMap R (Localization S)) Q).primeCompl = P.asIdeal.primeCompl := by
    ext x; simp [Ideal.primeCompl, hunder]
  have : IsLocalization P.asIdeal.primeCompl (Localization.AtPrime Q) := by
    have h1 : IsLocalization (Ideal.comap (algebraMap R (Localization S)) Q).primeCompl
        (Localization.AtPrime Q) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        S (Localization.AtPrime Q) Q
    rwa [hpc] at h1
  let e : Localization.AtPrime Q ≃+* Localization.AtPrime P.asIdeal :=
    (IsLocalization.algEquiv P.asIdeal.primeCompl
      (Localization.AtPrime Q) (Localization.AtPrime P.asIdeal)).toRingEquiv
  exact isGorensteinLocal_of_ringEquiv e (hS ⟨Q, hQp⟩)

/-! ### Global Dimension and Hilbert's Syzygy Theorem -/

/-- Every `A`-module in `Type 0` has projective dimension `≤ d`. -/
def HasGlobalDimLE (A : Type) [CommRing A] (d : ℕ) : Prop :=
  ∀ M : ModuleCat.{0} A, HasProjectiveDimensionLE M d

lemma hasInjectiveDimensionLE_of_hasGlobalDimLE {A : Type} [CommRing A] {d : ℕ}
    (h : HasGlobalDimLE A d) (X : ModuleCat.{0} A) : HasInjectiveDimensionLE X d := by
  refine HasInjectiveDimensionLT.mk fun i hi Y e => ?_
  have : HasProjectiveDimensionLE Y d := h Y
  exact Ext.eq_zero_of_hasProjectiveDimensionLT e (d + 1) hi

lemma hasGlobalDimLE_of_ringEquiv {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) {d : ℕ} (h : HasGlobalDimLE A d) : HasGlobalDimLE B d := by
  intro M
  let M' : ModuleCat.{0} A := (ModuleCat.restrictScalars e.toRingHom).obj M
  have : HasProjectiveDimensionLE M' d := h M'
  have : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  have : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
  let se : M' ≃ₛₗ[e.toRingHom] M :=
    { toAddEquiv := AddEquiv.refl _
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e se d

lemma hasGlobalDimLE_field (k : Type) [Field k] : HasGlobalDimLE k 0 := by
  intro M
  rw [← projective_iff_hasProjectiveDimensionLE_zero]
  have : Module.Free k M := Module.Free.of_divisionRing k M
  have : Module.Projective k M := Module.Projective.of_free
  exact (IsProjective.iff_projective (R := k) M).mp inferInstance

lemma hasGlobalDimLE_localization {A : Type} [CommRing A] (S : Submonoid A) {d : ℕ}
    (h : HasGlobalDimLE A d) : HasGlobalDimLE (Localization S) d := by
  intro M
  let _ : Module A M := Module.compHom M (algebraMap A (Localization S))
  have : IsScalarTower A (Localization S) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let M0 : ModuleCat.{0} A := ModuleCat.of A M
  have : HasProjectiveDimensionLE M0 d := h M0
  have : HasProjectiveDimensionLE (M0.localizedModule S) d :=
    ModuleCat.localizedModule_hasProjectiveDimensionLE d S M0
  have hisLoc : IsLocalizedModule S (LinearMap.id : M0 →ₗ[A] M) := by
    refine ⟨fun s => ?_, fun m => ⟨⟨m, 1⟩, by simp⟩, fun {m₁ m₂} hm => ⟨1, by simpa using hm⟩⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization S) s
    let ui : Localization S := ↑(u⁻¹)
    refine ⟨⟨Module.toModuleEnd A M0 (s : A),
      { toFun := fun m => ui • m
        map_add' := fun _ _ => smul_add _ _ _
        map_smul' := fun a m => by
          change ui • (algebraMap A (Localization S) a • m) =
            algebraMap A (Localization S) a • (ui • m)
          rw [smul_smul, smul_smul, mul_comm] },
      LinearMap.ext fun m => by
        change algebraMap A (Localization S) (s : A) • (ui • m) = m
        rw [← hu, smul_smul]; exact (congrArg (· • m) (Units.mul_inv u)).trans (one_smul _ m),
      LinearMap.ext fun m => by
        change ui • (algebraMap A (Localization S) (s : A) • m) = m
        rw [← hu, smul_smul]; exact (congrArg (· • m) (Units.inv_mul u)).trans (one_smul _ m)⟩, rfl⟩
  let e1 : (M0.localizedModule S) ≃ₗ[Localization S] LocalizedModule S M0 :=
    Shrink.linearEquiv (Localization S) _
  let e2 : LocalizedModule S M0 ≃ₗ[Localization S] M :=
    LinearEquiv.extendScalarsOfIsLocalization S (Localization S)
      (IsLocalizedModule.iso S (LinearMap.id : M0 →ₗ[A] M))
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv (e1.trans e2) d

/-- `Polynomial A ⊗[A] (I →₀ A) ≃ₗ[Polynomial A] (I →₀ Polynomial A)`. -/
noncomputable def polyTensorFinsuppEquiv (A : Type) [CommRing A] (I : Type) :
    (Polynomial A ⊗[A] (I →₀ A)) ≃ₗ[Polynomial A] (I →₀ Polynomial A) := by
  let b : (Polynomial A) →ₗ[A] (I →₀ A) →ₗ[A] (I →₀ Polynomial A) :=
    { toFun := fun p =>
        Finsupp.lsum A fun i =>
          { toFun := fun a => Finsupp.single i (p * Polynomial.C a)
            map_add' := fun a₁ a₂ => by rw [map_add, mul_add, Finsupp.single_add]
            map_smul' := fun r a => by
              change Finsupp.single i (p * Polynomial.C (r * a)) =
                r • Finsupp.single i (p * Polynomial.C a)
              rw [Finsupp.smul_single, map_mul, Polynomial.smul_eq_C_mul]
              congr 1; ring }
      map_add' := fun p₁ p₂ => Finsupp.lhom_ext' fun i => LinearMap.ext fun a => by
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lsum_single,
          LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, add_mul, Finsupp.single_add]
      map_smul' := fun r p => Finsupp.lhom_ext' fun i => LinearMap.ext fun a => by
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lsum_single,
          LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          Finsupp.smul_single, Polynomial.smul_eq_C_mul, mul_assoc] }
  let toF : (Polynomial A ⊗[A] (I →₀ A)) →ₗ[Polynomial A] (I →₀ Polynomial A) :=
    { toFun := TensorProduct.lift b
      map_add' := fun x y => map_add _ x y
      map_smul' := fun q x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
        | tmul p g =>
          induction g using Finsupp.induction_linear with
          | zero => simp
          | add g₁ g₂ h₁ h₂ =>
            rw [TensorProduct.tmul_add, smul_add, map_add, h₁, h₂, map_add, smul_add]
          | single i a =>
            change b (q * p) (Finsupp.single i a) = q • b p (Finsupp.single i a)
            simp only [b, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.lsum_single,
              Finsupp.smul_single, smul_eq_mul, mul_assoc] }
  let invF : (I →₀ Polynomial A) →ₗ[Polynomial A] (Polynomial A ⊗[A] (I →₀ A)) :=
    Finsupp.lsum (Polynomial A) fun i =>
      { toFun := fun p => p ⊗ₜ[A] Finsupp.single i (1 : A)
        map_add' := fun p₁ p₂ => TensorProduct.add_tmul p₁ p₂ _
        map_smul' := fun q p => rfl }
  have hinv_single : ∀ (i : I) (p : Polynomial A),
      invF (Finsupp.single i p) = p ⊗ₜ[A] Finsupp.single i (1 : A) := by
    intro i p; dsimp only [invF]; rw [Finsupp.lsum_single]; rfl
  have hto_single : ∀ (p : Polynomial A) (i : I) (a : A),
      toF (p ⊗ₜ[A] Finsupp.single i a) = Finsupp.single i (p * Polynomial.C a) := by
    intro p i a; simp [toF, b]
  have hleft : ∀ x, invF (toF x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | tmul p g =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
      | single i a =>
        rw [hto_single, hinv_single, mul_comm, ← Polynomial.smul_eq_C_mul,
          TensorProduct.smul_tmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hright : ∀ g, toF (invF g) = g := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single i p =>
      rw [hinv_single, hto_single, map_one, mul_one]
  exact LinearEquiv.ofLinearMap toF invF (LinearMap.ext hright) (LinearMap.ext hleft)

/-- Base change along `A → Polynomial A` preserves projective objects. -/
lemma polyTensor_projective {A : Type} [CommRing A]
    (N : ModuleCat.{0} A) [Projective N] :
    Projective (ModuleCat.of (Polynomial A) (Polynomial A ⊗[A] N)) := by
  have : Module.Projective A N := (IsProjective.iff_projective (R := A) N).mpr inferInstance
  let p : (N →₀ A) →ₗ[A] N := Finsupp.linearCombination A (id : N → N)
  have hp : Function.Surjective p := fun n => ⟨Finsupp.single n 1, by simp [p]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  have hfree : Module.Projective (Polynomial A) (Polynomial A ⊗[A] (N →₀ A)) :=
    Module.Projective.of_equiv (polyTensorFinsuppEquiv A N).symm
  have hcomp : (p.baseChange (Polynomial A)).comp (s.baseChange (Polynomial A)) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hs, LinearMap.baseChange_id]
  have hproj : Module.Projective (Polynomial A) (Polynomial A ⊗[A] N) :=
    Module.Projective.of_split (s.baseChange (Polynomial A)) (p.baseChange (Polynomial A)) hcomp
  exact (IsProjective.iff_projective (R := Polynomial A)
    (ModuleCat.of (Polynomial A) (Polynomial A ⊗[A] N))).mp hproj

/-- `Polynomial A ⊗[A] N` preserves `HasProjectiveDimensionLE` because `Polynomial A` is free over `A`. -/
lemma baseChange_polynomial_hasProjectiveDimensionLE {A : Type} [CommRing A]
    (d : ℕ) (N : ModuleCat.{0} A) [HasProjectiveDimensionLE N d] :
    HasProjectiveDimensionLE (ModuleCat.of (Polynomial A) (Polynomial A ⊗[A] N)) d := by
  induction d generalizing N with
  | zero =>
    have : Projective N := (projective_iff_hasProjectiveDimensionLE_zero N).mpr inferInstance
    rw [← projective_iff_hasProjectiveDimensionLE_zero]
    exact polyTensor_projective N
  | succ d ih =>
    let S := N.projectiveShortComplex
    have hS : S.ShortExact := ModuleCat.shortExact_projectiveShortComplex N
    have : Projective S.X₂ := (IsProjective.iff_projective (R := A) S.X₂).mp Module.Projective.of_free
    have : HasProjectiveDimensionLE S.X₁ d :=
      (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp inferInstance
    let fB : ModuleCat.of (Polynomial A) (Polynomial A ⊗[A] S.X₁) ⟶
        ModuleCat.of (Polynomial A) (Polynomial A ⊗[A] S.X₂) :=
      ModuleCat.ofHom (S.f.hom.baseChange (Polynomial A))
    let gB : ModuleCat.of (Polynomial A) (Polynomial A ⊗[A] S.X₂) ⟶
        ModuleCat.of (Polynomial A) (Polynomial A ⊗[A] S.X₃) :=
      ModuleCat.ofHom (S.g.hom.baseChange (Polynomial A))
    have hcomp : fB ≫ gB = 0 := by
      apply ModuleCat.hom_ext
      change (S.g.hom.baseChange (Polynomial A)).comp (S.f.hom.baseChange (Polynomial A)) = 0
      rw [← LinearMap.baseChange_comp]
      have h0 : S.g.hom.comp S.f.hom = 0 := by
        have := congrArg ModuleCat.Hom.hom S.zero; exact this
      rw [h0, LinearMap.baseChange_zero]
    let FS : ShortComplex (ModuleCat.{0} (Polynomial A)) := ShortComplex.mk fB gB hcomp
    have : Module.Flat A (Polynomial A) := Module.Flat.of_free
    have hexactS : Function.Exact S.f.hom S.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
    have hinjS : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
    have hsurjS : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
    have hFS : FS.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · exact Module.Flat.lTensor_exact (Polynomial A) hexactS
      · exact Module.Flat.lTensor_preserves_injective_linearMap S.f.hom hinjS
      · exact LinearMap.lTensor_surjective (Polynomial A) hsurjS
    have : Projective FS.X₂ := polyTensor_projective S.X₂
    have : HasProjectiveDimensionLE FS.X₁ d := ih S.X₁
    exact (hFS.hasProjectiveDimensionLT_X₃_iff d inferInstance).mpr inferInstance

/-- Helper equivalence `Polynomial A ⊗[A] M ≃ₗ[A] (ℕ →₀ M)` for Hilbert's Syzygy Theorem. -/
noncomputable def polyTensorEquivFinsupp (A : Type) [CommRing A]
    (M : Type) [AddCommGroup M] [Module A M] :
    (Polynomial A ⊗[A] M) ≃ₗ[A] (ℕ →₀ M) := by
  have hsum_apply : ∀ (p : Polynomial A) (m : M) (k : ℕ),
      (p.sum fun i a => Finsupp.single i (a • m)) k = p.coeff k • m := by
    intro p m k
    rw [Polynomial.sum_def, Finsupp.finsetSum_apply]
    by_cases hk : k ∈ p.support
    · rw [Finset.sum_eq_single k]
      · rw [Finsupp.single_eq_same]
      · intro i _ hi; exact Finsupp.single_eq_of_ne hi.symm
      · intro h; exact (h hk).elim
    · have hc : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      rw [hc, zero_smul]
      apply Finset.sum_eq_zero; intro i hi
      exact Finsupp.single_eq_of_ne (fun (h : k = i) => hk (h ▸ hi))
  let b : Polynomial A →ₗ[A] M →ₗ[A] (ℕ →₀ M) :=
    { toFun := fun p =>
        { toFun := fun m => p.sum fun k a => Finsupp.single k (a • m)
          map_add' := fun m₁ m₂ => by
            ext k
            simp only [Finsupp.coe_add, Pi.add_apply]
            rw [hsum_apply, hsum_apply, hsum_apply, smul_add]
          map_smul' := fun r m => by
            ext k
            simp only [RingHom.id_apply, Finsupp.coe_smul, Pi.smul_apply]
            rw [hsum_apply, hsum_apply, smul_comm] }
      map_add' := fun p₁ p₂ => by
        ext m k
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.coe_add,
          Pi.add_apply, hsum_apply, Polynomial.coeff_add, add_smul]
      map_smul' := fun r p => by
        ext m k
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          Finsupp.coe_smul, Pi.smul_apply, hsum_apply, Polynomial.coeff_smul, smul_assoc] }
  let toF : (Polynomial A ⊗[A] M) →ₗ[A] (ℕ →₀ M) := TensorProduct.lift b
  let invF : (ℕ →₀ M) →ₗ[A] (Polynomial A ⊗[A] M) :=
    Finsupp.lsum A fun k =>
      { toFun := fun m => (Polynomial.X ^ k : Polynomial A) ⊗ₜ[A] m
        map_add' := fun m₁ m₂ => TensorProduct.tmul_add _ _ _
        map_smul' := fun r m => by simp [TensorProduct.tmul_smul] }
  have hto_apply : ∀ (p : Polynomial A) (m : M) (k : ℕ),
      toF (p ⊗ₜ[A] m) k = p.coeff k • m := fun p m k => hsum_apply p m k
  have hleft : ∀ x, invF (toF x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | tmul p m =>
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
      | monomial k a =>
        have h1 : toF (Polynomial.monomial k a ⊗ₜ[A] m) = Finsupp.single k (a • m) := by
          ext j; rw [hto_apply, Polynomial.coeff_monomial]
          by_cases hkj : k = j
          · subst hkj; simp
          · rw [if_neg hkj, zero_smul, Finsupp.single_eq_of_ne (Ne.symm hkj)]
        rw [h1]
        have h2 : invF (Finsupp.single k (a • m)) =
            (Polynomial.X ^ k : Polynomial A) ⊗ₜ[A] (a • m) := by
          simp [invF]
        rw [h2, ← TensorProduct.smul_tmul, Polynomial.smul_eq_C_mul,
          Polynomial.C_mul_X_pow_eq_monomial]
  have hright : ∀ g, toF (invF g) = g := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single k m =>
      ext j
      have h1 : invF (Finsupp.single k m) = (Polynomial.X ^ k : Polynomial A) ⊗ₜ[A] m := by
        simp [invF]
      rw [h1, hto_apply, Polynomial.coeff_X_pow]
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [if_neg hjk, zero_smul, Finsupp.single_eq_of_ne hjk]
  exact LinearEquiv.ofLinearMap toF invF (LinearMap.ext hright) (LinearMap.ext hleft)

/-- Hilbert's Syzygy Theorem step: `gl.dim(A[X]) ≤ gl.dim(A) + 1`. -/
lemma hasGlobalDimLE_polynomial {A : Type} [CommRing A] {d : ℕ}
    (h : HasGlobalDimLE A d) : HasGlobalDimLE (Polynomial A) (d + 1) := by
  intro M
  let _ : Module A M := Module.compHom M (algebraMap A (Polynomial A))
  have : IsScalarTower A (Polynomial A) M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let M0 : ModuleCat.{0} A := ModuleCat.of A M
  let E : ModuleCat.{0} (Polynomial A) := ModuleCat.of (Polynomial A) (Polynomial A ⊗[A] M)
  have : HasProjectiveDimensionLE M0 d := h M0
  have : HasProjectiveDimensionLE E d := baseChange_polynomial_hasProjectiveDimensionLE d M0
  have : HasProjectiveDimensionLT E (d + 2) :=
    hasProjectiveDimensionLT_of_ge E (d + 1) (d + 2) (by omega)
  let b_ε : Polynomial A →ₗ[A] M →ₗ[A] M :=
    { toFun := fun p =>
        { toFun := fun m => p • (m : M)
          map_add' := fun m₁ m₂ => smul_add p m₁ m₂
          map_smul' := fun a m => by
            change p • (Polynomial.C a • (m : M)) = Polynomial.C a • (p • (m : M))
            rw [smul_smul, smul_smul, mul_comm] }
      map_add' := fun p₁ p₂ => LinearMap.ext fun m => add_smul p₁ p₂ m
      map_smul' := fun a p => LinearMap.ext fun m => by
        change (a • p) • (m : M) = a • (p • (m : M))
        rw [smul_assoc] }
  let ε_lin : (Polynomial A ⊗[A] M) →ₗ[Polynomial A] M :=
    { toFun := TensorProduct.lift b_ε
      map_add' := fun x y => map_add _ x y
      map_smul' := fun q x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
        | tmul p m =>
          change (q * p) • (m : M) = q • (p • (m : M))
          exact mul_smul q p m }
  let b_φ : Polynomial A →ₗ[A] M →ₗ[A] (Polynomial A ⊗[A] M) :=
    { toFun := fun p =>
        { toFun := fun m => (p * Polynomial.X) ⊗ₜ[A] m - p ⊗ₜ[A] ((Polynomial.X : Polynomial A) • (m : M))
          map_add' := fun m₁ m₂ => by
            simp only [smul_add, TensorProduct.tmul_add]; abel
          map_smul' := fun a m => by
            have hXc : (Polynomial.X : Polynomial A) • (a • (m : M)) =
                a • ((Polynomial.X : Polynomial A) • (m : M)) := by
              change (Polynomial.X : Polynomial A) • (Polynomial.C a • (m : M)) =
                Polynomial.C a • ((Polynomial.X : Polynomial A) • (m : M))
              rw [smul_smul, smul_smul, mul_comm]
            rw [hXc, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_sub]
            rfl }
      map_add' := fun p₁ p₂ => LinearMap.ext fun m => by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, add_mul,
          TensorProduct.add_tmul]
        abel
      map_smul' := fun a p => LinearMap.ext fun m => by
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          smul_mul_assoc, TensorProduct.smul_tmul', smul_sub] }
  let φ_lin : (Polynomial A ⊗[A] M) →ₗ[Polynomial A] (Polynomial A ⊗[A] M) :=
    { toFun := TensorProduct.lift b_φ
      map_add' := fun x y => map_add _ x y
      map_smul' := fun q x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]
        | tmul p m =>
          change ((q * p) * Polynomial.X) ⊗ₜ[A] m - (q * p) ⊗ₜ[A] _ =
            q • ((p * Polynomial.X) ⊗ₜ[A] m - p ⊗ₜ[A] _)
          rw [mul_assoc, smul_sub]
          rfl }
  have hcomp : ∀ x, ε_lin (φ_lin x) = 0 := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    | tmul p m =>
      simp only [φ_lin, ε_lin, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul,
        b_φ, b_ε, map_sub, mul_smul, sub_self]
  have hsurj : Function.Surjective ε_lin := fun m => ⟨1 ⊗ₜ[A] m, one_smul _ m⟩
  let eP := polyTensorEquivFinsupp A M
  have heP_tmul : ∀ (p : Polynomial A) (m : M) (k : ℕ), eP (p ⊗ₜ[A] m) k = p.coeff k • m := by
    intro p m k
    change (p.sum fun i a => Finsupp.single i (a • m)) k = p.coeff k • m
    rw [Polynomial.sum_def, Finsupp.finsetSum_apply]
    by_cases hk : k ∈ p.support
    · rw [Finset.sum_eq_single k]
      · rw [Finsupp.single_eq_same]
      · intro i _ hi; exact Finsupp.single_eq_of_ne hi.symm
      · intro h; exact (h hk).elim
    · have hc : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      rw [hc, zero_smul]
      apply Finset.sum_eq_zero; intro i hi
      exact Finsupp.single_eq_of_ne (fun (h : k = i) => hk (h ▸ hi))
  have heP_φ : ∀ (x : Polynomial A ⊗[A] M) (k : ℕ),
      eP (φ_lin x) (k + 1) = eP x k - (Polynomial.X : Polynomial A) • (eP x (k + 1) : M) := by
    intro x k
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ h₁ h₂ =>
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, smul_add, h₁, h₂]; abel
    | tmul p m =>
      change eP ((p * Polynomial.X) ⊗ₜ[A] m - p ⊗ₜ[A] ((Polynomial.X : Polynomial A) • (m : M))) (k + 1) = _
      rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, heP_tmul, heP_tmul, heP_tmul, heP_tmul,
        Polynomial.coeff_mul_X]
      congr 1
      change Polynomial.C (p.coeff (k + 1)) • ((Polynomial.X : Polynomial A) • (m : M)) =
        (Polynomial.X : Polynomial A) • (Polynomial.C (p.coeff (k + 1)) • (m : M))
      rw [smul_smul, smul_smul, mul_comm]
  have hinj : Function.Injective φ_lin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have hgne : eP x ≠ 0 := fun h0 => hne (eP.injective (by rwa [map_zero]))
    have hsup : (eP x).support.Nonempty := Finsupp.support_nonempty_iff.mpr hgne
    let N := (eP x).support.max' hsup
    have hN_ne : eP x N ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsup)
    have hN1_eq : eP x (N + 1) = 0 := by
      by_contra h1
      have hmem : N + 1 ∈ (eP x).support := Finsupp.mem_support_iff.mpr h1
      have hle : N + 1 ≤ N := Finset.le_max' _ _ hmem
      omega
    have h0 := congrArg (fun z => eP z (N + 1)) hx
    rw [map_zero, Finsupp.zero_apply, heP_φ, hN1_eq, smul_zero, sub_zero] at h0
    exact hN_ne h0
  have hexact : Function.Exact φ_lin ε_lin := by
    intro x
    constructor
    · intro hx
      have htelescope : ∀ (k : ℕ) (m : M),
          ∃ y : Polynomial A ⊗[A] M,
            φ_lin y = (Polynomial.X ^ k : Polynomial A) ⊗ₜ[A] m -
              (1 : Polynomial A) ⊗ₜ[A] ((Polynomial.X ^ k : Polynomial A) • m) := by
        intro k
        induction k with
        | zero => intro m; exact ⟨0, by simp⟩
        | succ k ih =>
          intro m
          obtain ⟨y, hy⟩ := ih ((Polynomial.X : Polynomial A) • m)
          refine ⟨(Polynomial.X ^ k : Polynomial A) ⊗ₜ[A] m + y, ?_⟩
          rw [map_add, hy]
          change ((Polynomial.X ^ k * Polynomial.X) ⊗ₜ[A] m -
              (Polynomial.X ^ k) ⊗ₜ[A] ((Polynomial.X : Polynomial A) • m)) +
            ((Polynomial.X ^ k) ⊗ₜ[A] ((Polynomial.X : Polynomial A) • m) -
              (1 : Polynomial A) ⊗ₜ[A] ((Polynomial.X ^ k : Polynomial A) • ((Polynomial.X : Polynomial A) • m))) = _
          rw [← pow_succ, ← mul_smul, ← pow_succ]
          abel
      have hgen : ∀ z : Polynomial A ⊗[A] M,
          ∃ y : Polynomial A ⊗[A] M, φ_lin y = z - (1 : Polynomial A) ⊗ₜ[A] (ε_lin z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => exact ⟨0, by simp⟩
        | add z₁ z₂ h₁ h₂ =>
          obtain ⟨y₁, hy₁⟩ := h₁; obtain ⟨y₂, hy₂⟩ := h₂
          refine ⟨y₁ + y₂, ?_⟩
          rw [map_add, hy₁, hy₂, map_add, TensorProduct.tmul_add]; abel
        | tmul p m =>
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ =>
            obtain ⟨y₁, hy₁⟩ := h₁; obtain ⟨y₂, hy₂⟩ := h₂
            refine ⟨y₁ + y₂, ?_⟩
            rw [map_add, hy₁, hy₂, TensorProduct.add_tmul, map_add, TensorProduct.tmul_add]; abel
          | monomial k a =>
            obtain ⟨y, hy⟩ := htelescope k (Polynomial.C a • (m : M))
            refine ⟨y, ?_⟩
            rw [hy]
            have h1 : (Polynomial.X ^ k : Polynomial A) ⊗ₜ[A] (Polynomial.C a • (m : M)) =
                Polynomial.monomial k a ⊗ₜ[A] m := by
              change (Polynomial.X ^ k : Polynomial A) ⊗ₜ[A] (a • m) = _
              rw [← TensorProduct.smul_tmul, Polynomial.smul_eq_C_mul,
                Polynomial.C_mul_X_pow_eq_monomial]
            have h2 : ε_lin (Polynomial.monomial k a ⊗ₜ[A] m) =
                (Polynomial.X ^ k : Polynomial A) • (Polynomial.C a • (m : M)) := by
              change Polynomial.monomial k a • (m : M) = _
              rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm, mul_smul]
            rw [h1, h2]
      obtain ⟨y, hy⟩ := hgen x
      rw [hx, TensorProduct.tmul_zero, sub_zero] at hy
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩; exact hcomp y
  let S : ShortComplex (ModuleCat.{0} (Polynomial A)) :=
    ShortComplex.mk (ModuleCat.ofHom φ_lin) (ModuleCat.ofHom ε_lin)
      (ModuleCat.hom_ext (LinearMap.ext hcomp))
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hexact hinj hsurj
  exact hS.hasProjectiveDimensionLT_X₃ (d + 1) inferInstance inferInstance

lemma hasGlobalDimLE_mvPolynomial_fin (k : Type) [Field k] :
    ∀ n : ℕ, HasGlobalDimLE (MvPolynomial (Fin n) k) n
  | 0 =>
    hasGlobalDimLE_of_ringEquiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.toRingEquiv
      (hasGlobalDimLE_field k)
  | n + 1 =>
    hasGlobalDimLE_of_ringEquiv (MvPolynomial.finSuccEquiv k n).symm.toRingEquiv
      (hasGlobalDimLE_polynomial (hasGlobalDimLE_mvPolynomial_fin k n))

/-! ### Rees's Ext-Shifting Isomorphism for a Regular Element -/

/-- Two surjective `AddMonoidHom`s with equal kernels induce an `AddEquiv` between their codomains. -/
noncomputable def addEquivOfSameKer {V X Y : Type} [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y]
    (f : V →+ X) (g : V →+ Y)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hker : ∀ v, f v = 0 ↔ g v = 0) : X ≃+ Y := by
  have heq : ∀ u v, f u = f v → g u = g v := by
    intro u v huv
    have h0 : f (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have g0 := (hker (u - v)).mp h0
    rw [map_sub, sub_eq_zero] at g0; exact g0
  have heq' : ∀ u v, g u = g v → f u = f v := by
    intro u v huv
    have h0 : g (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have f0 := (hker (u - v)).mpr h0
    rw [map_sub, sub_eq_zero] at f0; exact f0
  let toF : X → Y := fun x => g (Classical.choose (hf x))
  let invF : Y → X := fun y => f (Classical.choose (hg y))
  have toF_apply : ∀ v, toF (f v) = g v := fun v => heq _ v (Classical.choose_spec (hf (f v)))
  have invF_apply : ∀ v, invF (g v) = f v := fun v => heq' _ v (Classical.choose_spec (hg (g v)))
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun x => by obtain ⟨v, rfl⟩ := hf x; rw [toF_apply, invF_apply]
      right_inv := fun y => by obtain ⟨v, rfl⟩ := hg y; rw [invF_apply, toF_apply]
      map_add' := fun x₁ x₂ => by
        obtain ⟨v₁, rfl⟩ := hf x₁; obtain ⟨v₂, rfl⟩ := hf x₂
        rw [← map_add, toF_apply, toF_apply, toF_apply, map_add] }

/-- Rees's Ext-shifting isomorphism: if `f` is a nonzerodivisor in `S` and `B = S ⧸ (f)`, then
`Ext_B^n(M, B) ≃+ Ext_S^{n+1}(M, S)` for every `B`-module `M` and every `n : ℕ`. -/
noncomputable def ext_quot_equiv_ext_succ {S : Type} [CommRing S] (f : S) (hf : IsSMulRegular S f)
    (M : ModuleCat.{0} (S ⧸ Ideal.span {f})) (n : ℕ) :
    Abelian.Ext.{0} M (ModuleCat.of (S ⧸ Ideal.span {f}) (S ⧸ Ideal.span {f})) n ≃+
      Abelian.Ext.{0}
        ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {f}))).obj M)
        (ModuleCat.of S S) (n + 1) := by
  classical
  let B := S ⧸ Ideal.span {f}
  let π : S →+* B := Ideal.Quotient.mk (Ideal.span {f})
  have hπf : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let res : ModuleCat.{0} B ⥤ ModuleCat.{0} S := ModuleCat.restrictScalars π
  let mulF : ModuleCat.of S S ⟶ ModuleCat.of S S :=
    ModuleCat.ofHom (LinearMap.lsmul S S f)
  let quotM : ModuleCat.of S S ⟶ res.obj (ModuleCat.of B B) :=
    ModuleCat.ofHom
      { toFun := π
        map_add' := π.map_add
        map_smul' := fun s x => by change π (s * x) = π s * π x; exact π.map_mul s x }
  have hcompT : mulF ≫ quotM = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
    change π (f * s) = 0
    rw [map_mul, hπf, zero_mul]
  let T : ShortComplex (ModuleCat.{0} S) := ShortComplex.mk mulF quotM hcompT
  have hT : T.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro s
      constructor
      · intro hs
        have hmem : s ∈ Ideal.span {f} := Ideal.Quotient.eq_zero_iff_mem.mp hs
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hmem
        exact ⟨t, ht.symm⟩
      · rintro ⟨t, rfl⟩
        change π (f * t) = 0
        rw [map_mul, hπf, zero_mul]
    · exact hf
    · exact Ideal.Quotient.mk_surjective
  have h_ann : ∀ (N : ModuleCat.{0} B), (f : S) • 𝟙 (res.obj N) = 0 := by
    intro N
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change π f • x = 0
    rw [hπf, zero_smul]
  have h_ext_ann : ∀ (N : ModuleCat.{0} B) (k : ℕ) (e : Abelian.Ext.{0} (res.obj N) (ModuleCat.of S S) k),
      e.comp (Abelian.Ext.mk₀ mulF) (add_zero k) = 0 := by
    intro N k e
    have hmf : mulF = (f : S) • 𝟙 (ModuleCat.of S S) := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    rw [hmf, ← Abelian.Ext.smul_eq_comp_mk₀]
    calc (f : S) • e
        = (f : S) • ((Abelian.Ext.mk₀ (𝟙 (res.obj N))).comp e (zero_add k)) := by
            rw [Abelian.Ext.mk₀_id_comp]
      _ = ((f : S) • Abelian.Ext.mk₀ (𝟙 (res.obj N))).comp e (zero_add k) := by
            rw [Abelian.Ext.smul_comp]
      _ = (Abelian.Ext.mk₀ ((f : S) • 𝟙 (res.obj N))).comp e (zero_add k) := by
            rw [Abelian.Ext.mk₀_smul]
      _ = 0 := by rw [h_ann N, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
  have h_hom0 : ∀ (N : ModuleCat.{0} B), Subsingleton (res.obj N ⟶ ModuleCat.of S S) := by
    intro N
    refine ⟨fun g₁ g₂ => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
    apply hf
    have h1 : f * g₁ x = g₁ (π f • x) := (g₁.hom.map_smul f x).symm
    have h2 : f * g₂ x = g₂ (π f • x) := (g₂.hom.map_smul f x).symm
    rw [hπf, zero_smul, map_zero] at h1 h2
    exact h1.trans h2.symm
  -- Base natural isomorphism `δ₀ N : (N ⟶ B) ≃+ Ext_S¹(res N, S)`
  let δ₀ : ∀ (N : ModuleCat.{0} B),
      (N ⟶ ModuleCat.of B B) →+ Abelian.Ext.{0} (res.obj N) (ModuleCat.of S S) 1 := fun N =>
    { toFun := fun g => (Abelian.Ext.mk₀ (res.map g)).comp hT.extClass (zero_add 1)
      map_zero' := by rw [Functor.map_zero, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
      map_add' := fun g₁ g₂ => by rw [Functor.map_add, Abelian.Ext.mk₀_add, Abelian.Ext.add_comp] }
  have hδ₀_bij : ∀ (N : ModuleCat.{0} B), Function.Bijective (δ₀ N) := by
    intro N
    constructor
    · intro g₁ g₂ hg
      have h0 : δ₀ N (g₁ - g₂) = 0 := by rw [map_sub, hg, sub_self]
      obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃ (res.obj N) hT
        (Abelian.Ext.mk₀ (res.map (g₁ - g₂))) (zero_add 1) h0
      have hx₂0 : x₂ = 0 := by
        apply Abelian.Ext.addEquiv₀.injective
        rw [map_zero]
        exact (h_hom0 N).elim _ _
      rw [hx₂0, Abelian.Ext.zero_comp] at hx₂
      have hres0 : res.map (g₁ - g₂) = 0 := (Abelian.Ext.mk₀_bijective _ _).1 (by
        rw [Abelian.Ext.mk₀_zero]; exact hx₂.symm)
      have hdiff0 : g₁ - g₂ = 0 := ModuleCat.hom_ext (LinearMap.ext fun x =>
        congrArg (fun u : res.obj N ⟶ res.obj (ModuleCat.of B B) => u x) hres0)
      exact sub_eq_zero.mp hdiff0
    · intro e
      obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ (res.obj N) hT e
        (h_ext_ann N 1 e) (zero_add 1)
      let hS : res.obj N ⟶ res.obj (ModuleCat.of B B) := Abelian.Ext.addEquiv₀ x₃
      let g : N ⟶ ModuleCat.of B B := ModuleCat.homAddEquiv.symm
        ({ toFun := hS
           map_add' := hS.hom.map_add
           map_smul' := fun b x => by
             obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
             exact hS.hom.map_smul s x } : N →ₗ[B] ModuleCat.of B B)
      refine ⟨g, ?_⟩
      have hresg : res.map g = hS := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
      change (Abelian.Ext.mk₀ (res.map g)).comp hT.extClass (zero_add 1) = e
      rw [hresg]
      have hmk : Abelian.Ext.mk₀ hS = x₃ := Abelian.Ext.mk₀_addEquiv₀_apply x₃
      rw [hmk, hx₃]
  have hδ₀_nat : ∀ {N₁ N₂ : ModuleCat.{0} B} (u : N₁ ⟶ N₂) (g : N₂ ⟶ ModuleCat.of B B),
      δ₀ N₁ (u ≫ g) = (Abelian.Ext.mk₀ (res.map u)).comp (δ₀ N₂ g) (zero_add 1) := by
    intro N₁ N₂ u g
    change (Abelian.Ext.mk₀ (res.map (u ≫ g))).comp hT.extClass (zero_add 1) =
      (Abelian.Ext.mk₀ (res.map u)).comp ((Abelian.Ext.mk₀ (res.map g)).comp hT.extClass (zero_add 1)) (zero_add 1)
    rw [Functor.map_comp, ← Abelian.Ext.mk₀_comp_mk₀]
    exact Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ (res.map u)) (Abelian.Ext.mk₀ (res.map g))
      hT.extClass (zero_add 0) (zero_add 1) (zero_add 1)
  -- For any `B`-module `N`, `res (N.projectiveShortComplex.X₂)` has projective dim ≤ 1 over `S`.
  have hfree_pd1 : ∀ (N : ModuleCat.{0} B),
      HasProjectiveDimensionLE (res.obj N.projectiveShortComplex.X₂) 1 := by
    intro N
    let I := N
    let P_S : ModuleCat.{0} S := ModuleCat.of S (I →₀ S)
    have : Projective P_S :=
      (IsProjective.iff_projective (R := S) (I →₀ S)).mp Module.Projective.of_free
    let mulF_P : P_S ⟶ P_S := ModuleCat.ofHom
      { toFun := fun g => f • g
        map_add' := fun g₁ g₂ => smul_add f g₁ g₂
        map_smul' := fun s g => by
          change f • (s • g) = s • (f • g); rw [smul_smul, smul_smul, mul_comm] }
    let π_P : P_S ⟶ res.obj (ModuleCat.of B (I →₀ B)) := ModuleCat.ofHom
      { toFun := fun g => g.mapRange π (map_zero π)
        map_add' := fun g₁ g₂ => Finsupp.mapRange_add (map_add π) _ _
        map_smul' := fun s g => by
          apply Finsupp.ext; intro i
          change π (s * g i) = π s * π (g i); exact map_mul π s (g i) }
    have hcompP : mulF_P ≫ π_P = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro g
      apply Finsupp.ext; intro i
      change π (f * g i) = 0
      rw [map_mul, hπf, zero_mul]
    let TP : ShortComplex (ModuleCat.{0} S) := ShortComplex.mk mulF_P π_P hcompP
    have hTP : TP.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro g
        constructor
        · intro hg
          have hmem : ∀ i, ∃ t : S, f * t = g i := fun i => by
            have h0 : π (g i) = 0 := congrArg (fun u : I →₀ B => u i) hg
            obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
            exact ⟨t, ht.symm⟩
          let q : I →₀ S := Finsupp.onFinset g.support
            (fun i => if i ∈ g.support then Classical.choose (hmem i) else 0)
            (fun i hi => by by_contra hni; rw [if_neg hni] at hi; exact hi rfl)
          refine ⟨q, ?_⟩
          apply Finsupp.ext; intro i
          change f * (if i ∈ g.support then Classical.choose (hmem i) else 0) = g i
          by_cases hi : i ∈ g.support
          · rw [if_pos hi]; exact Classical.choose_spec (hmem i)
          · rw [if_neg hi, mul_zero]; exact (Finsupp.notMem_support_iff.mp hi).symm
        · rintro ⟨q, rfl⟩; apply Finsupp.ext; intro i
          change π (f * q i) = 0
          rw [map_mul, hπf, zero_mul]
      · intro g₁ g₂ hg; apply Finsupp.ext; intro i; exact hf (congrArg (fun u : I →₀ S => u i) hg)
      · intro h
        let h' : I →₀ B := h
        let q : I →₀ S := Finsupp.onFinset h'.support
          (fun i => if i ∈ h'.support then Classical.choose (Ideal.Quotient.mk_surjective (h' i)) else 0)
          (fun i hi => by by_contra hni; rw [if_neg hni] at hi; exact hi rfl)
        refine ⟨q, ?_⟩; apply Finsupp.ext; intro i
        change π (if i ∈ h'.support then Classical.choose (Ideal.Quotient.mk_surjective (h' i)) else 0) = h' i
        by_cases hi : i ∈ h'.support
        · rw [if_pos hi]; exact Classical.choose_spec (Ideal.Quotient.mk_surjective (h' i))
        · rw [if_neg hi, map_zero]; exact (Finsupp.notMem_support_iff.mp hi).symm
    have : HasProjectiveDimensionLT TP.X₁ 1 := inferInstance
    have : HasProjectiveDimensionLT TP.X₂ 2 := hasProjectiveDimensionLT_of_ge TP.X₂ 1 2 (by omega)
    have : HasProjectiveDimensionLE (res.obj (ModuleCat.of B (I →₀ B))) 1 :=
      hTP.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance
    let eSh : res.obj (ModuleCat.of B (I →₀ B)) ≃ₗ[S] res.obj N.projectiveShortComplex.X₂ :=
      { toAddEquiv := (Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{0} B B).symm).toAddEquiv
        map_smul' := fun s g => by
          let g' : I →₀ B := g
          apply Finsupp.ext; intro i
          change (Shrink.linearEquiv.{0} B B).symm (π s * g' i) =
            π s • (Shrink.linearEquiv.{0} B B).symm (g' i)
          exact map_smul (Shrink.linearEquiv.{0} B B).symm (π s) (g' i) }
    exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv eSh 1
  -- Induction on `n` generalizing `M`.
  induction n generalizing M with
  | zero =>
    exact Abelian.Ext.addEquiv₀.trans (AddEquiv.ofBijective (δ₀ M) (hδ₀_bij M))
  | succ n ih =>
    let SM := M.projectiveShortComplex
    have hSM : SM.ShortExact := ModuleCat.shortExact_projectiveShortComplex M
    have : Projective SM.X₂ := (IsProjective.iff_projective (R := B) SM.X₂).mp Module.Projective.of_free
    let rSM : ShortComplex (ModuleCat.{0} S) := SM.map res
    have hrSM : rSM.ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact SM).mp hSM.exact
      · exact (ModuleCat.mono_iff_injective SM.f).mp hSM.mono_f
      · exact (ModuleCat.epi_iff_surjective SM.g).mp hSM.epi_g
    have : HasProjectiveDimensionLE rSM.X₂ 1 := hfree_pd1 M
    let e_rSM : Abelian.Ext.{0} (res.obj M) (res.obj SM.X₁) 1 := hrSM.extClass
    cases n with
    | zero =>
      let pB : (SM.X₁ ⟶ ModuleCat.of B B) →+ Abelian.Ext.{0} M (ModuleCat.of B B) 1 :=
        { toFun := fun g => hSM.extClass.comp (Abelian.Ext.mk₀ g) (add_zero 1)
          map_zero' := by rw [Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
          map_add' := fun g₁ g₂ => by rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add] }
      let pS : (SM.X₁ ⟶ ModuleCat.of B B) →+ Abelian.Ext.{0} (res.obj M) (ModuleCat.of S S) 2 :=
        { toFun := fun g => e_rSM.comp (δ₀ SM.X₁ g) (show 1 + 1 = 2 from rfl)
          map_zero' := by rw [map_zero, Abelian.Ext.comp_zero]
          map_add' := fun g₁ g₂ => by rw [map_add, Abelian.Ext.comp_add] }
      have hpB_surj : Function.Surjective pB := by
        intro e
        obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ hSM (ModuleCat.of B B) e
          (Abelian.Ext.eq_zero_of_projective _) (add_zero 1)
        refine ⟨Abelian.Ext.addEquiv₀ x₁, ?_⟩
        change hSM.extClass.comp (Abelian.Ext.mk₀ (Abelian.Ext.addEquiv₀ x₁)) (add_zero 1) = e
        rw [Abelian.Ext.mk₀_addEquiv₀_apply, hx₁]
      have hpS_surj : Function.Surjective pS := by
        intro e
        have h0 : (Abelian.Ext.mk₀ rSM.g).comp e (zero_add 2) = 0 :=
          Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 (le_refl 2)
        obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ hrSM (ModuleCat.of S S) e h0
          (show 1 + 1 = 2 from rfl)
        obtain ⟨g, rfl⟩ := (hδ₀_bij SM.X₁).2 x₁
        exact ⟨g, hx₁⟩
      have hker : ∀ g, pB g = 0 ↔ pS g = 0 := by
        intro g
        constructor
        · intro h0
          obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSM (ModuleCat.of B B)
            (Abelian.Ext.mk₀ g) (add_zero 1) h0
          let f₂ : SM.X₂ ⟶ ModuleCat.of B B := Abelian.Ext.addEquiv₀ x₂
          have hfg : SM.f ≫ f₂ = g := (Abelian.Ext.mk₀_bijective _ _).1 (by
            rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_addEquiv₀_apply]; exact hx₂)
          change e_rSM.comp (δ₀ SM.X₁ g) (show 1 + 1 = 2 from rfl) = 0
          rw [← hfg, hδ₀_nat]
          exact ShortComplex.ShortExact.extClass_comp_assoc hrSM (δ₀ SM.X₂ f₂)
        · intro h0
          obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hrSM (ModuleCat.of S S)
            (δ₀ SM.X₁ g) (show 1 + 1 = 2 from rfl) h0
          obtain ⟨f₂, rfl⟩ := (hδ₀_bij SM.X₂).2 x₂
          have hx₂' : (Abelian.Ext.mk₀ (res.map SM.f)).comp (δ₀ SM.X₂ f₂) (zero_add 1) =
              δ₀ SM.X₁ g := hx₂
          rw [← hδ₀_nat] at hx₂'
          have hfg : SM.f ≫ f₂ = g := (hδ₀_bij SM.X₁).1 hx₂'
          change hSM.extClass.comp (Abelian.Ext.mk₀ g) (add_zero 1) = 0
          rw [← hfg, ← Abelian.Ext.mk₀_comp_mk₀]
          exact ShortComplex.ShortExact.extClass_comp_assoc hSM (Abelian.Ext.mk₀ f₂)
      exact addEquivOfSameKer pB pS hpB_surj hpS_surj hker
    | succ n =>
      let connB : Abelian.Ext.{0} SM.X₁ (ModuleCat.of B B) (n + 1) →+
          Abelian.Ext.{0} M (ModuleCat.of B B) (n + 2) :=
        { toFun := fun x => hSM.extClass.comp x (by omega)
          map_zero' := by rw [Abelian.Ext.comp_zero]
          map_add' := fun x₁ x₂ => Abelian.Ext.comp_add _ _ _ _ }
      have hconnB_bij : Function.Bijective connB := by
        constructor
        · intro x₁ x₂ hx
          have h0 : connB (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
          obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSM (ModuleCat.of B B)
            (x₁ - x₂) (by omega) h0
          have hy0 : y = 0 := Abelian.Ext.eq_zero_of_projective y
          rw [hy0, Abelian.Ext.comp_zero] at hy
          exact sub_eq_zero.mp hy.symm
        · intro e
          exact Abelian.Ext.contravariant_sequence_exact₃ hSM (ModuleCat.of B B) e
            (Abelian.Ext.eq_zero_of_projective _) (by omega)
      let connS : Abelian.Ext.{0} (res.obj SM.X₁) (ModuleCat.of S S) (n + 2) →+
          Abelian.Ext.{0} (res.obj M) (ModuleCat.of S S) (n + 3) :=
        { toFun := fun x => e_rSM.comp x (by omega)
          map_zero' := by rw [Abelian.Ext.comp_zero]
          map_add' := fun x₁ x₂ => Abelian.Ext.comp_add _ _ _ _ }
      have hconnS_bij : Function.Bijective connS := by
        constructor
        · intro x₁ x₂ hx
          have h0 : connS (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
          obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₁ hrSM (ModuleCat.of S S)
            (x₁ - x₂) (by omega) h0
          have hy0 : y = 0 := Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT y 2 (by omega)
          rw [hy0, Abelian.Ext.comp_zero] at hy
          exact sub_eq_zero.mp hy.symm
        · intro e
          have h0 : (Abelian.Ext.mk₀ rSM.g).comp e (zero_add (n + 3)) = 0 :=
            Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ 2 (by omega)
          exact Abelian.Ext.contravariant_sequence_exact₃ hrSM (ModuleCat.of S S) e h0 (by omega)
      exact (AddEquiv.ofBijective connB hconnB_bij).symm.trans
        ((ih SM.X₁).trans (AddEquiv.ofBijective connS hconnS_bij))

/-- Corollary 1 of Rees Ext-shifting: quotient by a regular element drops self-injective dim by 1. -/
lemma hasInjectiveDimensionLE_quot_of_regular {S : Type} [CommRing S]
    (f : S) (hf : IsSMulRegular S f) {d : ℕ}
    (hS : HasInjectiveDimensionLE (ModuleCat.of S S) (d + 1)) :
    HasInjectiveDimensionLE
      (ModuleCat.of (S ⧸ Ideal.span {f}) (S ⧸ Ideal.span {f})) d := by
  refine HasInjectiveDimensionLT.mk fun i hi M e => ?_
  have eqv := ext_quot_equiv_ext_succ f hf M i
  apply eqv.injective
  rw [map_zero]
  exact Abelian.Ext.eq_zero_of_hasInjectiveDimensionLT (eqv e) (d + 2) (by omega)

/-- Corollary 2 of Rees Ext-shifting: pulling back nontrivial `Ext` across a regular element. -/
lemma nontrivial_ext_of_quot_regular {S B : Type} [CommRing S] [CommRing B]
    (f : S) (hf : IsSMulRegular S f) (e : S ⧸ Ideal.span {f} ≃+* B)
    {n : ℕ} {M : ModuleCat.{0} B}
    (hnt : Nontrivial (Abelian.Ext.{0} M (ModuleCat.of B B) n)) :
    ∃ N : ModuleCat.{0} S, Nontrivial (Abelian.Ext.{0} N (ModuleCat.of S S) (n + 1)) := by
  let Q := S ⧸ Ideal.span {f}
  let F := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{0} e).functor
  let MQ : ModuleCat.{0} Q := F.obj M
  let eB : F.obj (ModuleCat.of B B) ≅ ModuleCat.of Q Q :=
    ModuleCat.restrictScalarsIsoOfEquiv e
  have hExtQ : Nontrivial (Abelian.Ext.{0} MQ (ModuleCat.of Q Q) n) := by
    have : F.PreservesProjectiveObjects := Functor.preservesProjectiveObjects_of_isEquivalence
    have hbij := Functor.mapExt_bijective_of_preservesProjectiveObjects F M (ModuleCat.of B B) n
    obtain ⟨a, b, hab⟩ := hnt
    let a' := (F.mapExtAddHom M (ModuleCat.of B B) n a).comp (Abelian.Ext.mk₀ eB.hom) (add_zero n)
    let b' := (F.mapExtAddHom M (ModuleCat.of B B) n b).comp (Abelian.Ext.mk₀ eB.hom) (add_zero n)
    refine ⟨⟨a', b', fun h => hab (hbij.1 ?_)⟩⟩
    have h1 := congrArg (fun x => x.comp (Abelian.Ext.mk₀ eB.inv) (add_zero n)) h
    dsimp only [a', b'] at h1
    rw [Abelian.Ext.comp_assoc _ _ _ (add_zero n) (zero_add 0) (add_zero n),
      Abelian.Ext.comp_assoc _ _ _ (add_zero n) (zero_add 0) (add_zero n),
      Abelian.Ext.mk₀_comp_mk₀, eB.hom_inv_id, Abelian.Ext.comp_mk₀_id,
      Abelian.Ext.comp_mk₀_id] at h1
    exact h1
  let eqv := ext_quot_equiv_ext_succ f hf MQ n
  obtain ⟨a, b, hab⟩ := hExtQ
  exact ⟨(ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {f}))).obj MQ,
    ⟨⟨eqv a, eqv b, fun h => hab (eqv.injective h)⟩⟩⟩

/-! ## Part 2: The Counterexample Ring `R0 ⊂ ℂ[x, y, z]`, Normalization, Seminormality, Regular Sequence -/

abbrev S3 := MvPolynomial (Fin 3) ℂ
abbrev S2 := MvPolynomial (Fin 2) ℂ

noncomputable def vx : S3 := MvPolynomial.X 0
noncomputable def vy : S3 := MvPolynomial.X 1
noncomputable def vz : S3 := MvPolynomial.X 2

/-- Evaluation at `z = 0`: `ℂ[x, y, z] → ℂ[x, y]`. -/
noncomputable def ev0 : S3 →ₐ[ℂ] S2 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : S2)]

/-- Sign involution `(x, y) ↦ (-x, -y)` on `ℂ[x, y]`. -/
noncomputable def tau : S2 →ₐ[ℂ] S2 :=
  MvPolynomial.aeval ![-MvPolynomial.X 0, -MvPolynomial.X 1]

lemma ev0_vx : ev0 vx = MvPolynomial.X 0 := by simp [ev0, vx]
lemma ev0_vy : ev0 vy = MvPolynomial.X 1 := by simp [ev0, vy]
lemma ev0_vz : ev0 vz = 0 := by simp [ev0, vz]
lemma tau_X0 : tau (MvPolynomial.X 0) = -MvPolynomial.X 0 := by simp [tau]
lemma tau_X1 : tau (MvPolynomial.X 1) = -MvPolynomial.X 1 := by simp [tau]

/-- The pinched subalgebra `R0 = { f ∈ ℂ[x, y, z] : f(-x, -y, 0) = f(x, y, 0) }`. -/
noncomputable def R0Sub : Subalgebra ℂ S3 where
  carrier := { f : S3 | tau (ev0 f) = ev0 f }
  mul_mem' := fun {a b} ha hb => by
    change tau (ev0 (a * b)) = ev0 (a * b)
    have ha' : tau (ev0 a) = ev0 a := ha
    have hb' : tau (ev0 b) = ev0 b := hb
    rw [map_mul, map_mul, ha', hb']
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    change tau (ev0 (a + b)) = ev0 (a + b)
    have ha' : tau (ev0 a) = ev0 a := ha
    have hb' : tau (ev0 b) = ev0 b := hb
    rw [map_add, map_add, ha', hb']
  zero_mem' := by simp
  algebraMap_mem' := fun c => by simp

/-- Nominal wrapper around `R0Sub` so typeclass search and `isDefEq` stay fast and opaque. -/
structure R0 where
  val : S3
  prop : val ∈ R0Sub

lemma R0.ext {a b : R0} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

noncomputable instance instCommRingR0 : CommRing R0 where
  add a b := ⟨a.val + b.val, R0Sub.add_mem a.prop b.prop⟩
  zero := ⟨0, R0Sub.zero_mem⟩
  neg a := ⟨-a.val, R0Sub.neg_mem a.prop⟩
  sub a b := ⟨a.val - b.val, R0Sub.sub_mem a.prop b.prop⟩
  nsmul n a := ⟨n • a.val, R0Sub.toSubring.nsmul_mem a.prop n⟩
  zsmul n a := ⟨n • a.val, R0Sub.toSubring.zsmul_mem a.prop n⟩
  mul a b := ⟨a.val * b.val, R0Sub.mul_mem a.prop b.prop⟩
  one := ⟨1, R0Sub.one_mem⟩
  add_assoc a b c := R0.ext (add_assoc _ _ _)
  zero_add a := R0.ext (zero_add _)
  add_zero a := R0.ext (add_zero _)
  add_comm a b := R0.ext (add_comm _ _)
  neg_add_cancel a := R0.ext (neg_add_cancel _)
  sub_eq_add_neg a b := R0.ext (sub_eq_add_neg _ _)
  nsmul_zero a := R0.ext (zero_nsmul _)
  nsmul_succ n a := R0.ext (succ_nsmul _ _)
  zsmul_zero' a := R0.ext (zero_zsmul _)
  zsmul_succ' n a := R0.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := R0.ext (SubNegMonoid.zsmul_neg' n a.val)
  mul_assoc a b c := R0.ext (mul_assoc _ _ _)
  one_mul a := R0.ext (one_mul _)
  mul_one a := R0.ext (mul_one _)
  left_distrib a b c := R0.ext (mul_add _ _ _)
  right_distrib a b c := R0.ext (add_mul _ _ _)
  zero_mul a := R0.ext (zero_mul _)
  mul_zero a := R0.ext (mul_zero _)
  mul_comm a b := R0.ext (mul_comm _ _)

@[simp] lemma R0.val_add (a b : R0) : (a + b).val = a.val + b.val := rfl
@[simp] lemma R0.val_zero : (0 : R0).val = 0 := rfl
@[simp] lemma R0.val_neg (a : R0) : (-a).val = -a.val := rfl
@[simp] lemma R0.val_sub (a b : R0) : (a - b).val = a.val - b.val := rfl
@[simp] lemma R0.val_mul (a b : R0) : (a * b).val = a.val * b.val := rfl
@[simp] lemma R0.val_one : (1 : R0).val = 1 := rfl

noncomputable def R0.toS3 : R0 →+* S3 where
  toFun := R0.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma R0.toS3_apply (a : R0) : R0.toS3 a = a.val := rfl
@[simp] lemma R0.val_pow (a : R0) (n : ℕ) : (a ^ n).val = a.val ^ n := map_pow R0.toS3 a n
@[simp] lemma R0.val_finsetSum {ι : Type*} (s : Finset ι) (f : ι → R0) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := map_sum R0.toS3 f s

instance instIsDomainR0 : IsDomain R0 :=
  Function.Injective.isDomain R0.toS3 (fun _ _ h => R0.ext h)

noncomputable def complexToR0 : ℂ →+* R0 where
  toFun c := ⟨MvPolynomial.C c, R0Sub.algebraMap_mem c⟩
  map_one' := R0.ext (map_one MvPolynomial.C)
  map_mul' c₁ c₂ := R0.ext (map_mul MvPolynomial.C c₁ c₂)
  map_zero' := R0.ext (map_zero MvPolynomial.C)
  map_add' c₁ c₂ := R0.ext (map_add MvPolynomial.C c₁ c₂)

noncomputable instance instAlgebraComplexR0 : Algebra ℂ R0 := complexToR0.toAlgebra

@[simp] lemma R0.val_algebraMap (c : ℂ) : (algebraMap ℂ R0 c).val = MvPolynomial.C c := rfl

/-- Embedding of `Fin 2 →₀ ℕ` into `Fin 3 →₀ ℕ` with `z`-exponent `0`. -/
noncomputable def emb23 (e : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)

lemma emb23_apply_0 (e : Fin 2 →₀ ℕ) : emb23 e 0 = e 0 := by simp [emb23]
lemma emb23_apply_1 (e : Fin 2 →₀ ℕ) : emb23 e 1 = e 1 := by simp [emb23]
lemma emb23_apply_2 (e : Fin 2 →₀ ℕ) : emb23 e 2 = 0 := by simp [emb23]

lemma eq_emb23_of_z_zero {d : Fin 3 →₀ ℕ} (hd : d 2 = 0) :
    d = emb23 (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)) := by
  ext i; fin_cases i <;> simp [emb23, hd]

lemma coeff_ev0 (f : S3) (e : Fin 2 →₀ ℕ) : (ev0 f).coeff e = f.coeff (emb23 e) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq]
  | monomial d c =>
    have hmon : ev0 (MvPolynomial.monomial d c) =
        MvPolynomial.C c * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 *
          (0 : S2) ^ d 2) := by
      rw [MvPolynomial.monomial_eq, map_mul, ev0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_three]
      simp [mul_assoc]
    rw [hmon]
    by_cases hz : d 2 = 0
    · rw [hz, pow_zero, mul_one]
      let e' : Fin 2 →₀ ℕ := Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)
      have heq : MvPolynomial.C c * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) =
          MvPolynomial.monomial e' c := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        simp [e']
      rw [heq, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : e' = e ↔ d = emb23 e := by
        constructor
        · rintro rfl; exact eq_emb23_of_z_zero hz
        · rintro rfl; ext i; fin_cases i <;> simp [e', emb23]
      by_cases h : e' = e
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun hd => h (hiff.mpr hd))]
    · rw [zero_pow hz, mul_zero, mul_zero, MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial]
      have hne : d ≠ emb23 e := fun h => hz (by rw [h, emb23_apply_2])
      rw [if_neg hne]

lemma coeff_tau (p : S2) (e : Fin 2 →₀ ℕ) :
    (tau p).coeff e = (-1 : ℂ) ^ (e 0 + e 1) * p.coeff e := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq, mul_add]
  | monomial s c =>
    have hmon : tau (MvPolynomial.monomial s c) =
        MvPolynomial.monomial s ((-1 : ℂ) ^ (s 0 + s 1) * c) := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, tau, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_two,
        Fin.prod_univ_two]
      simp only [map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [MvPolynomial.C_mul, MvPolynomial.C_pow, MvPolynomial.C_neg, MvPolynomial.C_1, pow_add,
        neg_pow (MvPolynomial.X (0 : Fin 2) : S2), neg_pow (MvPolynomial.X (1 : Fin 2) : S2)]
      ring
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : s = e
    · subst h; simp
    · simp [h]

lemma mem_R0_iff_coeff (f : S3) :
    f ∈ R0Sub ↔ ∀ d : Fin 3 →₀ ℕ, d 2 = 0 → Odd (d 0 + d 1) → f.coeff d = 0 := by
  constructor
  · intro hf d hd2 hodd
    let e : Fin 2 →₀ ℕ := Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)
    have h1 := congrArg (fun p : S2 => p.coeff e) hf
    rw [coeff_tau, coeff_ev0, ← eq_emb23_of_z_zero hd2] at h1
    have hsum : e 0 + e 1 = d 0 + d 1 := by simp [e]
    rw [hsum, Odd.neg_one_pow hodd] at h1
    have h2 : (2 : ℂ) * f.coeff d = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro h
    show tau (ev0 f) = ev0 f
    ext e
    rw [coeff_tau, coeff_ev0]
    rcases Nat.even_or_odd (e 0 + e 1) with hev | hodd
    · rw [Even.neg_one_pow hev, one_mul]
    · have h0 : f.coeff (emb23 e) = 0 := h (emb23 e) (emb23_apply_2 e) (by
        rw [emb23_apply_0, emb23_apply_1]; exact hodd)
      rw [h0, mul_zero]

lemma vz_mul_mem_R0 (f : S3) : vz * f ∈ R0Sub := by
  show tau (ev0 (vz * f)) = ev0 (vz * f)
  simp [ev0_vz]

noncomputable def rx2 : R0 := ⟨vx ^ 2, by show tau (ev0 (vx ^ 2)) = ev0 (vx ^ 2); simp [ev0_vx, tau_X0]⟩
noncomputable def rxy : R0 := ⟨vx * vy, by show tau (ev0 (vx * vy)) = ev0 (vx * vy); simp [ev0_vx, ev0_vy, tau_X0, tau_X1]⟩
noncomputable def ry2 : R0 := ⟨vy ^ 2, by show tau (ev0 (vy ^ 2)) = ev0 (vy ^ 2); simp [ev0_vy, tau_X1]⟩
noncomputable def rz : R0 := ⟨vz, by show tau (ev0 vz) = ev0 vz; simp [ev0_vz]⟩
noncomputable def rxz : R0 := ⟨vx * vz, by show tau (ev0 (vx * vz)) = ev0 (vx * vz); simp [ev0_vz]⟩
noncomputable def ryz : R0 := ⟨vy * vz, by show tau (ev0 (vy * vz)) = ev0 (vy * vz); simp [ev0_vz]⟩

lemma rz_ne_zero : rz ≠ 0 := by
  intro h
  have h1 := congrArg (fun r : R0 => r.val.coeff (Finsupp.single 2 1)) h
  simp [rz, vz] at h1

lemma rx2_ne_zero : rx2 ≠ 0 := by
  intro h
  have h1 := congrArg (fun r : R0 => r.val.coeff (Finsupp.single 0 2)) h
  have h2 : (vx ^ 2).coeff (Finsupp.single 0 2) = 1 := by
    rw [vx, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; simp
  simp [rx2, h2] at h1

lemma ry2_ne_zero : ry2 ≠ 0 := by
  intro h
  have h1 := congrArg (fun r : R0 => r.val.coeff (Finsupp.single 1 2)) h
  have h2 : (vy ^ 2).coeff (Finsupp.single 1 2) = 1 := by
    rw [vy, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; simp
  simp [ry2, h2] at h1

lemma adjoin_six_eq_top :
    Algebra.adjoin ℂ ({rx2, rxy, ry2, rz, rxz, ryz} : Set R0) = ⊤ := by
  classical
  let G : Set R0 := {rx2, rxy, ry2, rz, rxz, ryz}
  let A := Algebra.adjoin ℂ G
  have hrx2 : rx2 ∈ A := Algebra.subset_adjoin (by simp [G])
  have hrxy : rxy ∈ A := Algebra.subset_adjoin (by simp [G])
  have hry2 : ry2 ∈ A := Algebra.subset_adjoin (by simp [G])
  have hrz : rz ∈ A := Algebra.subset_adjoin (by simp [G])
  have hrxz : rxz ∈ A := Algebra.subset_adjoin (by simp [G])
  have hryz : ryz ∈ A := Algebra.subset_adjoin (by simp [G])
  have hmon_val : ∀ (d : Fin 3 →₀ ℕ) (c : ℂ),
      MvPolynomial.monomial d c = MvPolynomial.C c * (vx ^ d 0 * vy ^ d 1 * vz ^ d 2) := by
    intro d c
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
    simp only [vx, vy, vz, mul_assoc]
  have hmon_mem : ∀ (d : Fin 3 →₀ ℕ) (c : ℂ),
      (d 2 = 0 → Odd (d 0 + d 1) → c = 0) →
      ∃ r : R0, r.val = MvPolynomial.monomial d c ∧ r ∈ A := by
    intro d c hcond
    have hdiv0 : d 0 = 2 * (d 0 / 2) + d 0 % 2 := (Nat.div_add_mod (d 0) 2).symm
    have hdiv1 : d 1 = 2 * (d 1 / 2) + d 1 % 2 := (Nat.div_add_mod (d 1) 2).symm
    let base : R0 := algebraMap ℂ R0 c * rx2 ^ (d 0 / 2) * ry2 ^ (d 1 / 2)
    have hbase_mem : base ∈ A :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.pow_mem _ hrx2 _)) (Subalgebra.pow_mem _ hry2 _)
    have hbase_val : base.val = MvPolynomial.C c * vx ^ (2 * (d 0 / 2)) * vy ^ (2 * (d 1 / 2)) := by
      simp [base, rx2, ry2, pow_mul, mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one (d 0) with h0 | h0 <;>
      rcases Nat.mod_two_eq_zero_or_one (d 1) with h1 | h1
    · refine ⟨base * rz ^ (d 2), ?_, Subalgebra.mul_mem _ hbase_mem (Subalgebra.pow_mem _ hrz _)⟩
      rw [hmon_val, hdiv0, hdiv1, h0, h1, add_zero, add_zero]
      simp only [R0.val_mul, R0.val_pow, hbase_val, rz, mul_assoc]
    · cases hz : d 2 with
      | zero =>
        have hc0 : c = 0 := hcond hz ⟨d 0 / 2 + d 1 / 2, by omega⟩
        refine ⟨0, ?_, Subalgebra.zero_mem _⟩; simp [hc0]
      | succ k =>
        refine ⟨base * ryz * rz ^ k, ?_,
          Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hbase_mem hryz) (Subalgebra.pow_mem _ hrz _)⟩
        rw [hmon_val, hdiv0, hdiv1, h0, h1, hz, add_zero, pow_succ, pow_succ]
        simp only [R0.val_mul, R0.val_pow, hbase_val, ryz, rz]
        ring
    · cases hz : d 2 with
      | zero =>
        have hc0 : c = 0 := hcond hz ⟨d 0 / 2 + d 1 / 2, by omega⟩
        refine ⟨0, ?_, Subalgebra.zero_mem _⟩; simp [hc0]
      | succ k =>
        refine ⟨base * rxz * rz ^ k, ?_,
          Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hbase_mem hrxz) (Subalgebra.pow_mem _ hrz _)⟩
        rw [hmon_val, hdiv0, hdiv1, h0, h1, hz, add_zero, pow_succ, pow_succ]
        simp only [R0.val_mul, R0.val_pow, hbase_val, rxz, rz]
        ring
    · refine ⟨base * rxy * rz ^ (d 2), ?_,
        Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hbase_mem hrxy) (Subalgebra.pow_mem _ hrz _)⟩
      rw [hmon_val, hdiv0, hdiv1, h0, h1, pow_succ, pow_succ]
      simp only [R0.val_mul, R0.val_pow, hbase_val, rxy, rz]
      ring
  rw [eq_top_iff]
  intro f _
  have hf_cond : ∀ d : Fin 3 →₀ ℕ, d 2 = 0 → Odd (d 0 + d 1) → f.val.coeff d = 0 :=
    (mem_R0_iff_coeff f.val).mp f.prop
  let term : (Fin 3 →₀ ℕ) → R0 := fun d =>
    Classical.choose (hmon_mem d (f.val.coeff d) (hf_cond d))
  have hterm_val : ∀ d, (term d).val = MvPolynomial.monomial d (f.val.coeff d) := fun d =>
    (Classical.choose_spec (hmon_mem d (f.val.coeff d) (hf_cond d))).1
  have hterm_mem : ∀ d, term d ∈ A := fun d =>
    (Classical.choose_spec (hmon_mem d (f.val.coeff d) (hf_cond d))).2
  have hsum_eq : f = ∑ d ∈ f.val.support, term d := by
    apply R0.ext
    rw [R0.val_finsetSum]
    conv_lhs => rw [f.val.as_sum]
    exact Finset.sum_congr rfl fun d _ => (hterm_val d).symm
  rw [hsum_eq]
  exact Subalgebra.sum_mem _ fun d _ => hterm_mem d

instance finiteType_R0 : Algebra.FiniteType ℂ R0 := by
  classical
  refine ⟨⟨{rx2, rxy, ry2, rz, rxz, ryz}, ?_⟩⟩
  simpa using adjoin_six_eq_top

instance isNoetherianRing_R0 : IsNoetherianRing R0 :=
  Algebra.FiniteType.isNoetherianRing ℂ R0

/-! ### Normalization of `R0` is `S3 = ℂ[x, y, z]`, hence Gorenstein -/

/-- Embedding `S3 →+* FractionRing R0` via `f ↦ (z * f) / z`. -/
noncomputable def iotaS3 : S3 →+* FractionRing R0 where
  toFun f := IsLocalization.mk' (FractionRing R0) ⟨vz * f, vz_mul_mem_R0 f⟩
    ⟨rz, mem_nonZeroDivisors_of_ne_zero rz_ne_zero⟩
  map_one' := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, one_mul]
    exact congrArg (algebraMap R0 (FractionRing R0)) (R0.ext (mul_one vz))
  map_mul' f g := by
    have hrz0 : algebraMap R0 (FractionRing R0) (rz * rz) ≠ 0 := by
      intro h
      have h1 : rz * rz = 0 := IsFractionRing.injective R0 (FractionRing R0) (by rwa [map_zero])
      exact rz_ne_zero ((mul_eq_zero.mp h1).elim id id)
    apply mul_right_cancel₀ hrz0
    have h1 := IsLocalization.mk'_spec (FractionRing R0) ⟨vz * (f * g), vz_mul_mem_R0 (f * g)⟩
      ⟨rz, mem_nonZeroDivisors_of_ne_zero rz_ne_zero⟩
    have h2 := IsLocalization.mk'_spec (FractionRing R0) ⟨vz * f, vz_mul_mem_R0 f⟩
      ⟨rz, mem_nonZeroDivisors_of_ne_zero rz_ne_zero⟩
    have h3 := IsLocalization.mk'_spec (FractionRing R0) ⟨vz * g, vz_mul_mem_R0 g⟩
      ⟨rz, mem_nonZeroDivisors_of_ne_zero rz_ne_zero⟩
    calc IsLocalization.mk' (FractionRing R0) ⟨vz * (f * g), vz_mul_mem_R0 (f * g)⟩
            ⟨rz, mem_nonZeroDivisors_of_ne_zero rz_ne_zero⟩ *
            algebraMap R0 (FractionRing R0) (rz * rz)
        = (IsLocalization.mk' (FractionRing R0) ⟨vz * (f * g), vz_mul_mem_R0 (f * g)⟩
            ⟨rz, mem_nonZeroDivisors_of_ne_zero rz_ne_zero⟩ *
            algebraMap R0 (FractionRing R0) rz) * algebraMap R0 (FractionRing R0) rz := by
          rw [map_mul, mul_assoc]
      _ = algebraMap R0 (FractionRing R0) (⟨vz * (f * g), vz_mul_mem_R0 (f * g)⟩ * rz) := by
          rw [h1, map_mul]
      _ = algebraMap R0 (FractionRing R0) (⟨vz * f, vz_mul_mem_R0 f⟩ * ⟨vz * g, vz_mul_mem_R0 g⟩) := by
          congr 1; apply R0.ext; simp only [R0.val_mul, rz]; ring
      _ = (IsLocalization.mk' (FractionRing R0) ⟨vz * f, vz_mul_mem_R0 f⟩
            ⟨rz, mem_nonZeroDivisors_of_ne_zero rz_ne_zero⟩ *
            IsLocalization.mk' (FractionRing R0) ⟨vz * g, vz_mul_mem_R0 g⟩
            ⟨rz, mem_nonZeroDivisors_of_ne_zero rz_ne_zero⟩) *
            algebraMap R0 (FractionRing R0) (rz * rz) := by
          rw [map_mul, ← h2, ← h3, map_mul]; ring
  map_zero' := by
    have h0 : (⟨vz * 0, vz_mul_mem_R0 0⟩ : R0) = 0 := R0.ext (mul_zero vz)
    rw [h0, IsLocalization.mk'_zero]
  map_add' f g := by
    have hrz0 : algebraMap R0 (FractionRing R0) rz ≠ 0 := fun h =>
      rz_ne_zero (IsFractionRing.injective R0 (FractionRing R0) (by rwa [map_zero]))
    apply mul_right_cancel₀ hrz0
    have h1 := IsLocalization.mk'_spec (FractionRing R0) ⟨vz * (f + g), vz_mul_mem_R0 (f + g)⟩
      ⟨rz, mem_nonZeroDivisors_of_ne_zero rz_ne_zero⟩
    have h2 := IsLocalization.mk'_spec (FractionRing R0) ⟨vz * f, vz_mul_mem_R0 f⟩
      ⟨rz, mem_nonZeroDivisors_of_ne_zero rz_ne_zero⟩
    have h3 := IsLocalization.mk'_spec (FractionRing R0) ⟨vz * g, vz_mul_mem_R0 g⟩
      ⟨rz, mem_nonZeroDivisors_of_ne_zero rz_ne_zero⟩
    rw [add_mul, h1, h2, h3, ← map_add]
    congr 1; apply R0.ext; simp only [R0.val_add]; ring

lemma iotaS3_apply (f : S3) :
    iotaS3 f = IsLocalization.mk' (FractionRing R0) ⟨vz * f, vz_mul_mem_R0 f⟩
      ⟨rz, mem_nonZeroDivisors_of_ne_zero rz_ne_zero⟩ := rfl

lemma iotaS3_coe_R0 (r : R0) : iotaS3 r.val = algebraMap R0 (FractionRing R0) r := by
  rw [iotaS3_apply, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
  exact congrArg (algebraMap R0 (FractionRing R0)) (R0.ext (mul_comm vz r.val))

/-- Canonical embedding `FractionRing R0 →+* FractionRing S3`. -/
noncomputable def fracR0ToFracS3 : FractionRing R0 →+* FractionRing S3 :=
  IsLocalization.lift (M := nonZeroDivisors R0)
    (g := (algebraMap S3 (FractionRing S3)).comp R0.toS3)
    (fun ⟨r, hr⟩ => by
      have hr0 : r.val ≠ 0 := fun h =>
        mem_nonZeroDivisors_iff_ne_zero.mp hr (R0.ext h)
      exact IsLocalization.map_units (FractionRing S3)
        ⟨r.val, mem_nonZeroDivisors_of_ne_zero hr0⟩)

@[simp] lemma fracR0ToFracS3_algebraMap (r : R0) :
    fracR0ToFracS3 (algebraMap R0 (FractionRing R0) r) = algebraMap S3 (FractionRing S3) r.val :=
  IsLocalization.lift_eq _ r

lemma fracR0ToFracS3_iotaS3 (f : S3) :
    fracR0ToFracS3 (iotaS3 f) = algebraMap S3 (FractionRing S3) f := by
  have h1 := IsLocalization.mk'_spec (FractionRing R0) ⟨vz * f, vz_mul_mem_R0 f⟩
    ⟨rz, mem_nonZeroDivisors_of_ne_zero rz_ne_zero⟩
  have h2 := congrArg fracR0ToFracS3 h1
  rw [map_mul, fracR0ToFracS3_algebraMap, fracR0ToFracS3_algebraMap, ← iotaS3_apply] at h2
  have h2' : fracR0ToFracS3 (iotaS3 f) * algebraMap S3 (FractionRing S3) vz =
      algebraMap S3 (FractionRing S3) (vz * f) := h2
  rw [map_mul, mul_comm (algebraMap S3 (FractionRing S3) vz)] at h2'
  have hvz : algebraMap S3 (FractionRing S3) vz ≠ 0 := by
    intro h
    have hvz0 : vz = 0 := IsFractionRing.injective S3 (FractionRing S3) (by rwa [map_zero])
    exact rz_ne_zero (R0.ext hvz0)
  exact mul_right_cancel₀ hvz h2'

lemma iotaS3_injective : Function.Injective iotaS3 := by
  intro f g h
  have h1 := congrArg fracR0ToFracS3 h
  rw [fracR0ToFracS3_iotaS3, fracR0ToFracS3_iotaS3] at h1
  exact IsFractionRing.injective S3 (FractionRing S3) h1

lemma iotaS3_mem_integralClosure (f : S3) :
    iotaS3 f ∈ integralClosure R0 (FractionRing R0) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h1 : iotaS3 (MvPolynomial.C c) = algebraMap R0 (FractionRing R0) (algebraMap ℂ R0 c) :=
      iotaS3_coe_R0 (algebraMap ℂ R0 c)
    rw [h1]
    exact algebraMap_mem (integralClosure R0 (FractionRing R0)) _
  | add p q hp hq =>
    rw [map_add]
    exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp ?_
    fin_cases i
    · refine ⟨Polynomial.X ^ 2 - Polynomial.C rx2, ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C rx2 (by norm_num)
      · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        rw [← iotaS3_coe_R0 rx2, ← map_pow]
        exact sub_self _
    · refine ⟨Polynomial.X ^ 2 - Polynomial.C ry2, ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C ry2 (by norm_num)
      · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
        rw [← iotaS3_coe_R0 ry2, ← map_pow]
        exact sub_self _
    · change iotaS3 vz ∈ integralClosure R0 (FractionRing R0)
      rw [show vz = rz.val from rfl, iotaS3_coe_R0 rz]
      exact algebraMap_mem (integralClosure R0 (FractionRing R0)) rz

/-- The normalization of `R0` is ring-isomorphic to `S3 = ℂ[x, y, z]`. -/
noncomputable def normEquiv : integralClosure R0 (FractionRing R0) ≃+* S3 := by
  let φ : S3 →+* integralClosure R0 (FractionRing R0) :=
    { toFun := fun f => ⟨iotaS3 f, iotaS3_mem_integralClosure f⟩
      map_one' := Subtype.ext (map_one iotaS3)
      map_mul' := fun f g => Subtype.ext (map_mul iotaS3 f g)
      map_zero' := Subtype.ext (map_zero iotaS3)
      map_add' := fun f g => Subtype.ext (map_add iotaS3 f g) }
  have hbij : Function.Bijective φ := by
    constructor
    · intro f g h
      exact iotaS3_injective (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨p, hpMonic, hpEval⟩ := hx
      have hintS3 : IsIntegral S3 (fracR0ToFracS3 x) := by
        refine ⟨p.map R0.toS3, hpMonic.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp : (algebraMap S3 (FractionRing S3)).comp R0.toS3 =
            fracR0ToFracS3.comp (algebraMap R0 (FractionRing R0)) :=
          RingHom.ext fun r => (fracR0ToFracS3_algebraMap r).symm
        rw [hcomp, ← Polynomial.hom_eval₂, hpEval, map_zero]
      obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintS3
      refine ⟨f, Subtype.ext ?_⟩
      change iotaS3 f = x
      apply fracR0ToFracS3.injective
      rw [fracR0ToFracS3_iotaS3, hf]
  exact (RingEquiv.ofBijective φ hbij).symm

lemma isGorensteinRing_norm : IsGorensteinRing (integralClosure R0 (FractionRing R0)) := by
  have hgd : HasGlobalDimLE S3 3 := hasGlobalDimLE_mvPolynomial_fin ℂ 3
  have hinj : HasInjectiveDimensionLE (ModuleCat.of S3 S3) 3 :=
    hasInjectiveDimensionLE_of_hasGlobalDimLE hgd (ModuleCat.of S3 S3)
  have hS3 : IsGorensteinRing S3 := isGorensteinRing_of_hasInjectiveDimensionLE hinj
  exact isGorensteinRing_of_ringEquiv normEquiv.symm hS3

/-! ### `R0` is Seminormal -/

lemma isSeminormal_R0 : IsSeminormal R0 := by
  intro a ⟨r2, hr2⟩ ⟨r3, hr3⟩
  have hint : a ∈ integralClosure R0 (FractionRing R0) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C r2, Polynomial.monic_X_pow_sub_C r2 (by norm_num), ?_⟩
    simp [hr2]
  let f : S3 := normEquiv ⟨a, hint⟩
  have haf : iotaS3 f = a := by
    have h1 := normEquiv.symm_apply_apply ⟨a, hint⟩
    exact congrArg Subtype.val h1
  have hf2 : f ^ 2 = r2.val := iotaS3_injective (by rw [map_pow, haf, ← hr2, iotaS3_coe_R0])
  have hf3 : f ^ 3 = r3.val := iotaS3_injective (by rw [map_pow, haf, ← hr3, iotaS3_coe_R0])
  have hfR0 : f ∈ R0Sub := by
    show tau (ev0 f) = ev0 f
    let p : S2 := ev0 f
    have hp2 : tau p ^ 2 = p ^ 2 := by
      have h : tau (ev0 r2.val) = ev0 r2.val := r2.prop
      rw [← hf2, map_pow, map_pow] at h; exact h
    have hp3 : tau p ^ 3 = p ^ 3 := by
      have h : tau (ev0 r3.val) = ev0 r3.val := r3.prop
      rw [← hf3, map_pow, map_pow] at h; exact h
    have hfac : (tau p - p) * (tau p + p) = 0 := by linear_combination hp2
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · have hneg : tau p = -p := eq_neg_of_add_eq_zero_left hadd
      rw [hneg] at hp3
      have h2p3 : (2 : ℂ) • (p ^ 3) = 0 := by
        have : (-p) ^ 3 = -(p ^ 3) := by ring
        rw [this] at hp3
        have : p ^ 3 + p ^ 3 = 0 := by linear_combination -hp3
        simpa [two_smul] using this
      have hp3_0 : p ^ 3 = 0 := by
        have : (MvPolynomial.C (2 : ℂ)) * p ^ 3 = 0 := by
          simpa [MvPolynomial.smul_eq_C_mul] using h2p3
        exact (mul_eq_zero.mp this).resolve_left (by simp)
      have hp0 : p = 0 := eq_zero_of_pow_eq_zero hp3_0
      change tau p = p
      rw [hneg, hp0, neg_zero]
  exact ⟨⟨f, hfR0⟩, by rw [← iotaS3_coe_R0, haf]⟩

/-! ### `[rx2, ry2, rz]` is a weakly `R0`-regular sequence -/

lemma coeff_mul_monomial_one (s : Fin 3 →₀ ℕ) (g : S3) (d : Fin 3 →₀ ℕ) :
    (MvPolynomial.monomial s (1 : ℂ) * g).coeff d =
      if s ≤ d then g.coeff (d - s) else 0 := by
  conv_lhs => rw [g.as_sum, Finset.mul_sum]
  rw [MvPolynomial.coeff_sum]
  by_cases h : s ≤ d
  · rw [if_pos h]
    have hadd : s + (d - s) = d := add_tsub_cancel_of_le h
    by_cases hmem : d - s ∈ g.support
    · rw [Finset.sum_eq_single (d - s)]
      · rw [MvPolynomial.monomial_mul, one_mul, hadd, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro e _ he
        rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg]
        intro hs; exact he (by rw [← hs, add_tsub_cancel_left])
      · intro hni; exact (hni hmem).elim
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero; intro e he
      rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg]
      intro hs; exact hmem (by rw [← hs, add_tsub_cancel_left]; exact he)
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro e _
    rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg]
    intro hs; exact h (by rw [← hs]; exact le_self_add)

lemma coeff_mul_vx2 (g : S3) (d : Fin 3 →₀ ℕ) :
    (vx ^ 2 * g).coeff d = if 2 ≤ d 0 then g.coeff (d - Finsupp.single 0 2) else 0 := by
  rw [vx, MvPolynomial.X_pow_eq_monomial, coeff_mul_monomial_one]
  have hiff : Finsupp.single (0 : Fin 3) 2 ≤ d ↔ 2 ≤ d 0 := by
    constructor
    · intro h; simpa using h 0
    · intro h i; fin_cases i <;> simp [h]
  by_cases h : 2 ≤ d 0
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma coeff_mul_vy2 (g : S3) (d : Fin 3 →₀ ℕ) :
    (vy ^ 2 * g).coeff d = if 2 ≤ d 1 then g.coeff (d - Finsupp.single 1 2) else 0 := by
  rw [vy, MvPolynomial.X_pow_eq_monomial, coeff_mul_monomial_one]
  have hiff : Finsupp.single (1 : Fin 3) 2 ≤ d ↔ 2 ≤ d 1 := by
    constructor
    · intro h; simpa using h 1
    · intro h i; fin_cases i <;> simp [h]
  by_cases h : 2 ≤ d 1
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma coeff_mul_vz (g : S3) (d : Fin 3 →₀ ℕ) :
    (vz * g).coeff d = if 1 ≤ d 2 then g.coeff (d - Finsupp.single 2 1) else 0 := by
  rw [vz, MvPolynomial.X, coeff_mul_monomial_one]
  have hiff : Finsupp.single (2 : Fin 3) 1 ≤ d ↔ 1 ≤ d 2 := by
    constructor
    · intro h; simpa using h 2
    · intro h i; fin_cases i <;> simp [h]
  by_cases h : 1 ≤ d 2
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

lemma ry2_dvd_rx2_R0 {f g : R0} (h : ry2 * f = rx2 * g) : ∃ q : R0, f = rx2 * q := by
  classical
  have hS3 : vy ^ 2 * f.val = vx ^ 2 * g.val := congrArg R0.val h
  have hsup : ∀ d ∈ f.val.support, 2 ≤ d 0 := by
    intro d hd
    have hne : f.val.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    let d' : Fin 3 →₀ ℕ := d + Finsupp.single 1 2
    have hL : (vy ^ 2 * f.val).coeff d' = f.val.coeff d := by
      rw [coeff_mul_vy2]
      have h1 : 2 ≤ d' 1 := by simp [d']
      rw [if_pos h1]
      congr 1; apply Finsupp.ext; intro i; fin_cases i <;> simp [d']
    have hR := congrArg (fun p : S3 => p.coeff d') hS3
    rw [hL, coeff_mul_vx2] at hR
    by_contra hlt
    have hlt' : ¬ 2 ≤ d' 0 := by simpa [d'] using hlt
    rw [if_neg hlt'] at hR
    exact hne hR
  let qS3 : S3 := ∑ d ∈ f.val.support, MvPolynomial.monomial (d - Finsupp.single 0 2) (f.val.coeff d)
  have hq_mul : vx ^ 2 * qS3 = f.val := by
    rw [Finset.mul_sum]
    conv_rhs => rw [f.val.as_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : 2 ≤ d 0 := hsup d hd
    rw [vx, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
    congr 2; apply Finsupp.ext; intro i; fin_cases i <;> simp [hd0]
  have hq_mem : qS3 ∈ R0Sub := by
    rw [mem_R0_iff_coeff]
    intro e he2 hodd
    let e' : Fin 3 →₀ ℕ := e + Finsupp.single 0 2
    have hcoeff : qS3.coeff e = f.val.coeff e' := by
      have h1 := congrArg (fun p : S3 => p.coeff e') hq_mul
      rw [coeff_mul_vx2] at h1
      have h2 : 2 ≤ e' 0 := by simp [e']
      rw [if_pos h2] at h1
      have hsub : e' - Finsupp.single 0 2 = e := by
        apply Finsupp.ext; intro i; fin_cases i <;> simp [e']
      rwa [hsub] at h1
    rw [hcoeff]
    apply (mem_R0_iff_coeff f.val).mp f.prop
    · simpa [e'] using he2
    · rcases hodd with ⟨k, hk⟩
      exact ⟨k + 1, by simp [e']; omega⟩
  exact ⟨⟨qS3, hq_mem⟩, R0.ext hq_mul.symm⟩

lemma rz_dvd_rx2_ry2_R0 {f g₁ g₂ : R0} (h : rz * f = rx2 * g₁ + ry2 * g₂) :
    ∃ q₁ q₂ : R0, f = rx2 * q₁ + ry2 * q₂ := by
  classical
  have hS3 : vz * f.val = vx ^ 2 * g₁.val + vy ^ 2 * g₂.val := congrArg R0.val h
  have hsup : ∀ d ∈ f.val.support, 2 ≤ d 0 ∨ 2 ≤ d 1 := by
    intro d hd
    have hne : f.val.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    let d' : Fin 3 →₀ ℕ := d + Finsupp.single 2 1
    have hL : (vz * f.val).coeff d' = f.val.coeff d := by
      rw [coeff_mul_vz]
      have h1 : 1 ≤ d' 2 := by simp [d']
      rw [if_pos h1]
      congr 1; apply Finsupp.ext; intro i; fin_cases i <;> simp [d']
    have hR := congrArg (fun p : S3 => p.coeff d') hS3
    rw [hL, MvPolynomial.coeff_add, coeff_mul_vx2, coeff_mul_vy2] at hR
    by_contra hnot
    push Not at hnot
    have h0 : ¬ 2 ≤ d' 0 := by simp [d']; omega
    have h1 : ¬ 2 ≤ d' 1 := by simp [d']; omega
    rw [if_neg h0, if_neg h1, add_zero] at hR
    exact hne hR
  let A := f.val.support.filter fun d => 2 ≤ d 0
  let B := f.val.support.filter fun d => ¬ 2 ≤ d 0
  let q₁S3 : S3 := ∑ d ∈ A, MvPolynomial.monomial (d - Finsupp.single 0 2) (f.val.coeff d)
  let q₂S3 : S3 := ∑ d ∈ B, MvPolynomial.monomial (d - Finsupp.single 1 2) (f.val.coeff d)
  have hmul : vx ^ 2 * q₁S3 + vy ^ 2 * q₂S3 = f.val := by
    have h1 : vx ^ 2 * q₁S3 = ∑ d ∈ A, MvPolynomial.monomial d (f.val.coeff d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : 2 ≤ d 0 := (Finset.mem_filter.mp hd).2
      rw [vx, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
      congr 2; apply Finsupp.ext; intro i; fin_cases i <;> simp [hd0]
    have h2 : vy ^ 2 * q₂S3 = ∑ d ∈ B, MvPolynomial.monomial d (f.val.coeff d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_mem := Finset.mem_filter.mp hd
      have hd1 : 2 ≤ d 1 := (hsup d hd_mem.1).resolve_left hd_mem.2
      rw [vy, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
      congr 2; apply Finsupp.ext; intro i; fin_cases i <;> simp [hd1]
    rw [h1, h2, Finset.sum_filter_add_sum_filter_not, ← f.val.as_sum]
  have hq1_mem : q₁S3 ∈ R0Sub := by
    rw [mem_R0_iff_coeff]
    intro e he2 hodd
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro d hd
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · have hd0 : 2 ≤ d 0 := (Finset.mem_filter.mp hd).2
      have hd_eq : d = e + Finsupp.single 0 2 := by
        rw [← heq]; apply Finsupp.ext; intro i; fin_cases i <;> simp [hd0]
      apply (mem_R0_iff_coeff f.val).mp f.prop
      · rw [hd_eq]; simpa using he2
      · rw [hd_eq]; rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by simp; omega⟩
    · rfl
  have hq2_mem : q₂S3 ∈ R0Sub := by
    rw [mem_R0_iff_coeff]
    intro e he2 hodd
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro d hd
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · have hd_mem := Finset.mem_filter.mp hd
      have hd1 : 2 ≤ d 1 := (hsup d hd_mem.1).resolve_left hd_mem.2
      have hd_eq : d = e + Finsupp.single 1 2 := by
        rw [← heq]; apply Finsupp.ext; intro i; fin_cases i <;> simp [hd1]
      apply (mem_R0_iff_coeff f.val).mp f.prop
      · rw [hd_eq]; simpa using he2
      · rw [hd_eq]; rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by simp; omega⟩
    · rfl
  exact ⟨⟨q₁S3, hq1_mem⟩, ⟨q₂S3, hq2_mem⟩, R0.ext hmul.symm⟩

lemma isWeaklyRegular_nil_self (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    RingTheory.Sequence.IsWeaklyRegular (R := R) M [] :=
  RingTheory.Sequence.IsWeaklyRegular.nil R M

lemma isWeaklyRegular_x2_y2_z : RingTheory.Sequence.IsWeaklyRegular R0 [rx2, ry2, rz] := by
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨IsSMulRegular.of_right_eq_zero_of_smul (fun a ha => (mul_eq_zero.mp ha).resolve_left rx2_ne_zero),
    ?_, ?_⟩
  · intro a b hab
    induction a using Submodule.Quotient.induction_on with | _ a =>
    induction b using Submodule.Quotient.induction_on with | _ b =>
    simp only [← Submodule.Quotient.mk_smul, smul_eq_mul] at hab
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hab ⊢
    obtain ⟨t, _, ht⟩ := hab
    have hmul : ry2 * (a - b) = rx2 * t := by
      rw [smul_eq_mul] at ht; linear_combination -ht
    obtain ⟨q, hq⟩ := ry2_dvd_rx2_R0 hmul
    exact ⟨q, Submodule.mem_top, by rw [smul_eq_mul]; exact hq.symm⟩
  · intro a b hab
    induction a using Submodule.Quotient.induction_on with | _ a =>
    induction b using Submodule.Quotient.induction_on with | _ b =>
    induction a using Submodule.Quotient.induction_on with | _ a =>
    induction b using Submodule.Quotient.induction_on with | _ b =>
    simp only [← Submodule.Quotient.mk_smul, smul_eq_mul] at hab
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hab ⊢
    obtain ⟨t₂q, _, ht₂⟩ := hab
    induction t₂q using Submodule.Quotient.induction_on with | _ t₂ =>
    simp only [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub, smul_eq_mul] at ht₂
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at ht₂
    obtain ⟨t₁, _, ht₁⟩ := ht₂
    have hmul : rz * (a - b) = rx2 * (-t₁) + ry2 * t₂ := by
      rw [smul_eq_mul] at ht₁
      linear_combination ht₁
    obtain ⟨q₁, q₂, hq⟩ := rz_dvd_rx2_ry2_R0 hmul
    refine ⟨Submodule.Quotient.mk q₂, Submodule.mem_top, ?_⟩
    simp only [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub, smul_eq_mul]
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨-q₁, Submodule.mem_top, by rw [smul_eq_mul]; linear_combination hq⟩

lemma isWeaklyRegular_x2_y2 : RingTheory.Sequence.IsWeaklyRegular R0 [rx2, ry2] := by
  have h := isWeaklyRegular_x2_y2_z
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_cons_iff] at h
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  exact ⟨h.1, h.2.1⟩

/-! ## Part 3: `R0` is Deminormal (`S₂` and `G₁` via the 4 Open Charts) -/

/-- Helper: transporting a length-2 regular sequence in the maximal ideal across a ring isomorphism
of local rings. -/
lemma isRegular_pair_of_ringEquiv {A B : Type} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) {a b : A}
    (ha : a ∈ IsLocalRing.maximalIdeal A) (hb : b ∈ IsLocalRing.maximalIdeal A)
    (hreg : RingTheory.Sequence.IsRegular A [a, b]) :
    e a ∈ IsLocalRing.maximalIdeal B ∧ e b ∈ IsLocalRing.maximalIdeal B ∧
      RingTheory.Sequence.IsRegular B [e a, e b] := by
  have hea : e a ∈ IsLocalRing.maximalIdeal B := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    intro hu; exact ha (by simpa using hu.map e.symm.toRingHom)
  have heb : e b ∈ IsLocalRing.maximalIdeal B := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hb ⊢
    intro hu; exact hb (by simpa using hu.map e.symm.toRingHom)
  refine ⟨hea, heb, ?_⟩
  rw [RingTheory.Sequence.isRegular_iff] at hreg ⊢
  refine ⟨?_, ?_⟩
  · have hw := hreg.1
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hw ⊢
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply e.symm.injective
      apply hw.1
      have h1 := congrArg e.symm hxy
      simpa using h1
    · intro x y hxy
      induction x using Submodule.Quotient.induction_on with | _ x =>
      induction y using Submodule.Quotient.induction_on with | _ y =>
      dsimp only at hxy
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
        Submodule.mem_smul_pointwise_iff_exists] at hxy
      obtain ⟨t, _, ht⟩ := hxy
      have hmul : b * (e.symm x - e.symm y) = a * e.symm t := by
        have h1 := congrArg e.symm ht
        simp only [smul_eq_mul, map_mul, map_sub, RingEquiv.symm_apply_apply] at h1
        rw [mul_sub]; exact h1.symm
      have hqA : (Submodule.Quotient.mk (e.symm x) : QuotSMulTop a A) =
          Submodule.Quotient.mk (e.symm y) := by
        apply hw.2
        change (Submodule.Quotient.mk (b * e.symm x) : QuotSMulTop a A) =
          Submodule.Quotient.mk (b * e.symm y)
        rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
        exact ⟨e.symm t, Submodule.mem_top, by rw [smul_eq_mul, ← mul_sub]; exact hmul.symm⟩
      rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hqA
      obtain ⟨q, _, hq⟩ := hqA
      rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨e q, Submodule.mem_top, ?_⟩
      have h1 := congrArg e hq
      simpa [smul_eq_mul] using h1
  · intro htop
    have hle : Ideal.ofList [e a, e b] ≤ IsLocalRing.maximalIdeal B := by
      simp only [Ideal.ofList, Ideal.span_le, List.mem_cons, List.not_mem_nil, or_false]
      intro x hx
      rcases hx with rfl | rfl
      · exact hea
      · exact heb
    have htop' : (⊤ : Ideal B) ≤ IsLocalRing.maximalIdeal B := by
      have h1 : Ideal.ofList [e a, e b] • (⊤ : Submodule B B) = Ideal.ofList [e a, e b] := by simp
      rw [h1] at htop
      exact htop ▸ hle
    exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top (top_le_iff.mp htop')

/-- Helper: if `a, b ∈ P` and `[a, b]` is weakly `R`-regular, then `R_P` has a length-2 regular
sequence in its maximal ideal. -/
lemma exists_reg2_of_weaklyRegular {R : Type} [CommRing R] (P : PrimeSpectrum R)
    {a b : R} (ha : a ∈ P.asIdeal) (hb : b ∈ P.asIdeal)
    (hreg : RingTheory.Sequence.IsWeaklyRegular R [a, b]) :
    ∃ rs : List (Localization.AtPrime P.asIdeal),
      rs.length = 2 ∧
      (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)) ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime P.asIdeal) rs := by
  have : P.asIdeal.IsPrime := P.isPrime
  have hmem : ∀ r ∈ ([a, b] : List R), r ∈ P.asIdeal := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> assumption
  have hloc := hreg.isRegular_of_isLocalization_of_mem (Localization.AtPrime P.asIdeal) P.asIdeal hmem
  refine ⟨[a, b].map (algebraMap R (Localization.AtPrime P.asIdeal)), by simp, ?_, hloc⟩
  intro r hr
  simp only [List.mem_map] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.mem_map_of_mem _ (hmem x hx)

/-- Helper: `Localization.AtPrime P` of `R` is ring-isomorphic to `Localization.AtPrime Q` of `Localization S`
when `P` is disjoint from `S`, preserving heights. -/
lemma localization_atPrime_equiv_of_disjoint {R : Type} [CommRing R]
    (S : Submonoid R) (P : PrimeSpectrum R) (hdisj : Disjoint (S : Set R) (P.asIdeal : Set R)) :
    let Q : Ideal (Localization S) := P.asIdeal.map (algebraMap R (Localization S))
    ∃ (hQp : Q.IsPrime),
      haveI := hQp
      Nonempty (Localization.AtPrime Q ≃+* Localization.AtPrime P.asIdeal) ∧
      Q.height = P.asIdeal.height := by
  intro Q
  have : P.asIdeal.IsPrime := P.isPrime
  have hQp : Q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint S _ P.asIdeal P.isPrime hdisj
  have : Q.IsPrime := hQp
  have hunder : Ideal.comap (algebraMap R (Localization S)) Q = P.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint S (Localization S) P.isPrime hdisj
  have hpc : (Ideal.comap (algebraMap R (Localization S)) Q).primeCompl = P.asIdeal.primeCompl := by
    ext x; simp [Ideal.primeCompl, hunder]
  have : IsLocalization P.asIdeal.primeCompl (Localization.AtPrime Q) := by
    have h1 : IsLocalization (Ideal.comap (algebraMap R (Localization S)) Q).primeCompl
        (Localization.AtPrime Q) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        S (Localization.AtPrime Q) Q
    rwa [hpc] at h1
  let e : Localization.AtPrime Q ≃+* Localization.AtPrime P.asIdeal :=
    (IsLocalization.algEquiv P.asIdeal.primeCompl
      (Localization.AtPrime Q) (Localization.AtPrime P.asIdeal)).toRingEquiv
  have hht : Q.height = P.asIdeal.height := by
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)
    have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal (Localization.AtPrime P.asIdeal)
    have h3 := ringKrullDim_eq_of_ringEquiv e
    rw [h1, h2] at h3
    exact WithBot.coe_eq_coe.mp h3
  exact ⟨hQp, ⟨e⟩, hht⟩

/-- Helper: disjointness of `Submonoid.powers x` from a prime ideal `P` when `x ∉ P`. -/
lemma disjoint_powers_of_not_mem {R : Type} [CommRing R] (P : Ideal R) [P.IsPrime] {x : R}
    (hx : x ∉ P) : Disjoint (Submonoid.powers x : Set R) (P : Set R) := by
  rw [Set.disjoint_left]
  intro y hy hyP
  obtain ⟨n, rfl⟩ := hy
  exact hx (‹P.IsPrime›.mem_of_pow_mem n hyP)

/-! ### Chart 1: `D(z)` (`rz ∉ P`) -/

/-- `Localization.Away rz ≃+* Localization.Away vz`. -/
noncomputable def equiv_Dz : Localization.Away rz ≃+* Localization.Away vz := by
  let toF : Localization.Away rz →+* Localization.Away vz :=
    IsLocalization.Away.lift rz (g := (algebraMap S3 (Localization.Away vz)).comp R0.toS3)
      (IsLocalization.Away.algebraMap_isUnit vz)
  let gInv : S3 →+* Localization.Away rz :=
    { toFun := fun f => IsLocalization.mk' (Localization.Away rz) ⟨vz * f, vz_mul_mem_R0 f⟩
        ⟨rz, Submonoid.mem_powers rz⟩
      map_one' := by
        rw [IsLocalization.mk'_eq_iff_eq_mul, one_mul]
        exact congrArg (algebraMap R0 (Localization.Away rz)) (R0.ext (mul_one vz))
      map_mul' := fun f g => by
        have hrz_u : IsUnit (algebraMap R0 (Localization.Away rz) (rz * rz)) := by
          rw [map_mul]; exact (IsLocalization.Away.algebraMap_isUnit rz).mul
            (IsLocalization.Away.algebraMap_isUnit rz)
        apply hrz_u.mul_right_cancel
        have h1 := IsLocalization.mk'_spec (Localization.Away rz) ⟨vz * (f * g), vz_mul_mem_R0 (f * g)⟩
          ⟨rz, Submonoid.mem_powers rz⟩
        have h2 := IsLocalization.mk'_spec (Localization.Away rz) ⟨vz * f, vz_mul_mem_R0 f⟩
          ⟨rz, Submonoid.mem_powers rz⟩
        have h3 := IsLocalization.mk'_spec (Localization.Away rz) ⟨vz * g, vz_mul_mem_R0 g⟩
          ⟨rz, Submonoid.mem_powers rz⟩
        calc IsLocalization.mk' (Localization.Away rz) ⟨vz * (f * g), vz_mul_mem_R0 (f * g)⟩
                ⟨rz, Submonoid.mem_powers rz⟩ * algebraMap R0 (Localization.Away rz) (rz * rz)
            = (IsLocalization.mk' (Localization.Away rz) ⟨vz * (f * g), vz_mul_mem_R0 (f * g)⟩
                ⟨rz, Submonoid.mem_powers rz⟩ * algebraMap R0 (Localization.Away rz) rz) *
                algebraMap R0 (Localization.Away rz) rz := by rw [map_mul, mul_assoc]
          _ = algebraMap R0 (Localization.Away rz) (⟨vz * (f * g), vz_mul_mem_R0 (f * g)⟩ * rz) := by
                rw [h1, map_mul]
          _ = algebraMap R0 (Localization.Away rz)
                (⟨vz * f, vz_mul_mem_R0 f⟩ * ⟨vz * g, vz_mul_mem_R0 g⟩) := by
                congr 1; apply R0.ext; simp only [R0.val_mul, rz]; ring
          _ = (IsLocalization.mk' (Localization.Away rz) ⟨vz * f, vz_mul_mem_R0 f⟩
                ⟨rz, Submonoid.mem_powers rz⟩ *
                IsLocalization.mk' (Localization.Away rz) ⟨vz * g, vz_mul_mem_R0 g⟩
                ⟨rz, Submonoid.mem_powers rz⟩) *
                algebraMap R0 (Localization.Away rz) (rz * rz) := by
                rw [map_mul, ← h2, ← h3, map_mul]; ring
      map_zero' := by
        have h0 : (⟨vz * 0, vz_mul_mem_R0 0⟩ : R0) = 0 := R0.ext (mul_zero vz)
        rw [h0, IsLocalization.mk'_zero]
      map_add' := fun f g => by
        apply (IsLocalization.Away.algebraMap_isUnit rz).mul_right_cancel
        have h1 := IsLocalization.mk'_spec (Localization.Away rz) ⟨vz * (f + g), vz_mul_mem_R0 (f + g)⟩
          ⟨rz, Submonoid.mem_powers rz⟩
        have h2 := IsLocalization.mk'_spec (Localization.Away rz) ⟨vz * f, vz_mul_mem_R0 f⟩
          ⟨rz, Submonoid.mem_powers rz⟩
        have h3 := IsLocalization.mk'_spec (Localization.Away rz) ⟨vz * g, vz_mul_mem_R0 g⟩
          ⟨rz, Submonoid.mem_powers rz⟩
        rw [add_mul, h1, h2, h3, ← map_add]
        congr 1; apply R0.ext; simp only [R0.val_add]; ring }
  have hgInv_R0 : ∀ r : R0, gInv r.val = algebraMap R0 (Localization.Away rz) r := fun r => by
    change IsLocalization.mk' (Localization.Away rz) ⟨vz * r.val, vz_mul_mem_R0 r.val⟩
      ⟨rz, Submonoid.mem_powers rz⟩ = algebraMap R0 (Localization.Away rz) r
    rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
    exact congrArg (algebraMap R0 (Localization.Away rz)) (R0.ext (mul_comm vz r.val))
  have hgInv_vz : IsUnit (gInv vz) := by
    have : gInv vz = algebraMap R0 (Localization.Away rz) rz := hgInv_R0 rz
    rw [this]; exact IsLocalization.Away.algebraMap_isUnit rz
  let invF : Localization.Away vz →+* Localization.Away rz :=
    IsLocalization.Away.lift vz (g := gInv) hgInv_vz
  have htoF_eq : ∀ r : R0, toF (algebraMap R0 (Localization.Away rz) r) =
      algebraMap S3 (Localization.Away vz) r.val := fun r =>
    IsLocalization.Away.lift_eq rz _ r
  have hinvF_eq : ∀ f : S3, invF (algebraMap S3 (Localization.Away vz) f) = gInv f := fun f =>
    IsLocalization.Away.lift_eq vz _ f
  have hleft : invF.comp toF = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers rz)
    apply RingHom.ext; intro r
    simp only [RingHom.comp_apply, RingHom.id_apply, htoF_eq, hinvF_eq]
    exact hgInv_R0 r
  have hright : toF.comp invF = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers vz)
    apply RingHom.ext; intro f
    simp only [RingHom.comp_apply, RingHom.id_apply, hinvF_eq]
    apply (IsLocalization.Away.algebraMap_isUnit vz).mul_right_cancel
    have h1 := IsLocalization.mk'_spec (Localization.Away rz) ⟨vz * f, vz_mul_mem_R0 f⟩
      ⟨rz, Submonoid.mem_powers rz⟩
    have h2 := congrArg toF h1
    rw [map_mul, htoF_eq, htoF_eq] at h2
    have h2' : toF (gInv f) * algebraMap S3 (Localization.Away vz) vz =
        algebraMap S3 (Localization.Away vz) (vz * f) := h2
    change toF (gInv f) * algebraMap S3 (Localization.Away vz) vz =
      algebraMap S3 (Localization.Away vz) f * algebraMap S3 (Localization.Away vz) vz
    rw [h2', map_mul, mul_comm]
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun x => congrArg (fun φ : Localization.Away rz →+* Localization.Away rz => φ x) hleft
      right_inv := fun y => congrArg (fun φ : Localization.Away vz →+* Localization.Away vz => φ y) hright
      map_mul' := toF.map_mul
      map_add' := toF.map_add }

lemma isGorensteinRing_away_rz : IsGorensteinRing (Localization.Away rz) := by
  have hgd : HasGlobalDimLE (Localization.Away vz) 3 :=
    hasGlobalDimLE_localization (Submonoid.powers vz) (hasGlobalDimLE_mvPolynomial_fin ℂ 3)
  have hinj : HasInjectiveDimensionLE (ModuleCat.of (Localization.Away vz) (Localization.Away vz)) 3 :=
    hasInjectiveDimensionLE_of_hasGlobalDimLE hgd _
  have : IsNoetherianRing (Localization.Away vz) :=
    IsLocalization.isNoetherianRing (Submonoid.powers vz) _ inferInstance
  exact isGorensteinRing_of_ringEquiv equiv_Dz.symm
    (isGorensteinRing_of_hasInjectiveDimensionLE hinj)

lemma chart_Dz_gorenstein (P : PrimeSpectrum R0) (hz : rz ∉ P.asIdeal) :
    IsGorensteinLocal (Localization.AtPrime P.asIdeal) := by
  have : P.asIdeal.IsPrime := P.isPrime
  exact isGorensteinLocal_atPrime_of_localization (Submonoid.powers rz)
    isGorensteinRing_away_rz P (disjoint_powers_of_not_mem P.asIdeal hz)

/-- In a UFD Noetherian domain (specifically `S3`), every prime ideal of height `≥ 2` contains a
weakly regular sequence of length 2. -/
lemma ufd_exists_weaklyRegular_pair_S3 (q : Ideal S3) [q.IsPrime] (hht : (2 : ℕ∞) ≤ q.height) :
    ∃ a b : S3, a ∈ q ∧ b ∈ q ∧ RingTheory.Sequence.IsWeaklyRegular S3 [a, b] := by
  have hne_bot : q ≠ ⊥ := by
    intro h0; rw [h0, Ideal.height_bot] at hht; exact absurd hht (by decide)
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hx_not_unit : ¬ IsUnit x := fun hu =>
    (‹q.IsPrime›.ne_top) (Ideal.eq_top_of_isUnit_mem q hx_mem hu)
  have hex_prime : ∃ p : S3, Prime p ∧ p ∈ q := by
    obtain ⟨s, hs_prime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors x hx_ne
    have hprod_mem : s.prod ∈ q := by
      obtain ⟨u, hu⟩ := hassoc
      have h1 : s.prod = x * (↑u⁻¹ : S3) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [h1]; exact Ideal.mul_mem_right _ q hx_mem
    clear hassoc
    have hmem_s : ∃ p ∈ s, p ∈ q := by
      induction s using Multiset.induction with
      | empty =>
        simp only [Multiset.prod_zero] at hprod_mem
        exact (‹q.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem q hprod_mem isUnit_one)).elim
      | cons a t ih =>
        rw [Multiset.prod_cons] at hprod_mem
        rcases ‹q.IsPrime›.mem_or_mem hprod_mem with ha | ht
        · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
        · obtain ⟨p, hp, hpq⟩ := ih (fun u hu => hs_prime u (Multiset.mem_cons_of_mem hu)) ht
          exact ⟨p, Multiset.mem_cons_of_mem hp, hpq⟩
    obtain ⟨p, hps, hpq⟩ := hmem_s
    exact ⟨p, hs_prime p hps, hpq⟩
  obtain ⟨p, hp_prime, hp_mem⟩ := hex_prime
  have hspan_prime : (Ideal.span {p}).IsPrime :=
    (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
  have hspan_ht : (Ideal.span {p}).height ≤ 1 :=
    Ideal.height_span_singleton_le_one hp_prime.not_isUnit
  have hspan_ne : Ideal.span {p} ≠ q := by
    intro heq; rw [heq] at hspan_ht
    have : (2 : ℕ∞) ≤ 1 := le_trans hht hspan_ht
    exact absurd this (by decide)
  have hspan_le : Ideal.span {p} ≤ q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)
  have hex_b : ∃ b ∈ q, b ∉ Ideal.span {p} := by
    by_contra hall
    push Not at hall
    exact hspan_ne (le_antisymm hspan_le hall)
  obtain ⟨b, hb_mem, hb_not⟩ := hex_b
  refine ⟨p, b, hp_mem, hb_mem, ?_⟩
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_cons_iff]
  refine ⟨IsSMulRegular.of_right_eq_zero_of_smul (fun r hr =>
      (mul_eq_zero.mp hr).resolve_left hp_prime.ne_zero),
    ?_, isWeaklyRegular_nil_self _ _⟩
  intro x y hxy
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  dsimp only at hxy
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    Submodule.mem_smul_pointwise_iff_exists] at hxy
  obtain ⟨t, _, ht⟩ := hxy
  have hmem_span : b * (x - y) ∈ Ideal.span {p} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨t, ?_⟩
    rw [smul_eq_mul, smul_eq_mul] at ht; rw [mul_sub]; exact ht.symm
  have hxy_span : x - y ∈ Ideal.span {p} :=
    (hspan_prime.mem_or_mem hmem_span).resolve_left hb_not
  rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
  obtain ⟨q', hq'⟩ := Ideal.mem_span_singleton.mp hxy_span
  exact ⟨q', Submodule.mem_top, by rw [smul_eq_mul]; exact hq'.symm⟩

lemma chart_Dz_S2 (P : PrimeSpectrum R0) (hz : rz ∉ P.asIdeal) (hht : (2 : ℕ∞) ≤ P.asIdeal.height) :
    ∃ rs : List (Localization.AtPrime P.asIdeal),
      rs.length = 2 ∧
      (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)) ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime P.asIdeal) rs := by
  have : P.asIdeal.IsPrime := P.isPrime
  obtain ⟨hQRp, ⟨eRP⟩, hhtQR⟩ :=
    localization_atPrime_equiv_of_disjoint (Submonoid.powers rz) P
      (disjoint_powers_of_not_mem P.asIdeal hz)
  let QR : Ideal (Localization.Away rz) := P.asIdeal.map (algebraMap R0 (Localization.Away rz))
  let QS : Ideal (Localization.Away vz) := QR.map equiv_Dz.toRingHom
  have hQSp : QS.IsPrime := by
    have : QR.IsPrime := hQRp
    have h1 : QS = QR.comap equiv_Dz.symm.toRingHom := by
      ext x; simp only [QS, Ideal.mem_comap]
      constructor
      · intro hx
        rw [Ideal.mem_map_iff_of_surjective equiv_Dz.toRingHom equiv_Dz.surjective] at hx
        obtain ⟨y, hy, hyx⟩ := hx; rw [← hyx]; simpa using hy
      · intro hx
        rw [Ideal.mem_map_iff_of_surjective equiv_Dz.toRingHom equiv_Dz.surjective]
        exact ⟨equiv_Dz.symm x, hx, by simp⟩
    rw [h1]; exact hQRp.comap equiv_Dz.symm.toRingHom
  let q : Ideal S3 := QS.comap (algebraMap S3 (Localization.Away vz))
  have hqp : q.IsPrime := hQSp.comap _
  have hvz_not : vz ∉ q := by
    intro hmem
    have hu : IsUnit (algebraMap S3 (Localization.Away vz) vz) :=
      IsLocalization.Away.algebraMap_isUnit vz
    exact hQSp.ne_top (Ideal.eq_top_of_isUnit_mem QS hmem hu)
  have hq_map : q.map (algebraMap S3 (Localization.Away vz)) = QS :=
    IsLocalization.map_under (Submonoid.powers vz) (Localization.Away vz) QS
  obtain ⟨_, ⟨eSq⟩, hhtSq⟩ :=
    localization_atPrime_equiv_of_disjoint (Submonoid.powers vz) ⟨q, hqp⟩
      (disjoint_powers_of_not_mem q hvz_not)
  have eQRS : Localization.AtPrime QR ≃+* Localization.AtPrime QS := by
    have : QR.IsPrime := hQRp
    have : QS.IsPrime := hQSp
    have hpc : QR.primeCompl.map equiv_Dz.toMonoidHom = QS.primeCompl := by
      ext y; simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
      constructor
      · rintro ⟨x, hx, hxy⟩ hmem
        have hxy' : equiv_Dz x = y := hxy
        subst hxy'
        dsimp only [QS] at hmem
        rw [Ideal.mem_map_iff_of_surjective equiv_Dz.toRingHom equiv_Dz.surjective] at hmem
        obtain ⟨z, hz, hzx⟩ := hmem
        exact hx (equiv_Dz.injective hzx ▸ hz)
      · intro hy
        refine ⟨equiv_Dz.symm y, ?_, equiv_Dz.apply_symm_apply y⟩
        intro hmem
        apply hy
        dsimp only [QS]
        rw [Ideal.mem_map_iff_of_surjective equiv_Dz.toRingHom equiv_Dz.surjective]
        exact ⟨equiv_Dz.symm y, hmem, equiv_Dz.apply_symm_apply y⟩
    exact IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime QR) (Localization.AtPrime QS) equiv_Dz hpc
  have eSq_QS : Localization.AtPrime QS ≃+* Localization.AtPrime q := by
    have hpc : (q.map (algebraMap S3 (Localization.Away vz))).primeCompl = QS.primeCompl := by
      ext x; simp [Ideal.primeCompl, hq_map]
    let e1 : Localization.AtPrime QS ≃+* Localization.AtPrime (q.map (algebraMap S3 (Localization.Away vz))) :=
      IsLocalization.ringEquivOfRingEquiv _ _ (RingEquiv.refl _) (by simpa using hpc.symm)
    exact e1.trans eSq
  let eFinal : Localization.AtPrime q ≃+* Localization.AtPrime P.asIdeal :=
    (eSq_QS.symm.trans eQRS.symm).trans eRP
  have hht_q : (2 : ℕ∞) ≤ q.height := by
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q)
    have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal (Localization.AtPrime P.asIdeal)
    have h3 := ringKrullDim_eq_of_ringEquiv eFinal
    rw [h1, h2] at h3
    have hEq := WithBot.coe_eq_coe.mp h3
    rwa [hEq]
  obtain ⟨a, b, ha, hb, hreg_q⟩ := ufd_exists_weaklyRegular_pair_S3 q hht_q
  obtain ⟨rs, hlen, hmem, hreg⟩ := exists_reg2_of_weaklyRegular ⟨q, hqp⟩ ha hb hreg_q
  rcases rs with _ | ⟨r1, _ | ⟨r2, _ | _⟩⟩ <;> simp at hlen
  have htr := isRegular_pair_of_ringEquiv eFinal (hmem r1 (by simp)) (hmem r2 (by simp)) hreg
  refine ⟨[eFinal r1, eFinal r2], rfl, ?_, htr.2.2⟩
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact htr.1
  · exact htr.2.1

/-! ### Chart 2: `D(x²)` (`rx2 ∉ P`) -/

abbrev P4 := MvPolynomial (Fin 4) ℂ
noncomputable abbrev S4 := Localization.Away (MvPolynomial.X (0 : Fin 4) : P4)
noncomputable def u4 : S4 := algebraMap P4 S4 (MvPolynomial.X 0)
noncomputable def s4 : S4 := algebraMap P4 S4 (MvPolynomial.X 1)
noncomputable def z4 : S4 := algebraMap P4 S4 (MvPolynomial.X 2)
noncomputable def w4 : S4 := algebraMap P4 S4 (MvPolynomial.X 3)
noncomputable def fHyp : S4 := w4 ^ 2 - u4 * z4 ^ 2
noncomputable abbrev BHyp := S4 ⧸ Ideal.span {fHyp}

lemma isSMulRegular_fHyp : IsSMulRegular S4 fHyp := by
  have hne : fHyp ≠ 0 := by
    let ev : P4 →+* ℂ := MvPolynomial.eval ![1, 0, 0, 1]
    have hu : IsUnit (ev (MvPolynomial.X 0)) := by simp [ev]
    let evS4 : S4 →+* ℂ := IsLocalization.Away.lift (MvPolynomial.X 0) (g := ev) hu
    intro h0
    have h1 := congrArg evS4 h0
    simp only [fHyp, u4, z4, w4, map_sub, map_pow, map_mul, map_zero, evS4,
      IsLocalization.Away.lift_eq, ev, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.cons_val_three] at h1
    norm_num at h1
  exact IsSMulRegular.of_right_eq_zero_of_smul fun a ha => (mul_eq_zero.mp ha).resolve_left hne

/-- Inclusion `ℂ[u, s, z] →ₐ[ℂ] ℂ[u, s, z, w]`. -/
noncomputable def incl34 : S3 →ₐ[ℂ] P4 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

lemma exists_rem_hyp (p : P4) :
    ∃ (q : P4) (A B : S3),
      p = (MvPolynomial.X 3 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2) * q +
        (incl34 A + MvPolynomial.X 3 * incl34 B) := by
  have hpow : ∀ n : ℕ, ∃ (q : P4) (A B : S3),
      (MvPolynomial.X (3 : Fin 4) : P4) ^ n =
        (MvPolynomial.X 3 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2) * q +
        (incl34 A + MvPolynomial.X 3 * incl34 B) := by
    intro n
    induction n with
    | zero => exact ⟨0, 1, 0, by simp⟩
    | succ n ih =>
      obtain ⟨q, A, B, hq⟩ := ih
      refine ⟨MvPolynomial.X 3 * q + incl34 B, vx * vz ^ 2 * B, A, ?_⟩
      rw [pow_succ', hq]
      have h1 : incl34 (vx * vz ^ 2 * B) = MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 * incl34 B := by
        simp [incl34, vx, vz]
      rw [h1]; ring
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨q₁, A₁, B₁, hp₁⟩ := h₁
    obtain ⟨q₂, A₂, B₂, hp₂⟩ := h₂
    refine ⟨q₁ + q₂, A₁ + A₂, B₁ + B₂, ?_⟩
    rw [hp₁, hp₂, map_add, map_add]; ring
  | monomial d c =>
    obtain ⟨q, A, B, hq⟩ := hpow (d 3)
    let d3 : Fin 3 →₀ ℕ := Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2)
    let m3 : S3 := MvPolynomial.monomial d3 c
    have hm_eq : MvPolynomial.monomial d c = incl34 m3 * MvPolynomial.X 3 ^ d 3 := by
      dsimp only [m3]
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, incl34, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_three]
      simp [d3, mul_assoc]
    refine ⟨incl34 m3 * q, m3 * A, m3 * B, ?_⟩
    rw [hm_eq, hq, map_mul, map_mul]; ring

/-- The hypersurface chart homomorphism `P4 →+* R0[x⁻²]`. -/
noncomputable def phiDx2P4 : P4 →+* Localization.Away rx2 :=
  (MvPolynomial.aeval ![algebraMap R0 (Localization.Away rx2) rx2,
    algebraMap R0 (Localization.Away rx2) rxy * IsLocalization.Away.invSelf rx2,
    algebraMap R0 (Localization.Away rx2) rz,
    algebraMap R0 (Localization.Away rx2) rxz] : P4 →ₐ[ℂ] Localization.Away rx2).toRingHom

lemma phiDx2P4_X0_isUnit : IsUnit (phiDx2P4 (MvPolynomial.X 0)) := by
  have : phiDx2P4 (MvPolynomial.X 0) = algebraMap R0 (Localization.Away rx2) rx2 := by
    simp [phiDx2P4]
  rw [this]; exact IsLocalization.Away.algebraMap_isUnit rx2

/-- The hypersurface chart homomorphism `S4 →+* R0[x⁻²]`. -/
noncomputable def phiDx2S4 : S4 →+* Localization.Away rx2 :=
  IsLocalization.Away.lift (MvPolynomial.X 0) (g := phiDx2P4) phiDx2P4_X0_isUnit

lemma phiDx2S4_fHyp : phiDx2S4 fHyp = 0 := by
  have h1 : phiDx2S4 u4 = algebraMap R0 (Localization.Away rx2) rx2 := by
    simp [phiDx2S4, u4, phiDx2P4]
  have h2 : phiDx2S4 z4 = algebraMap R0 (Localization.Away rx2) rz := by
    simp [phiDx2S4, z4, phiDx2P4]
  have h3 : phiDx2S4 w4 = algebraMap R0 (Localization.Away rx2) rxz := by
    simp [phiDx2S4, w4, phiDx2P4]
  rw [fHyp, map_sub, map_pow, map_mul, map_pow, h1, h2, h3]
  rw [← map_pow, ← map_pow, ← map_mul, ← map_sub]
  have hrel : rxz ^ 2 - rx2 * rz ^ 2 = 0 := by
    apply R0.ext; simp only [R0.val_sub, R0.val_pow, R0.val_mul, R0.val_zero, rxz, rx2, rz]; ring
  rw [hrel, map_zero]

/-- The hypersurface chart homomorphism `BHyp →+* R0[x⁻²]`. -/
noncomputable def phiDx2 : BHyp →+* Localization.Away rx2 :=
  Ideal.Quotient.lift (Ideal.span {fHyp}) phiDx2S4 (fun a ha => by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, phiDx2S4_fHyp, zero_mul])

lemma phiDx2_mk (a : S4) : phiDx2 (Ideal.Quotient.mk (Ideal.span {fHyp}) a) = phiDx2S4 a :=
  Ideal.Quotient.lift_mk _ _ _

lemma phiDx2S4_algebraMap (p : P4) : phiDx2S4 (algebraMap P4 S4 p) = phiDx2P4 p := by
  rw [phiDx2S4, IsLocalization.Away.lift_eq]

lemma phiDx2P4_C (c : ℂ) :
    phiDx2P4 (MvPolynomial.C c) = algebraMap R0 (Localization.Away rx2) (algebraMap ℂ R0 c) := by
  change (MvPolynomial.aeval _) (MvPolynomial.C c) = _
  rw [MvPolynomial.aeval_C]; rfl

lemma phiDx2P4_X0 : phiDx2P4 (MvPolynomial.X 0) = algebraMap R0 (Localization.Away rx2) rx2 := by
  simp [phiDx2P4]

lemma phiDx2P4_X1 :
    phiDx2P4 (MvPolynomial.X 1) =
      algebraMap R0 (Localization.Away rx2) rxy * IsLocalization.Away.invSelf rx2 := by
  simp [phiDx2P4]

lemma phiDx2P4_X2 : phiDx2P4 (MvPolynomial.X 2) = algebraMap R0 (Localization.Away rx2) rz := by
  simp [phiDx2P4]

lemma phiDx2P4_X3 : phiDx2P4 (MvPolynomial.X 3) = algebraMap R0 (Localization.Away rx2) rxz := by
  simp [phiDx2P4]

/-- The hypersurface chart isomorphism `BHyp = ℂ[u, u⁻¹, s, z, w]/(w² - u z²) ≃+* R0[x⁻²]`. -/
noncomputable def equiv_Dx2 : BHyp ≃+* Localization.Away rx2 := by
  let uR : Localization.Away rx2 := algebraMap R0 (Localization.Away rx2) rx2
  let uInv : Localization.Away rx2 := IsLocalization.Away.invSelf rx2
  let sR : Localization.Away rx2 := algebraMap R0 (Localization.Away rx2) rxy * uInv
  let zR : Localization.Away rx2 := algebraMap R0 (Localization.Away rx2) rz
  let wR : Localization.Away rx2 := algebraMap R0 (Localization.Away rx2) rxz
  have huR_inv : uR * uInv = 1 := IsLocalization.Away.mul_invSelf rx2
  let φP4 : P4 →+* Localization.Away rx2 := phiDx2P4
  let φS4 : S4 →+* Localization.Away rx2 := phiDx2S4
  have hφ_fHyp : φS4 fHyp = 0 := phiDx2S4_fHyp
  let φ : BHyp →+* Localization.Away rx2 := phiDx2
  have hsurj : Function.Surjective φ := by
    have hrange_C : ∀ c : ℂ, algebraMap R0 (Localization.Away rx2) (algebraMap ℂ R0 c) ∈ φ.range := by
      intro c
      refine ⟨Ideal.Quotient.mk _ (algebraMap P4 S4 (MvPolynomial.C c)), ?_⟩
      change phiDx2S4 (algebraMap P4 S4 (MvPolynomial.C c)) = _
      rw [phiDx2S4_algebraMap, phiDx2P4_C]
    have hrange_rx2 : uR ∈ φ.range :=
      ⟨Ideal.Quotient.mk _ u4, by
        change phiDx2S4 (algebraMap P4 S4 (MvPolynomial.X 0)) = uR
        rw [phiDx2S4_algebraMap, phiDx2P4_X0]⟩
    have hrange_uInv : uInv ∈ φ.range := by
      refine ⟨Ideal.Quotient.mk _ (IsLocalization.Away.invSelf (MvPolynomial.X 0 : P4)), ?_⟩
      change phiDx2S4 (IsLocalization.Away.invSelf (MvPolynomial.X 0 : P4)) = uInv
      apply (IsLocalization.Away.algebraMap_isUnit rx2).mul_left_cancel
      have h1 := congrArg phiDx2S4 (IsLocalization.Away.mul_invSelf (S := S4) (MvPolynomial.X 0 : P4))
      rw [map_mul, map_one, phiDx2S4_algebraMap, phiDx2P4_X0] at h1
      exact h1.trans huR_inv.symm
    have hrange_sR : sR ∈ φ.range :=
      ⟨Ideal.Quotient.mk _ s4, by
        change phiDx2S4 (algebraMap P4 S4 (MvPolynomial.X 1)) = sR
        rw [phiDx2S4_algebraMap, phiDx2P4_X1]⟩
    have hrange_rxy : algebraMap R0 (Localization.Away rx2) rxy ∈ φ.range := by
      have heq : uR * sR = algebraMap R0 (Localization.Away rx2) rxy := by
        dsimp only [sR]; rw [← mul_assoc, mul_comm uR, mul_assoc, huR_inv, mul_one]
      rw [← heq]; exact φ.range.mul_mem hrange_rx2 hrange_sR
    have hrange_ry2 : algebraMap R0 (Localization.Away rx2) ry2 ∈ φ.range := by
      have heq : uR * sR ^ 2 = algebraMap R0 (Localization.Away rx2) ry2 := by
        have hrel : rxy ^ 2 = rx2 * ry2 := by
          apply R0.ext; simp only [R0.val_pow, R0.val_mul, rxy, rx2, ry2]; ring
        dsimp only [sR]
        calc uR * (algebraMap R0 _ rxy * uInv) ^ 2
            = (uR * uInv) * (algebraMap R0 _ (rxy ^ 2) * uInv) := by rw [map_pow]; ring
          _ = algebraMap R0 _ (rx2 * ry2) * uInv := by rw [huR_inv, one_mul, hrel]
          _ = (uR * uInv) * algebraMap R0 _ ry2 := by rw [map_mul]; ring
          _ = algebraMap R0 _ ry2 := by rw [huR_inv, one_mul]
      rw [← heq]; exact φ.range.mul_mem hrange_rx2 (φ.range.pow_mem hrange_sR 2)
    have hrange_rz : zR ∈ φ.range :=
      ⟨Ideal.Quotient.mk _ z4, by
        change phiDx2S4 (algebraMap P4 S4 (MvPolynomial.X 2)) = zR
        rw [phiDx2S4_algebraMap, phiDx2P4_X2]⟩
    have hrange_rxz : wR ∈ φ.range :=
      ⟨Ideal.Quotient.mk _ w4, by
        change phiDx2S4 (algebraMap P4 S4 (MvPolynomial.X 3)) = wR
        rw [phiDx2S4_algebraMap, phiDx2P4_X3]⟩
    have hrange_ryz : algebraMap R0 (Localization.Away rx2) ryz ∈ φ.range := by
      have heq : sR * wR = algebraMap R0 (Localization.Away rx2) ryz := by
        have hrel : rxy * rxz = rx2 * ryz := by
          apply R0.ext; simp only [R0.val_mul, rxy, rxz, rx2, ryz]; ring
        dsimp only [sR, wR]
        calc algebraMap R0 _ rxy * uInv * algebraMap R0 _ rxz
            = algebraMap R0 _ (rxy * rxz) * uInv := by rw [map_mul]; ring
          _ = algebraMap R0 _ (rx2 * ryz) * uInv := by rw [hrel]
          _ = (uR * uInv) * algebraMap R0 _ ryz := by rw [map_mul]; ring
          _ = algebraMap R0 _ ryz := by rw [huR_inv, one_mul]
      rw [← heq]; exact φ.range.mul_mem hrange_sR hrange_rxz
    have hrange_R0 : ∀ r : R0, algebraMap R0 (Localization.Away rx2) r ∈ φ.range := by
      let sub : Subalgebra ℂ R0 :=
        { carrier := { r : R0 | algebraMap R0 (Localization.Away rx2) r ∈ φ.range }
          mul_mem' := fun {a b} ha hb => by
            change algebraMap R0 _ (a * b) ∈ φ.range; rw [map_mul]; exact φ.range.mul_mem ha hb
          one_mem' := by change algebraMap R0 _ 1 ∈ φ.range; rw [map_one]; exact φ.range.one_mem
          add_mem' := fun {a b} ha hb => by
            change algebraMap R0 _ (a + b) ∈ φ.range; rw [map_add]; exact φ.range.add_mem ha hb
          zero_mem' := by change algebraMap R0 _ 0 ∈ φ.range; rw [map_zero]; exact φ.range.zero_mem
          algebraMap_mem' := hrange_C }
      have hle : Algebra.adjoin ℂ ({rx2, rxy, ry2, rz, rxz, ryz} : Set R0) ≤ sub := by
        rw [Algebra.adjoin_le_iff]
        intro r hr
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hrange_rx2
        · exact hrange_rxy
        · exact hrange_ry2
        · exact hrange_rz
        · exact hrange_rxz
        · exact hrange_ryz
      rw [adjoin_six_eq_top, top_le_iff] at hle
      intro r
      have hmem : r ∈ sub := by rw [hle]; trivial
      exact hmem
    intro y
    obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers rx2) y
    have hy_eq : y = algebraMap R0 (Localization.Away rx2) r * uInv ^ n := by
      have hpow_inv : algebraMap R0 (Localization.Away rx2) (rx2 ^ n) * uInv ^ n = 1 := by
        rw [map_pow, ← mul_pow, huR_inv, one_pow]
      calc y = y * (algebraMap R0 _ (rx2 ^ n) * uInv ^ n) := by rw [hpow_inv, mul_one]
        _ = (y * algebraMap R0 _ (rx2 ^ n)) * uInv ^ n := by rw [mul_assoc]
        _ = algebraMap R0 _ r * uInv ^ n := by rw [hy]
    rw [hy_eq]
    exact φ.range.mul_mem (hrange_R0 r) (φ.range.pow_mem hrange_uInv n)
  have hinj : Function.Injective φ := by
    classical
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | _ a =>
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (MvPolynomial.X (0 : Fin 4) : P4)) a
    have hp0 : φS4 (algebraMap P4 S4 p) = 0 := by
      have h1 : φS4 a = 0 := hx
      have h2 := congrArg φS4 ha
      rw [map_mul, h1, zero_mul] at h2
      exact h2.symm
    obtain ⟨q, A, B, hp_eq⟩ := exists_rem_hyp p
    have hrem0 : φP4 (incl34 A + MvPolynomial.X 3 * incl34 B) = 0 := by
      have h1 : φP4 p = 0 := by
        change phiDx2P4 p = 0
        rw [← phiDx2S4_algebraMap]; exact hp0
      have hf0 : φP4 (MvPolynomial.X 3 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2) = 0 := by
        change phiDx2P4 (MvPolynomial.X 3 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2) = 0
        rw [← phiDx2S4_algebraMap, map_sub, map_pow, map_mul, map_pow]
        exact phiDx2S4_fHyp
      rw [hp_eq, map_add, map_mul, hf0, zero_mul, zero_add] at h1
      exact h1
    let M : ℕ := max (A.support.sup fun d => d 1) (B.support.sup fun d => d 1)
    have hA_le : ∀ d ∈ A.support, d 1 ≤ M := fun d hd =>
      le_trans (Finset.le_sup (f := fun d : Fin 3 →₀ ℕ => d 1) hd) (le_max_left _ _)
    have hB_le : ∀ d ∈ B.support, d 1 ≤ M := fun d hd =>
      le_trans (Finset.le_sup (f := fun d : Fin 3 →₀ ℕ => d 1) hd) (le_max_right _ _)
    let termA : (Fin 3 →₀ ℕ) → R0 := fun d =>
      algebraMap ℂ R0 (A.coeff d) * rx2 ^ (M - d 1 + d 0) * rxy ^ (d 1) * rz ^ (d 2)
    let termB : (Fin 3 →₀ ℕ) → R0 := fun d =>
      algebraMap ℂ R0 (B.coeff d) * rx2 ^ (M - d 1 + d 0) * rxy ^ (d 1) * rz ^ (d 2) * rxz
    have htermA_img : ∀ d ∈ A.support,
        uR ^ M * φP4 (incl34 (MvPolynomial.monomial d (A.coeff d))) =
          algebraMap R0 (Localization.Away rx2) (termA d) := by
      intro d hd
      have hle : d 1 ≤ M := hA_le d hd
      have hmon : incl34 (MvPolynomial.monomial d (A.coeff d)) =
          MvPolynomial.C (A.coeff d) * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 *
            MvPolynomial.X 2 ^ d 2) := by
        rw [MvPolynomial.monomial_eq, map_mul, incl34, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_three]
        simp only [map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_assoc]
      rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      have hC : φP4 (MvPolynomial.C (A.coeff d)) =
          algebraMap R0 (Localization.Away rx2) (algebraMap ℂ R0 (A.coeff d)) := phiDx2P4_C _
      have hX0 : φP4 (MvPolynomial.X 0) = uR := phiDx2P4_X0
      have hX1 : φP4 (MvPolynomial.X 1) = sR := phiDx2P4_X1
      have hX2 : φP4 (MvPolynomial.X 2) = zR := phiDx2P4_X2
      rw [hC, hX0, hX1, hX2]
      have hsplit : uR ^ M = uR ^ (M - d 1) * uR ^ d 1 := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have hcancel : uR ^ d 1 * sR ^ d 1 = algebraMap R0 (Localization.Away rx2) (rxy ^ d 1) := by
        dsimp only [sR]; rw [mul_pow, ← mul_assoc, mul_comm (uR ^ d 1), mul_assoc, ← mul_pow,
          huR_inv, one_pow, mul_one, map_pow]
      simp only [termA, map_mul, map_pow]
      calc uR ^ M * (algebraMap R0 _ (algebraMap ℂ R0 (A.coeff d)) * (uR ^ d 0 * sR ^ d 1 * zR ^ d 2))
          = algebraMap R0 _ (algebraMap ℂ R0 (A.coeff d)) * ((uR ^ (M - d 1) * uR ^ d 0) *
              (uR ^ d 1 * sR ^ d 1) * zR ^ d 2) := by rw [hsplit]; ring
        _ = algebraMap R0 _ (algebraMap ℂ R0 (A.coeff d)) * uR ^ (M - d 1 + d 0) *
              algebraMap R0 _ rxy ^ d 1 * zR ^ d 2 := by
            rw [← pow_add, hcancel, map_pow]; ring
    have htermB_img : ∀ d ∈ B.support,
        uR ^ M * (φP4 (MvPolynomial.X 3) * φP4 (incl34 (MvPolynomial.monomial d (B.coeff d)))) =
          algebraMap R0 (Localization.Away rx2) (termB d) := by
      intro d hd
      have hle : d 1 ≤ M := hB_le d hd
      have hmon : incl34 (MvPolynomial.monomial d (B.coeff d)) =
          MvPolynomial.C (B.coeff d) * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 *
            MvPolynomial.X 2 ^ d 2) := by
        rw [MvPolynomial.monomial_eq, map_mul, incl34, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_three]
        simp only [map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_assoc]
      rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      have hC : φP4 (MvPolynomial.C (B.coeff d)) =
          algebraMap R0 (Localization.Away rx2) (algebraMap ℂ R0 (B.coeff d)) := phiDx2P4_C _
      have hX0 : φP4 (MvPolynomial.X 0) = uR := phiDx2P4_X0
      have hX1 : φP4 (MvPolynomial.X 1) = sR := phiDx2P4_X1
      have hX2 : φP4 (MvPolynomial.X 2) = zR := phiDx2P4_X2
      have hX3 : φP4 (MvPolynomial.X 3) = wR := phiDx2P4_X3
      rw [hC, hX0, hX1, hX2, hX3]
      have hsplit : uR ^ M = uR ^ (M - d 1) * uR ^ d 1 := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have hcancel : uR ^ d 1 * sR ^ d 1 = algebraMap R0 (Localization.Away rx2) (rxy ^ d 1) := by
        dsimp only [sR]; rw [mul_pow, ← mul_assoc, mul_comm (uR ^ d 1), mul_assoc, ← mul_pow,
          huR_inv, one_pow, mul_one, map_pow]
      simp only [termB, map_mul, map_pow]
      calc uR ^ M * (wR * (algebraMap R0 _ (algebraMap ℂ R0 (B.coeff d)) * (uR ^ d 0 * sR ^ d 1 * zR ^ d 2)))
          = algebraMap R0 _ (algebraMap ℂ R0 (B.coeff d)) * ((uR ^ (M - d 1) * uR ^ d 0) *
              (uR ^ d 1 * sR ^ d 1) * zR ^ d 2) * wR := by rw [hsplit]; ring
        _ = algebraMap R0 _ (algebraMap ℂ R0 (B.coeff d)) * uR ^ (M - d 1 + d 0) *
              algebraMap R0 _ rxy ^ d 1 * zR ^ d 2 * wR := by
            rw [← pow_add, hcancel, map_pow]; ring
    have hsumR0 : (∑ d ∈ A.support, termA d) + (∑ d ∈ B.support, termB d) = 0 := by
      have hinj_loc : Function.Injective (algebraMap R0 (Localization.Away rx2)) :=
        IsLocalization.injective (M := Submonoid.powers rx2) (Localization.Away rx2) (by
          rintro x ⟨k, rfl⟩
          exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k rx2_ne_zero))
      apply hinj_loc
      rw [map_zero, map_add, map_sum, map_sum]
      have hA_sum : ∑ d ∈ A.support, algebraMap R0 (Localization.Away rx2) (termA d) =
          uR ^ M * φP4 (incl34 A) := by
        conv_rhs => rw [A.as_sum, map_sum, map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d hd => (htermA_img d hd).symm
      have hB_sum : ∑ d ∈ B.support, algebraMap R0 (Localization.Away rx2) (termB d) =
          uR ^ M * (φP4 (MvPolynomial.X 3) * φP4 (incl34 B)) := by
        conv_rhs => rw [B.as_sum, map_sum, map_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d hd => (htermB_img d hd).symm
      rw [hA_sum, hB_sum, ← mul_add, ← map_mul, ← map_add, hrem0, mul_zero]
    let expA : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun d =>
      Finsupp.single 0 (2 * (M - d 1 + d 0) + d 1) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2)
    let expB : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun d =>
      Finsupp.single 0 (2 * (M - d 1 + d 0) + d 1 + 1) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2 + 1)
    have htermA_S3 : ∀ d : Fin 3 →₀ ℕ,
        (termA d).val = MvPolynomial.monomial (expA d) (A.coeff d) := fun d => by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      simp only [termA, expA, R0.val_mul, R0.val_pow, R0.val_algebraMap,
        rx2, rxy, rz, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ite_true,
        ite_false, add_zero, zero_add, vx, vy, vz, mul_pow, pow_add, pow_mul]
      ring
    have htermB_S3 : ∀ d : Fin 3 →₀ ℕ,
        (termB d).val = MvPolynomial.monomial (expB d) (B.coeff d) := fun d => by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      simp only [termB, expB, R0.val_mul, R0.val_pow, R0.val_algebraMap,
        rx2, rxy, rz, rxz, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
        ite_true, ite_false, add_zero, zero_add, vx, vy, vz, mul_pow, pow_add, pow_mul, pow_succ]
      ring
    have hsumS3 : (∑ d ∈ A.support, MvPolynomial.monomial (expA d) (A.coeff d)) +
        (∑ d ∈ B.support, MvPolynomial.monomial (expB d) (B.coeff d)) = 0 := by
      have h1 := congrArg R0.val hsumR0
      simp only [R0.val_add, R0.val_finsetSum, R0.val_zero, htermA_S3, htermB_S3] at h1
      exact h1
    have hexp_ne : ∀ d₁ ∈ A.support, ∀ d₂ ∈ B.support, expA d₁ ≠ expB d₂ := by
      intro d₁ h1 d₂ h2 heq
      have h0 := congrArg (fun u : Fin 3 →₀ ℕ => u 0) heq
      have h1' := congrArg (fun u : Fin 3 →₀ ℕ => u 1) heq
      simp only [expA, expB, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
        ite_true, ite_false, add_zero, zero_add] at h0 h1'
      omega
    have hexpA_inj : ∀ d₁ ∈ A.support, ∀ d₂ ∈ A.support, expA d₁ = expA d₂ → d₁ = d₂ := by
      intro d₁ h1 d₂ h2 heq
      have hle1 := hA_le d₁ h1; have hle2 := hA_le d₂ h2
      have c0 := congrArg (fun u : Fin 3 →₀ ℕ => u 0) heq
      have c1 := congrArg (fun u : Fin 3 →₀ ℕ => u 1) heq
      have c2 := congrArg (fun u : Fin 3 →₀ ℕ => u 2) heq
      simp only [expA, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
        ite_true, ite_false, add_zero, zero_add] at c0 c1 c2
      apply Finsupp.ext; intro i; fin_cases i
      · change d₁ 0 = d₂ 0; omega
      · change d₁ 1 = d₂ 1; exact c1
      · change d₁ 2 = d₂ 2; exact c2
    have hexpB_inj : ∀ d₁ ∈ B.support, ∀ d₂ ∈ B.support, expB d₁ = expB d₂ → d₁ = d₂ := by
      intro d₁ h1 d₂ h2 heq
      have hle1 := hB_le d₁ h1; have hle2 := hB_le d₂ h2
      have c0 := congrArg (fun u : Fin 3 →₀ ℕ => u 0) heq
      have c1 := congrArg (fun u : Fin 3 →₀ ℕ => u 1) heq
      have c2 := congrArg (fun u : Fin 3 →₀ ℕ => u 2) heq
      simp only [expB, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
        ite_true, ite_false, add_zero, zero_add] at c0 c1 c2
      apply Finsupp.ext; intro i; fin_cases i
      · change d₁ 0 = d₂ 0; omega
      · change d₁ 1 = d₂ 1; exact c1
      · change d₁ 2 = d₂ 2; omega
    have hA0 : A = 0 := by
      ext d
      rw [MvPolynomial.coeff_zero]
      by_cases hd : d ∈ A.support
      · have h0 := congrArg (fun f : S3 => f.coeff (expA d)) hsumS3
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_sum] at h0
        have hsumA : ∑ e ∈ A.support, (MvPolynomial.monomial (expA e) (A.coeff e)).coeff (expA d) =
            A.coeff d := by
          rw [Finset.sum_eq_single d]
          · simp
          · intro e he hed
            rw [MvPolynomial.coeff_monomial, if_neg (fun heq => hed (hexpA_inj e he d hd heq))]
          · intro hni; exact (hni hd).elim
        have hsumB : ∑ e ∈ B.support, (MvPolynomial.monomial (expB e) (B.coeff e)).coeff (expA d) = 0 := by
          apply Finset.sum_eq_zero; intro e he
          rw [MvPolynomial.coeff_monomial, if_neg (hexp_ne d hd e he).symm]
        rw [hsumA, hsumB, add_zero] at h0; exact h0
      · exact MvPolynomial.notMem_support_iff.mp hd
    have hB0 : B = 0 := by
      ext d
      rw [MvPolynomial.coeff_zero]
      by_cases hd : d ∈ B.support
      · have h0 := congrArg (fun f : S3 => f.coeff (expB d)) hsumS3
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_sum] at h0
        have hsumA : ∑ e ∈ A.support, (MvPolynomial.monomial (expA e) (A.coeff e)).coeff (expB d) = 0 := by
          apply Finset.sum_eq_zero; intro e he
          rw [MvPolynomial.coeff_monomial, if_neg (hexp_ne e he d hd)]
        have hsumB : ∑ e ∈ B.support, (MvPolynomial.monomial (expB e) (B.coeff e)).coeff (expB d) =
            B.coeff d := by
          rw [Finset.sum_eq_single d]
          · simp
          · intro e he hed
            rw [MvPolynomial.coeff_monomial, if_neg (fun heq => hed (hexpB_inj e he d hd heq))]
          · intro hni; exact (hni hd).elim
        rw [hsumA, hsumB, zero_add] at h0; exact h0
      · exact MvPolynomial.notMem_support_iff.mp hd
    rw [hA0, hB0, map_zero, mul_zero, add_zero, add_zero] at hp_eq
    have hp_span : algebraMap P4 S4 p ∈ Ideal.span {fHyp} := by
      rw [hp_eq, map_mul, Ideal.mem_span_singleton]
      exact ⟨algebraMap P4 S4 q, by simp [fHyp, u4, z4, w4]⟩
    have ha_span : a ∈ Ideal.span {fHyp} := by
      have hu : IsUnit (algebraMap P4 S4 (MvPolynomial.X (0 : Fin 4) ^ n)) := by
        rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit _).pow n
      obtain ⟨u, hu⟩ := hu
      have h1 : a = algebraMap P4 S4 p * (↑u⁻¹ : S4) := by
        rw [← ha, ← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [h1]; exact Ideal.mul_mem_right _ _ hp_span
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha_span
  exact RingEquiv.ofBijective φ ⟨hinj, hsurj⟩

lemma isGorensteinRing_away_rx2 : IsGorensteinRing (Localization.Away rx2) := by
  have hgdS4 : HasGlobalDimLE S4 4 :=
    hasGlobalDimLE_localization (Submonoid.powers (MvPolynomial.X (0 : Fin 4) : P4))
      (hasGlobalDimLE_mvPolynomial_fin ℂ 4)
  have hinjS4 : HasInjectiveDimensionLE (ModuleCat.of S4 S4) 4 :=
    hasInjectiveDimensionLE_of_hasGlobalDimLE hgdS4 _
  have hinjB : HasInjectiveDimensionLE (ModuleCat.of BHyp BHyp) 3 :=
    hasInjectiveDimensionLE_quot_of_regular fHyp isSMulRegular_fHyp hinjS4
  have : IsNoetherianRing S4 :=
    IsLocalization.isNoetherianRing (Submonoid.powers (MvPolynomial.X (0 : Fin 4) : P4)) _ inferInstance
  have : IsNoetherianRing BHyp := Ideal.Quotient.isNoetherianRing _
  exact isGorensteinRing_of_ringEquiv equiv_Dx2
    (isGorensteinRing_of_hasInjectiveDimensionLE hinjB)

lemma chart_Dx2_gorenstein (P : PrimeSpectrum R0) (hx : rx2 ∉ P.asIdeal) :
    IsGorensteinLocal (Localization.AtPrime P.asIdeal) := by
  have : P.asIdeal.IsPrime := P.isPrime
  exact isGorensteinLocal_atPrime_of_localization (Submonoid.powers rx2)
    isGorensteinRing_away_rx2 P (disjoint_powers_of_not_mem P.asIdeal hx)

/-- Dual-number ring `R[ε]/(ε²)` for checking `S₂` on the chart `D(x²)`. -/
structure DualNum (R : Type) where
  fst : R
  snd : R

lemma DualNum.ext {R : Type} {x y : DualNum R} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := by
  cases x; cases y; cases h1; cases h2; rfl

instance instCommRingDualNum (R : Type) [CommRing R] : CommRing (DualNum R) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩
  one := ⟨1, 0⟩
  add_assoc a b c := DualNum.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := DualNum.ext (zero_add _) (zero_add _)
  add_zero a := DualNum.ext (add_zero _) (add_zero _)
  add_comm a b := DualNum.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := DualNum.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := DualNum.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero a := DualNum.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := DualNum.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := DualNum.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := DualNum.ext (SubNegMonoid.zsmul_succ' n a.fst) (SubNegMonoid.zsmul_succ' n a.snd)
  zsmul_neg' n a := DualNum.ext (SubNegMonoid.zsmul_neg' n a.fst) (SubNegMonoid.zsmul_neg' n a.snd)
  mul_assoc a b c := DualNum.ext (mul_assoc _ _ _) (by
    change (a.fst * b.fst) * c.snd + (a.fst * b.snd + a.snd * b.fst) * c.fst =
      a.fst * (b.fst * c.snd + b.snd * c.fst) + a.snd * (b.fst * c.fst); ring)
  one_mul a := DualNum.ext (one_mul _) (by change 1 * a.snd + 0 * a.fst = a.snd; ring)
  mul_one a := DualNum.ext (mul_one _) (by change a.fst * 0 + a.snd * 1 = a.snd; ring)
  left_distrib a b c := DualNum.ext (mul_add _ _ _) (by
    change a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) =
      (a.fst * b.snd + a.snd * b.fst) + (a.fst * c.snd + a.snd * c.fst); ring)
  right_distrib a b c := DualNum.ext (add_mul _ _ _) (by
    change (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst =
      (a.fst * c.snd + a.snd * c.fst) + (b.fst * c.snd + b.snd * c.fst); ring)
  zero_mul a := DualNum.ext (zero_mul _) (by change 0 * a.snd + 0 * a.fst = 0; ring)
  mul_zero a := DualNum.ext (mul_zero _) (by change a.fst * 0 + a.snd * 0 = 0; ring)
  mul_comm a b := DualNum.ext (mul_comm _ _) (by
    change a.fst * b.snd + a.snd * b.fst = b.fst * a.snd + b.snd * a.fst; ring)

@[simp] lemma DualNum.add_fst {R : Type} [CommRing R] (x y : DualNum R) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma DualNum.add_snd {R : Type} [CommRing R] (x y : DualNum R) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma DualNum.sub_fst {R : Type} [CommRing R] (x y : DualNum R) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma DualNum.sub_snd {R : Type} [CommRing R] (x y : DualNum R) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma DualNum.mul_fst {R : Type} [CommRing R] (x y : DualNum R) : (x * y).fst = x.fst * y.fst := rfl
@[simp] lemma DualNum.mul_snd {R : Type} [CommRing R] (x y : DualNum R) : (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl
@[simp] lemma DualNum.zero_fst {R : Type} [CommRing R] : (0 : DualNum R).fst = 0 := rfl
@[simp] lemma DualNum.zero_snd {R : Type} [CommRing R] : (0 : DualNum R).snd = 0 := rfl
@[simp] lemma DualNum.one_fst {R : Type} [CommRing R] : (1 : DualNum R).fst = 1 := rfl
@[simp] lemma DualNum.one_snd {R : Type} [CommRing R] : (1 : DualNum R).snd = 0 := rfl

noncomputable abbrev S2us := Localization.Away (MvPolynomial.X (0 : Fin 2) : S2)
noncomputable def zB : BHyp := Ideal.Quotient.mk (Ideal.span {fHyp}) z4
noncomputable def wB : BHyp := Ideal.Quotient.mk (Ideal.span {fHyp}) w4
noncomputable def uB : BHyp := Ideal.Quotient.mk (Ideal.span {fHyp}) u4
noncomputable def sB : BHyp := Ideal.Quotient.mk (Ideal.span {fHyp}) s4

lemma equiv_Dx2_zB : equiv_Dx2 zB = algebraMap R0 (Localization.Away rx2) rz := by
  change phiDx2 (Ideal.Quotient.mk (Ideal.span {fHyp}) z4) = _
  rw [phiDx2, Ideal.Quotient.lift_mk, phiDx2S4, z4, IsLocalization.Away.lift_eq]
  simp [phiDx2P4]

lemma wB_sq_eq : wB ^ 2 = uB * zB ^ 2 := by
  have h0 : Ideal.Quotient.mk (Ideal.span {fHyp}) fHyp = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [fHyp, map_sub, map_pow, map_mul, map_pow] at h0
  exact sub_eq_zero.mp h0

noncomputable def ιS2B : S2 →+* BHyp :=
  (MvPolynomial.aeval ![uB, sB] : S2 →ₐ[ℂ] BHyp).toRingHom

lemma ιS2B_X0_isUnit : IsUnit (ιS2B (MvPolynomial.X 0)) := by
  have : ιS2B (MvPolynomial.X 0) = uB := by simp [ιS2B]
  rw [this]
  exact (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X (0 : Fin 4) : P4)).map
    (Ideal.Quotient.mk (Ideal.span {fHyp}))

noncomputable def ιusB : S2us →+* BHyp :=
  IsLocalization.Away.lift (MvPolynomial.X 0) (g := ιS2B) ιS2B_X0_isUnit

lemma ιusB_algebraMap (p : S2) : ιusB (algebraMap S2 S2us p) = ιS2B p := by
  rw [ιusB, IsLocalization.Away.lift_eq]

/-- Auxiliary kernel height & generators on `BHyp` for chart `D(x²)`. -/
lemma chart_Dx2_ker_aux :
    ∃ πus : BHyp →+* S2us,
      (∀ y : S2us, πus (ιusB y) = y) ∧
      (RingHom.ker πus).height ≤ 1 ∧
      RingHom.ker πus ≤ Ideal.span ({zB, wB} : Set BHyp) := by
  have : IsNoetherianRing S4 :=
    IsLocalization.isNoetherianRing (Submonoid.powers (MvPolynomial.X (0 : Fin 4) : P4)) _ inferInstance
  have : IsNoetherianRing BHyp := Ideal.Quotient.isNoetherianRing _
  have : IsDomain (Localization.Away rx2) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers rx2) (by
      rintro x ⟨k, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k rx2_ne_zero))
  have : IsDomain BHyp := equiv_Dx2.isDomain_iff.mpr inferInstance
  have : IsDomain S2us :=
    IsLocalization.isDomain_localization (M := Submonoid.powers (MvPolynomial.X (0 : Fin 2) : S2)) (by
      rintro x ⟨k, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (MvPolynomial.X_ne_zero 0)))
  let u2 : S2us := algebraMap S2 S2us (MvPolynomial.X 0)
  let s2 : S2us := algebraMap S2 S2us (MvPolynomial.X 1)
  let πP4 : P4 →+* S2us := (MvPolynomial.aeval ![u2, s2, (0 : S2us), 0] : P4 →ₐ[ℂ] S2us).toRingHom
  have hπP4_u : IsUnit (πP4 (MvPolynomial.X 0)) := by
    have : πP4 (MvPolynomial.X 0) = u2 := by simp [πP4]
    rw [this]; exact IsLocalization.Away.algebraMap_isUnit _
  let πS4 : S4 →+* S2us := IsLocalization.Away.lift (MvPolynomial.X 0) (g := πP4) hπP4_u
  have hπS4_fHyp : πS4 fHyp = 0 := by simp [πS4, fHyp, u4, z4, w4, πP4]
  let πus : BHyp →+* S2us :=
    Ideal.Quotient.lift (Ideal.span {fHyp}) πS4 (fun a ha => by
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, hπS4_fHyp, zero_mul])
  have hπus_mk : ∀ a : S4, πus (Ideal.Quotient.mk (Ideal.span {fHyp}) a) = πS4 a := fun _ =>
    Ideal.Quotient.lift_mk _ _ _
  have hπus_uB : πus uB = u2 := by rw [uB, hπus_mk, u4, IsLocalization.Away.lift_eq]; simp [πP4]
  have hπus_sB : πus sB = s2 := by rw [sB, hπus_mk, s4, IsLocalization.Away.lift_eq]; simp [πP4]
  have hπus_zB : πus zB = 0 := by rw [zB, hπus_mk, z4, IsLocalization.Away.lift_eq]; simp [πP4]
  have hπ_ι : ∀ y : S2us, πus (ιusB y) = y := by
    have hcomp : πus.comp ιusB = RingHom.id S2us := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X (0 : Fin 2) : S2))
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply]
        change πus (ιusB (algebraMap S2 S2us (MvPolynomial.C c))) = algebraMap S2 S2us (MvPolynomial.C c)
        rw [ιusB_algebraMap]
        have hC_B : ιS2B (MvPolynomial.C c) =
            Ideal.Quotient.mk (Ideal.span {fHyp}) (algebraMap P4 S4 (MvPolynomial.C c)) := by
          change (MvPolynomial.aeval ![uB, sB]) (MvPolynomial.C c) = _
          rw [MvPolynomial.aeval_C]; rfl
        rw [hC_B, hπus_mk, IsLocalization.Away.lift_eq]
        change (MvPolynomial.aeval ![u2, s2, (0 : S2us), 0]) (MvPolynomial.C c) = _
        rw [MvPolynomial.aeval_C]; rfl
      · intro i
        simp only [RingHom.comp_apply, RingHom.id_apply]
        change πus (ιusB (algebraMap S2 S2us (MvPolynomial.X i))) = algebraMap S2 S2us (MvPolynomial.X i)
        rw [ιusB_algebraMap]
        fin_cases i
        · change πus (ιS2B (MvPolynomial.X 0)) = u2
          have : ιS2B (MvPolynomial.X 0) = uB := by simp [ιS2B]
          rw [this, hπus_uB]
        · change πus (ιS2B (MvPolynomial.X 1)) = s2
          have : ιS2B (MvPolynomial.X 1) = sB := by simp [ιS2B]
          rw [this, hπus_sB]
    intro y; exact congrArg (fun f : S2us →+* S2us => f y) hcomp
  let K : Ideal BHyp := RingHom.ker πus
  have hKp : K.IsPrime := by
    refine ⟨?_, fun {a b} hab => ?_⟩
    · intro htop
      have h1 : (1 : BHyp) ∈ K := htop ▸ Submodule.mem_top
      simp only [K, RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
    · simp only [K, RingHom.mem_ker, map_mul] at hab ⊢
      exact mul_eq_zero.mp hab
  have hK_le_span : K ≤ Ideal.span ({zB, wB} : Set BHyp) := by
    intro q hq
    induction q using Submodule.Quotient.induction_on with | _ a =>
    obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, ha⟩ :=
      IsLocalization.surj (Submonoid.powers (MvPolynomial.X (0 : Fin 4) : P4)) a
    have hp0 : πP4 p = 0 := by
      have h1 : πS4 a = 0 := hq
      have h2 := congrArg πS4 ha
      rw [map_mul, h1, zero_mul] at h2
      simpa [πS4] using h2.symm
    have hcoeff0 : ∀ d : Fin 4 →₀ ℕ, d 2 = 0 → d 3 = 0 → p.coeff d = 0 := by
      intro d hd2 hd3
      let proj : P4 →ₐ[ℂ] S2 := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : S2), 0]
      have hproj0 : proj p = 0 := by
        have hinj2 : Function.Injective (algebraMap S2 S2us) :=
          IsLocalization.injective (M := Submonoid.powers (MvPolynomial.X (0 : Fin 2) : S2)) S2us (by
            rintro x ⟨k, rfl⟩
            exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (MvPolynomial.X_ne_zero 0)))
        apply hinj2
        rw [map_zero]
        have heq : (algebraMap S2 S2us).comp proj.toRingHom = πP4 := by
          apply MvPolynomial.ringHom_ext
          · intro c
            change algebraMap S2 S2us ((MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : S2), 0])
              (MvPolynomial.C c)) = (MvPolynomial.aeval ![u2, s2, (0 : S2us), 0]) (MvPolynomial.C c)
            rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; rfl
          · intro i; fin_cases i <;> simp [proj, πP4, u2, s2]
        have := congrArg (fun f : P4 →+* S2us => f p) heq
        exact this.trans hp0
      let e : Fin 2 →₀ ℕ := Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)
      have hproj_coeff : ∀ f : P4, (proj f).coeff e = f.coeff d := by
        intro f
        induction f using MvPolynomial.induction_on' with
        | add f₁ f₂ h₁ h₂ => simp only [map_add, MvPolynomial.coeff_add, h₁, h₂]
        | monomial s c =>
          have hm : proj (MvPolynomial.monomial s c) =
              MvPolynomial.C c * (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1 *
                (0 : S2) ^ s 2 * (0 : S2) ^ s 3) := by
            rw [MvPolynomial.monomial_eq, map_mul]
            dsimp only [proj]
            rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
            rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fin.prod_univ_four]
            simp only [map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
          rw [hm]
          by_cases h23 : s 2 = 0 ∧ s 3 = 0
          · rw [h23.1, h23.2, pow_zero, mul_one, mul_one]
            let e' : Fin 2 →₀ ℕ := Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)
            have he' : MvPolynomial.C c * (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1) =
                MvPolynomial.monomial e' c := by
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                Fin.prod_univ_two]; simp [e']
            rw [he', MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
            have hiff : e' = e ↔ s = d := by
              constructor
              · intro h; apply Finsupp.ext; intro i; fin_cases i
                · simpa [e', e] using congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
                · simpa [e', e] using congrArg (fun u : Fin 2 →₀ ℕ => u 1) h
                · exact h23.1.trans hd2.symm
                · exact h23.2.trans hd3.symm
              · rintro rfl; rfl
            by_cases h : e' = e
            · rw [if_pos h, if_pos (hiff.mp h)]
            · rw [if_neg h, if_neg (fun hs => h (hiff.mpr hs))]
          · push Not at h23
            have hmul0 : (0 : S2) ^ s 2 * (0 : S2) ^ s 3 = 0 := by
              by_cases h2 : s 2 = 0
              · rw [zero_pow (h23 h2), mul_zero]
              · rw [zero_pow h2, zero_mul]
            rw [mul_assoc, hmul0, mul_zero, mul_zero, MvPolynomial.coeff_zero,
              MvPolynomial.coeff_monomial, if_neg]
            intro hsd; subst hsd
            by_cases h2 : s 2 = 0
            · exact h23 h2 hd3
            · exact h2 hd2
      have := hproj_coeff p
      rw [hproj0, MvPolynomial.coeff_zero] at this
      exact this.symm
    have hp_mem : p ∈ Ideal.span ({MvPolynomial.X (2 : Fin 4), MvPolynomial.X 3} : Set P4) := by
      rw [p.as_sum]
      refine Ideal.sum_mem _ fun d hd => ?_
      have hne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hor : d 2 ≠ 0 ∨ d 3 ≠ 0 := by
        by_contra h; push Not at h; exact hne (hcoeff0 d h.1 h.2)
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
      rcases hor with h2 | h3
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h2
        rw [hk, pow_succ]
        have hX2 : (MvPolynomial.X (2 : Fin 4) : P4) ∈ Ideal.span ({MvPolynomial.X 2, MvPolynomial.X 3} : Set P4) :=
          Ideal.subset_span (by simp)
        convert Ideal.mul_mem_left _ (MvPolynomial.C (p.coeff d) * MvPolynomial.X 0 ^ d 0 *
          MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ k * MvPolynomial.X 3 ^ d 3) hX2 using 1
        ring
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h3
        rw [hk, pow_succ]
        have hX3 : (MvPolynomial.X (3 : Fin 4) : P4) ∈ Ideal.span ({MvPolynomial.X 2, MvPolynomial.X 3} : Set P4) :=
          Ideal.subset_span (by simp)
        convert Ideal.mul_mem_left _ (MvPolynomial.C (p.coeff d) * MvPolynomial.X 0 ^ d 0 *
          MvPolynomial.X 1 ^ d 1 * MvPolynomial.X 2 ^ d 2 * MvPolynomial.X 3 ^ k) hX3 using 1
        ring
    have ha_mem : Ideal.Quotient.mk (Ideal.span {fHyp}) (algebraMap P4 S4 p) ∈
        Ideal.span ({zB, wB} : Set BHyp) := by
      let fMap : P4 →+* BHyp := (Ideal.Quotient.mk (Ideal.span {fHyp})).comp (algebraMap P4 S4)
      have hmap : Ideal.map fMap (Ideal.span ({MvPolynomial.X (2 : Fin 4), MvPolynomial.X 3} : Set P4)) =
          Ideal.span ({zB, wB} : Set BHyp) := by
        rw [Ideal.map_span, Set.image_pair]; rfl
      rw [← hmap]; exact Ideal.mem_map_of_mem fMap hp_mem
    have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {fHyp})
        (algebraMap P4 S4 (MvPolynomial.X (0 : Fin 4) ^ n))) := by
      rw [map_pow, map_pow]
      exact ((IsLocalization.Away.algebraMap_isUnit _).map _).pow n
    obtain ⟨u, hu⟩ := hu
    have hq_eq : Ideal.Quotient.mk (Ideal.span {fHyp}) a =
        Ideal.Quotient.mk (Ideal.span {fHyp}) (algebraMap P4 S4 p) * (↑u⁻¹ : BHyp) := by
      have h1 := congrArg (Ideal.Quotient.mk (Ideal.span {fHyp})) ha
      rw [map_mul, ← hu] at h1
      rw [← h1, mul_assoc, Units.mul_inv, mul_one]
    change Ideal.Quotient.mk (Ideal.span {fHyp}) a ∈ Ideal.span ({zB, wB} : Set BHyp)
    rw [hq_eq]; exact Ideal.mul_mem_right _ _ ha_mem
  have hK_min : K ∈ (Ideal.span {zB}).minimalPrimes := by
    refine ⟨⟨hKp, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπus_zB)⟩, ?_⟩
    intro P' hP' _
    have hzP' : zB ∈ P' := hP'.2 (Ideal.subset_span rfl)
    have hwP' : wB ∈ P' := hP'.1.mem_of_pow_mem 2 (by
      rw [wB_sq_eq]; exact Ideal.mul_mem_left P' uB (P'.pow_mem_of_mem hzP' 2 (by norm_num)))
    intro q hq
    have hspan_le : Ideal.span ({zB, wB} : Set BHyp) ≤ P' := by
      rw [Ideal.span_le]; intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hzP'
      · exact hwP'
    exact hspan_le (hK_le_span hq)
  have hK_ht : K.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {zB}) K hK_min
  exact ⟨πus, hπ_ι, hK_ht, hK_le_span⟩

/-- Auxiliary weak regularity of `[zB, ιusB h_us]` on `BHyp` for chart `D(x²)`. -/
lemma chart_Dx2_reg_aux (h_us : S2us) (hh_ne : h_us ≠ 0) :
    RingTheory.Sequence.IsWeaklyRegular BHyp [zB, ιusB h_us] := by
  have : IsDomain (Localization.Away rx2) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers rx2) (by
      rintro x ⟨k, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k rx2_ne_zero))
  have : IsDomain BHyp := equiv_Dx2.isDomain_iff.mpr inferInstance
  have : IsDomain S2us :=
    IsLocalization.isDomain_localization (M := Submonoid.powers (MvPolynomial.X (0 : Fin 2) : S2)) (by
      rintro x ⟨k, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (MvPolynomial.X_ne_zero 0)))
  let u2 : S2us := algebraMap S2 S2us (MvPolynomial.X 0)
  let s2 : S2us := algebraMap S2 S2us (MvPolynomial.X 1)
  let ηP4 : P4 →+* DualNum S2us :=
    MvPolynomial.eval₂Hom
      { toFun := fun c => ⟨algebraMap S2 S2us (MvPolynomial.C c), 0⟩
        map_one' := DualNum.ext (by simp) rfl
        map_mul' := fun c₁ c₂ => DualNum.ext (by simp) (by simp)
        map_zero' := DualNum.ext (by simp) rfl
        map_add' := fun c₁ c₂ => DualNum.ext (by simp) (by simp) }
      ![⟨u2, 0⟩, ⟨s2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩]
  have hηP4_u : IsUnit (ηP4 (MvPolynomial.X 0)) := by
    have h1 : ηP4 (MvPolynomial.X 0) = ⟨u2, 0⟩ := by simp [ηP4]
    rw [h1]
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := S2us) (MvPolynomial.X (0 : Fin 2) : S2)
    refine ⟨⟨⟨u2, 0⟩, ⟨(↑u⁻¹ : S2us), 0⟩, ?_, ?_⟩, rfl⟩
    · exact DualNum.ext (by simp [u2, ← hu]) (by simp)
    · exact DualNum.ext (by simp [u2, ← hu]) (by simp)
  let ηS4 : S4 →+* DualNum S2us := IsLocalization.Away.lift (MvPolynomial.X 0) (g := ηP4) hηP4_u
  have hηS4_fHyp : ηS4 fHyp = 0 := by
    have h1 : ηS4 u4 = ⟨u2, 0⟩ := by simp [ηS4, u4, ηP4]
    have h2 : ηS4 z4 = ⟨0, 0⟩ := by simp [ηS4, z4, ηP4]
    have h3 : ηS4 w4 = ⟨0, 1⟩ := by simp [ηS4, w4, ηP4]
    rw [fHyp, map_sub, map_pow, map_mul, map_pow, h1, h2, h3]
    exact DualNum.ext (by simp [sq]) (by simp [sq])
  let ηB : BHyp →+* DualNum S2us :=
    Ideal.Quotient.lift (Ideal.span {fHyp}) ηS4 (fun a ha => by
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, hηS4_fHyp, zero_mul])
  have hηB_z : ηB zB = 0 := by
    change ηS4 z4 = 0; simp [ηS4, z4, ηP4]; rfl
  have hηB_w : ηB wB = ⟨0, 1⟩ := by
    change ηS4 w4 = ⟨0, 1⟩; simp [ηS4, w4, ηP4]
  have hη_ιus : ∀ y : S2us, ηB (ιusB y) = ⟨y, 0⟩ := by
    let emb : S2us →+* DualNum S2us :=
      { toFun := fun y => ⟨y, 0⟩
        map_one' := rfl
        map_mul' := fun _ _ => DualNum.ext rfl (by simp)
        map_zero' := rfl
        map_add' := fun _ _ => DualNum.ext rfl (by simp) }
    have hηB_mk : ∀ a : S4, ηB (Ideal.Quotient.mk (Ideal.span {fHyp}) a) = ηS4 a := fun _ =>
      Ideal.Quotient.lift_mk _ _ _
    have hηB_uB : ηB uB = ⟨u2, 0⟩ := by rw [uB, hηB_mk, u4, IsLocalization.Away.lift_eq]; simp [ηP4]
    have hηB_sB : ηB sB = ⟨s2, 0⟩ := by rw [sB, hηB_mk, s4, IsLocalization.Away.lift_eq]; simp [ηP4]
    have hcomp : ηB.comp ιusB = emb := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X (0 : Fin 2) : S2))
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        change ηB (ιusB (algebraMap S2 S2us (MvPolynomial.C c))) = _
        rw [ιusB_algebraMap]
        have hC_B : ιS2B (MvPolynomial.C c) =
            Ideal.Quotient.mk (Ideal.span {fHyp}) (algebraMap P4 S4 (MvPolynomial.C c)) := by
          change (MvPolynomial.aeval ![uB, sB]) (MvPolynomial.C c) = _
          rw [MvPolynomial.aeval_C]; rfl
        rw [hC_B, hηB_mk, IsLocalization.Away.lift_eq]
        simp [ηP4]
      · intro i
        simp only [RingHom.comp_apply, emb, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        change ηB (ιusB (algebraMap S2 S2us (MvPolynomial.X i))) = _
        rw [ιusB_algebraMap]
        fin_cases i
        · change ηB (ιS2B (MvPolynomial.X 0)) = ⟨u2, 0⟩
          have : ιS2B (MvPolynomial.X 0) = uB := by simp [ιS2B]
          rw [this, hηB_uB]
        · change ηB (ιS2B (MvPolynomial.X 1)) = ⟨s2, 0⟩
          have : ιS2B (MvPolynomial.X 1) = sB := by simp [ιS2B]
          rw [this, hηB_sB]
    intro y; exact congrArg (fun f : S2us →+* DualNum S2us => f y) hcomp
  let ξ0 : DualNum S2us → BHyp := fun d => ιusB d.fst + ιusB d.snd * wB
  have hker_ηB : ∀ x : BHyp, ηB x = 0 → x ∈ Ideal.span ({zB} : Set BHyp) := by
    let T : Subring BHyp :=
      { carrier := { x : BHyp | x - ξ0 (ηB x) ∈ Ideal.span ({zB} : Set BHyp) }
        zero_mem' := by
          change (0 : BHyp) - (ιusB (ηB 0).fst + ιusB (ηB 0).snd * wB) ∈ Ideal.span {zB}
          rw [map_zero, DualNum.zero_fst, DualNum.zero_snd, map_zero, zero_mul, add_zero, sub_self]
          exact Ideal.zero_mem _
        one_mem' := by
          change (1 : BHyp) - (ιusB (ηB 1).fst + ιusB (ηB 1).snd * wB) ∈ Ideal.span {zB}
          rw [map_one, DualNum.one_fst, DualNum.one_snd, map_one, map_zero, zero_mul, add_zero, sub_self]
          exact Ideal.zero_mem _
        add_mem' := fun {x y} hx hy => by
          change (x + y) - (ιusB (ηB (x + y)).fst + ιusB (ηB (x + y)).snd * wB) ∈ Ideal.span {zB}
          rw [map_add, DualNum.add_fst, DualNum.add_snd, map_add, map_add]
          have hEq : (x + y) - (ιusB (ηB x).fst + ιusB (ηB y).fst +
              (ιusB (ηB x).snd + ιusB (ηB y).snd) * wB) =
              (x - ξ0 (ηB x)) + (y - ξ0 (ηB y)) := by dsimp only [ξ0]; ring
          rw [hEq]; exact Ideal.add_mem _ hx hy
        neg_mem' := fun {x} hx => by
          change (-x) - (ιusB (ηB (-x)).fst + ιusB (ηB (-x)).snd * wB) ∈ Ideal.span {zB}
          have hfst : (ηB (-x)).fst = -(ηB x).fst := by rw [map_neg]; rfl
          have hsnd : (ηB (-x)).snd = -(ηB x).snd := by rw [map_neg]; rfl
          rw [hfst, hsnd, map_neg, map_neg]
          have hEq : (-x) - (-(ιusB (ηB x).fst) + -(ιusB (ηB x).snd) * wB) = -(x - ξ0 (ηB x)) := by
            dsimp only [ξ0]; ring
          rw [hEq]; exact Submodule.neg_mem _ hx
        mul_mem' := fun {x y} hx hy => by
          change x * y - (ιusB (ηB (x * y)).fst + ιusB (ηB (x * y)).snd * wB) ∈ Ideal.span {zB}
          rw [map_mul, DualNum.mul_fst, DualNum.mul_snd, map_mul, map_add, map_mul, map_mul]
          have hw2 : ιusB (ηB x).snd * ιusB (ηB y).snd * wB ^ 2 ∈ Ideal.span ({zB} : Set BHyp) := by
            rw [wB_sq_eq, sq]
            have hz : zB ∈ Ideal.span ({zB} : Set BHyp) := Ideal.subset_span rfl
            convert Ideal.mul_mem_left _ (ιusB (ηB x).snd * ιusB (ηB y).snd * uB * zB) hz using 1
            ring
          have hEq : x * y - (ιusB (ηB x).fst * ιusB (ηB y).fst +
              (ιusB (ηB x).fst * ιusB (ηB y).snd + ιusB (ηB x).snd * ιusB (ηB y).fst) * wB) =
              (x - ξ0 (ηB x)) * y + ξ0 (ηB x) * (y - ξ0 (ηB y)) +
              ιusB (ηB x).snd * ιusB (ηB y).snd * wB ^ 2 := by dsimp only [ξ0]; ring
          rw [hEq]
          exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right y _ hx)
            (Ideal.mul_mem_left _ (ξ0 (ηB x)) hy)) hw2 }
    have hι_mem : ∀ y : S2us, ιusB y ∈ T := fun y => by
      change ιusB y - (ιusB (ηB (ιusB y)).fst + ιusB (ηB (ιusB y)).snd * wB) ∈ Ideal.span {zB}
      rw [hη_ιus y]
      simp only [map_zero, zero_mul, add_zero, sub_self]
      exact Ideal.zero_mem _
    have hP4_mem : ∀ p : P4, Ideal.Quotient.mk (Ideal.span {fHyp}) (algebraMap P4 S4 p) ∈ T := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        have hC : Ideal.Quotient.mk (Ideal.span {fHyp}) (algebraMap P4 S4 (MvPolynomial.C c)) =
            ιusB (algebraMap S2 S2us (MvPolynomial.C c)) := by
          rw [ιusB_algebraMap]
          change _ = (MvPolynomial.aeval ![uB, sB]) (MvPolynomial.C c)
          rw [MvPolynomial.aeval_C]; rfl
        rw [hC]; exact hι_mem _
      | add p q hp hq => rw [map_add, map_add]; exact T.add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]; refine T.mul_mem hp ?_
        fin_cases i
        · have hu : Ideal.Quotient.mk (Ideal.span {fHyp}) (algebraMap P4 S4 (MvPolynomial.X 0)) =
              ιusB u2 := by
            dsimp only [u2]; rw [ιusB_algebraMap]; simp [ιS2B, uB, u4]
          exact hu ▸ hι_mem u2
        · have hs : Ideal.Quotient.mk (Ideal.span {fHyp}) (algebraMap P4 S4 (MvPolynomial.X 1)) =
              ιusB s2 := by
            dsimp only [s2]; rw [ιusB_algebraMap]; simp [ιS2B, sB, s4]
          exact hs ▸ hι_mem s2
        · change zB - (ιusB (ηB zB).fst + ιusB (ηB zB).snd * wB) ∈ Ideal.span {zB}
          rw [hηB_z, DualNum.zero_fst, DualNum.zero_snd, map_zero, zero_mul, add_zero, sub_zero]
          exact Ideal.subset_span rfl
        · change wB - (ιusB (ηB wB).fst + ιusB (ηB wB).snd * wB) ∈ Ideal.span {zB}
          rw [hηB_w]
          simp only [map_zero, map_one, zero_add, one_mul, sub_self]
          exact Ideal.zero_mem _
    have hall : ∀ x : BHyp, x ∈ T := by
      intro x
      induction x using Submodule.Quotient.induction_on with | _ a =>
      obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, ha⟩ :=
        IsLocalization.surj (Submonoid.powers (MvPolynomial.X (0 : Fin 4) : P4)) a
      have hu2_inv : u2 * IsLocalization.Away.invSelf (S := S2us) (MvPolynomial.X (0 : Fin 2) : S2) = 1 :=
        IsLocalization.Away.mul_invSelf _
      have huB_eq : ιusB u2 = uB := by
        dsimp only [u2]; rw [ιusB_algebraMap]; simp [ιS2B]
      have hinvB : uB * ιusB (IsLocalization.Away.invSelf (S := S2us) (MvPolynomial.X (0 : Fin 2) : S2)) = 1 := by
        rw [← huB_eq, ← map_mul, hu2_inv, map_one]
      have hq_eq : Ideal.Quotient.mk (Ideal.span {fHyp}) a =
          Ideal.Quotient.mk (Ideal.span {fHyp}) (algebraMap P4 S4 p) *
            (ιusB (IsLocalization.Away.invSelf (S := S2us) (MvPolynomial.X (0 : Fin 2) : S2))) ^ n := by
        have h1 := congrArg (Ideal.Quotient.mk (Ideal.span {fHyp})) ha
        rw [map_mul, map_pow, map_pow] at h1
        change Ideal.Quotient.mk (Ideal.span {fHyp}) a * uB ^ n = _ at h1
        calc Ideal.Quotient.mk (Ideal.span {fHyp}) a
            = Ideal.Quotient.mk (Ideal.span {fHyp}) a *
                (uB * ιusB (IsLocalization.Away.invSelf (S := S2us) (MvPolynomial.X (0 : Fin 2) : S2))) ^ n := by
              rw [hinvB, one_pow, mul_one]
          _ = (Ideal.Quotient.mk (Ideal.span {fHyp}) a * uB ^ n) *
                (ιusB (IsLocalization.Away.invSelf (S := S2us) (MvPolynomial.X (0 : Fin 2) : S2))) ^ n := by
              rw [mul_pow, mul_assoc]
          _ = _ := by rw [h1]
      change Ideal.Quotient.mk (Ideal.span {fHyp}) a ∈ T
      rw [hq_eq]
      exact T.mul_mem (hP4_mem p) (T.pow_mem (hι_mem _) n)
    intro x hx
    have hmem : x - ξ0 (ηB x) ∈ Ideal.span ({zB} : Set BHyp) := hall x
    rw [hx] at hmem
    have hξ0 : ξ0 0 = 0 := by
      change ιusB 0 + ιusB 0 * wB = 0; simp only [map_zero, zero_mul, add_zero]
    rwa [hξ0, sub_zero] at hmem
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨?_, ?_⟩
  · have hzB_ne : zB ≠ 0 := fun h0 => by
      have h1 := congrArg equiv_Dx2 h0
      rw [equiv_Dx2_zB, map_zero] at h1
      have hinj_loc : Function.Injective (algebraMap R0 (Localization.Away rx2)) :=
        IsLocalization.injective (M := Submonoid.powers rx2) (Localization.Away rx2) (by
          rintro x ⟨k, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k rx2_ne_zero))
      exact rz_ne_zero (hinj_loc (by rwa [map_zero]))
    intro a b hab
    change zB * a = zB * b at hab
    have hsub : zB * (a - b) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr hab
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hzB_ne)
  · intro x y hxy
    induction x using Submodule.Quotient.induction_on with | _ x =>
    induction y using Submodule.Quotient.induction_on with | _ y =>
    simp only [← Submodule.Quotient.mk_smul, smul_eq_mul] at hxy
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hxy
    obtain ⟨t, _, ht⟩ := hxy
    have hmul : ιusB h_us * (x - y) = zB * t := by
      simp only [smul_eq_mul] at ht; rw [mul_sub]; exact ht.symm
    have hη0 : ηB (ιusB h_us * (x - y)) = 0 := by
      rw [hmul, map_mul, hηB_z, zero_mul]
    rw [map_mul, hη_ιus h_us] at hη0
    have hη_xy : ηB (x - y) = 0 := by
      have hfst : h_us * (ηB (x - y)).fst = 0 := by
        have := congrArg DualNum.fst hη0; simpa using this
      have hsnd : h_us * (ηB (x - y)).snd = 0 := by
        have := congrArg DualNum.snd hη0; simpa using this
      exact DualNum.ext ((mul_eq_zero.mp hfst).resolve_left hh_ne)
        ((mul_eq_zero.mp hsnd).resolve_left hh_ne)
    obtain ⟨q', hq'⟩ := Ideal.mem_span_singleton.mp (hker_ηB (x - y) hη_xy)
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨q', Submodule.mem_top, by rw [smul_eq_mul]; exact hq'.symm⟩

lemma chart_Dx2_S2 (P : PrimeSpectrum R0) (hx : rx2 ∉ P.asIdeal) (hz : rz ∈ P.asIdeal)
    (hht : (2 : ℕ∞) ≤ P.asIdeal.height) :
    ∃ rs : List (Localization.AtPrime P.asIdeal),
      rs.length = 2 ∧
      (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)) ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime P.asIdeal) rs := by
  have : P.asIdeal.IsPrime := P.isPrime
  obtain ⟨hQRp, ⟨eRP⟩, _⟩ :=
    localization_atPrime_equiv_of_disjoint (Submonoid.powers rx2) P
      (disjoint_powers_of_not_mem P.asIdeal hx)
  let QR : Ideal (Localization.Away rx2) := P.asIdeal.map (algebraMap R0 (Localization.Away rx2))
  let QB : Ideal BHyp := QR.comap equiv_Dx2
  have hQBp : QB.IsPrime := hQRp.comap equiv_Dx2.toRingHom
  have : QR.IsPrime := hQRp
  have : QB.IsPrime := hQBp
  let eBR : Localization.AtPrime QB ≃+* Localization.AtPrime QR :=
    IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime QB) (Localization.AtPrime QR)
      equiv_Dx2 (equiv_Dx2.map_primeCompl_comap_eq QR)
  let eFinal : Localization.AtPrime QB ≃+* Localization.AtPrime P.asIdeal := eBR.trans eRP
  have hht_QB : (2 : ℕ∞) ≤ QB.height := by
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height QB (Localization.AtPrime QB)
    have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal (Localization.AtPrime P.asIdeal)
    have h3 := ringKrullDim_eq_of_ringEquiv eFinal
    rw [h1, h2] at h3
    rwa [WithBot.coe_eq_coe.mp h3]
  have hzB_mem : zB ∈ QB := by
    change equiv_Dx2 zB ∈ QR
    rw [equiv_Dx2_zB]; exact Ideal.mem_map_of_mem _ hz
  have hwB_mem : wB ∈ QB := by
    have hsq : wB ^ 2 ∈ QB := by
      rw [wB_sq_eq]; exact Ideal.mul_mem_left QB uB (QB.pow_mem_of_mem hzB_mem 2 (by norm_num))
    exact hQBp.mem_of_pow_mem 2 hsq
  obtain ⟨πus, hπ_ι, hK_ht, hK_le_span⟩ := chart_Dx2_ker_aux
  have hK_le_QB : RingHom.ker πus ≤ QB := le_trans hK_le_span (by
    rw [Ideal.span_le]; intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hzB_mem
    · exact hwB_mem)
  have hex_a : ∃ a ∈ QB, a ∉ RingHom.ker πus := by
    by_contra hall; push Not at hall
    have heq : RingHom.ker πus = QB := le_antisymm hK_le_QB hall
    rw [heq] at hK_ht
    exact absurd (le_trans hht_QB hK_ht) (by decide)
  obtain ⟨a, ha_QB, ha_notK⟩ := hex_a
  let h_us : S2us := πus a
  have hh_ne : h_us ≠ 0 := ha_notK
  let hB : BHyp := ιusB h_us
  have hhB_QB : hB ∈ QB := by
    have hdiff : a - hB ∈ RingHom.ker πus := by
      change πus (a - hB) = 0; rw [map_sub, hπ_ι]; exact sub_self _
    have : hB = a - (a - hB) := by ring
    rw [this]; exact QB.sub_mem ha_QB (hK_le_QB hdiff)
  have hreg_BHyp : RingTheory.Sequence.IsWeaklyRegular BHyp [zB, hB] := chart_Dx2_reg_aux h_us hh_ne
  obtain ⟨rs, hlen, hmem, hreg⟩ := exists_reg2_of_weaklyRegular ⟨QB, hQBp⟩ hzB_mem hhB_QB hreg_BHyp
  rcases rs with _ | ⟨r1, _ | ⟨r2, _ | _⟩⟩ <;> simp at hlen
  have htr := isRegular_pair_of_ringEquiv eFinal (hmem r1 (by simp)) (hmem r2 (by simp)) hreg
  refine ⟨[eFinal r1, eFinal r2], rfl, ?_, htr.2.2⟩
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact htr.1
  · exact htr.2.1

/-! ### Chart 3: `D(y²)` (`ry2 ∉ P`) via `x ↔ y` Symmetry -/

/-- Involution on `S3` swapping `x ↔ y`. -/
noncomputable def swapS3Hom : S3 →ₐ[ℂ] S3 :=
  MvPolynomial.aeval ![vy, vx, vz]

lemma swapS3Hom_comp : swapS3Hom.comp swapS3Hom = AlgHom.id ℂ S3 := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [swapS3Hom, vx, vy, vz]

noncomputable def swapS3 : S3 ≃+* S3 where
  toFun := swapS3Hom
  invFun := swapS3Hom
  left_inv f := congrArg (fun φ : S3 →ₐ[ℂ] S3 => φ f) swapS3Hom_comp
  right_inv f := congrArg (fun φ : S3 →ₐ[ℂ] S3 => φ f) swapS3Hom_comp
  map_mul' := swapS3Hom.map_mul
  map_add' := swapS3Hom.map_add

lemma swapS3_invol (f : S3) : swapS3 (swapS3 f) = f :=
  congrArg (fun φ : S3 →ₐ[ℂ] S3 => φ f) swapS3Hom_comp

lemma swapS3_mem_R0 {f : S3} (hf : f ∈ R0Sub) : swapS3 f ∈ R0Sub := by
  let swapS2 : S2 →ₐ[ℂ] S2 := MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 0]
  have hev : ∀ g : S3, ev0 (swapS3 g) = swapS2 (ev0 g) := fun g => by
    have h1 : ev0.comp swapS3Hom = swapS2.comp ev0 := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [ev0, swapS3Hom, swapS2, vx, vy, vz]
    exact congrArg (fun φ : S3 →ₐ[ℂ] S2 => φ g) h1
  have htau : ∀ p : S2, tau (swapS2 p) = swapS2 (tau p) := fun p => by
    have h1 : tau.comp swapS2 = swapS2.comp tau := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [tau, swapS2]
    exact congrArg (fun φ : S2 →ₐ[ℂ] S2 => φ p) h1
  show tau (ev0 (swapS3 f)) = ev0 (swapS3 f)
  have hf' : tau (ev0 f) = ev0 f := hf
  rw [hev, htau, hf']

/-- Automorphism of `R0` swapping `x ↔ y`, hence swapping `rx2 ↔ ry2`. -/
noncomputable def swapR0 : R0 ≃+* R0 :=
  { toFun := fun r => ⟨swapS3 r.val, swapS3_mem_R0 r.prop⟩
    invFun := fun r => ⟨swapS3 r.val, swapS3_mem_R0 r.prop⟩
    left_inv := fun r => R0.ext (swapS3_invol r.val)
    right_inv := fun r => R0.ext (swapS3_invol r.val)
    map_mul' := fun a b => R0.ext (map_mul swapS3 a.val b.val)
    map_add' := fun a b => R0.ext (map_add swapS3 a.val b.val) }

lemma swapR0_invol (r : R0) : swapR0 (swapR0 r) = r := R0.ext (swapS3_invol r.val)

lemma swapR0_ry2 : swapR0 ry2 = rx2 := by
  apply R0.ext
  change swapS3Hom (vy ^ 2) = vx ^ 2
  simp [swapS3Hom, vx, vy]

lemma swapR0_rx2 : swapR0 rx2 = ry2 := by
  rw [← swapR0_ry2, swapR0_invol]

lemma swapR0_rz : swapR0 rz = rz := by
  apply R0.ext
  change swapS3Hom vz = vz
  simp [swapS3Hom, vz]

lemma chart_Dy2_gorenstein (P : PrimeSpectrum R0) (hy : ry2 ∉ P.asIdeal) :
    IsGorensteinLocal (Localization.AtPrime P.asIdeal) := by
  let P' : PrimeSpectrum R0 := ⟨P.asIdeal.comap swapR0, P.isPrime.comap swapR0.toRingHom⟩
  have hx' : rx2 ∉ P'.asIdeal := by
    intro h
    have : swapR0 rx2 ∈ P.asIdeal := h
    exact hy (swapR0_rx2 ▸ this)
  have hG := chart_Dx2_gorenstein P' hx'
  have : P'.asIdeal.IsPrime := P'.isPrime
  have : P.asIdeal.IsPrime := P.isPrime
  let eLoc : Localization.AtPrime P'.asIdeal ≃+* Localization.AtPrime P.asIdeal :=
    IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime P'.asIdeal) (Localization.AtPrime P.asIdeal)
      swapR0 (swapR0.map_primeCompl_comap_eq P.asIdeal)
  exact isGorensteinLocal_of_ringEquiv eLoc hG

lemma chart_Dy2_S2 (P : PrimeSpectrum R0) (hy : ry2 ∉ P.asIdeal) (hz : rz ∈ P.asIdeal)
    (hht : (2 : ℕ∞) ≤ P.asIdeal.height) :
    ∃ rs : List (Localization.AtPrime P.asIdeal),
      rs.length = 2 ∧
      (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)) ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime P.asIdeal) rs := by
  let P' : PrimeSpectrum R0 := ⟨P.asIdeal.comap swapR0, P.isPrime.comap swapR0.toRingHom⟩
  have : P'.asIdeal.IsPrime := P'.isPrime
  have : P.asIdeal.IsPrime := P.isPrime
  have hx' : rx2 ∉ P'.asIdeal := by
    intro h
    have : swapR0 rx2 ∈ P.asIdeal := h
    exact hy (swapR0_rx2 ▸ this)
  have hz' : rz ∈ P'.asIdeal := by
    change swapR0 rz ∈ P.asIdeal; rw [swapR0_rz]; exact hz
  let eLoc : Localization.AtPrime P'.asIdeal ≃+* Localization.AtPrime P.asIdeal :=
    IsLocalization.ringEquivOfRingEquiv
      (Localization.AtPrime P'.asIdeal) (Localization.AtPrime P.asIdeal)
      swapR0 (swapR0.map_primeCompl_comap_eq P.asIdeal)
  have hht' : (2 : ℕ∞) ≤ P'.asIdeal.height := by
    have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height P'.asIdeal (Localization.AtPrime P'.asIdeal)
    have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal (Localization.AtPrime P.asIdeal)
    have h3 := ringKrullDim_eq_of_ringEquiv eLoc
    rw [h1, h2] at h3
    rwa [WithBot.coe_eq_coe.mp h3]
  obtain ⟨rs, hlen, hmem, hreg⟩ := chart_Dx2_S2 P' hx' hz' hht'
  rcases rs with _ | ⟨r1, _ | ⟨r2, _ | _⟩⟩ <;> simp at hlen
  have htr := isRegular_pair_of_ringEquiv eLoc (hmem r1 (by simp)) (hmem r2 (by simp)) hreg
  refine ⟨[eLoc r1, eLoc r2], rfl, ?_, htr.2.2⟩
  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact htr.1
  · exact htr.2.1

/-! ### Assembling `IsDeminormal R0` -/

lemma satisfiesS2_R0 : SatisfiesS2 R0 := by
  intro P n hn hht
  have : P.asIdeal.IsPrime := P.isPrime
  interval_cases n
  · exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim,
      RingTheory.Sequence.IsRegular.nil (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal)⟩
  · have hne_bot : P.asIdeal ≠ ⊥ := by
      intro h0; rw [h0, Ideal.height_bot] at hht; exact absurd hht (by decide)
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hreg : RingTheory.Sequence.IsWeaklyRegular R0 [a] := by
      rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
      exact ⟨IsSMulRegular.of_right_eq_zero_of_smul (fun r hr =>
        (mul_eq_zero.mp hr).resolve_left ha_ne), isWeaklyRegular_nil_self _ _⟩
    have hloc := hreg.isRegular_of_isLocalization_of_mem (Localization.AtPrime P.asIdeal) P.asIdeal
      (by intro r hr; simp only [List.mem_singleton] at hr; exact hr ▸ ha_mem)
    refine ⟨[algebraMap R0 (Localization.AtPrime P.asIdeal) a], rfl, ?_, hloc⟩
    intro r hr; simp only [List.mem_singleton] at hr; subst hr
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ ha_mem
  · by_cases hz : rz ∉ P.asIdeal
    · exact chart_Dz_S2 P hz hht
    · push Not at hz
      by_cases hx : rx2 ∉ P.asIdeal
      · exact chart_Dx2_S2 P hx hz hht
      · push Not at hx
        by_cases hy : ry2 ∉ P.asIdeal
        · exact chart_Dy2_S2 P hy hz hht
        · push Not at hy
          exact exists_reg2_of_weaklyRegular P hx hy isWeaklyRegular_x2_y2

lemma satisfiesG1_R0 : SatisfiesG1 R0 := by
  intro P hht
  have : P.asIdeal.IsPrime := P.isPrime
  by_cases hz : rz ∉ P.asIdeal
  · exact chart_Dz_gorenstein P hz
  · push Not at hz
    by_cases hx : rx2 ∉ P.asIdeal
    · exact chart_Dx2_gorenstein P hx
    · push Not at hx
      by_cases hy : ry2 ∉ P.asIdeal
      · exact chart_Dy2_gorenstein P hy
      · push Not at hy
        -- All of `rx2, ry2, rz ∈ P`, so `ht(P) ≥ 3`, contradicting `ht(P) ≤ 1`.
        exfalso
        have hmem : ∀ r ∈ ([rx2, ry2, rz] : List R0), r ∈ P.asIdeal := by
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> assumption
        have hreg := isWeaklyRegular_x2_y2_z.isRegular_of_isLocalization_of_mem
          (Localization.AtPrime P.asIdeal) P.asIdeal hmem
        have : IsNoetherianRing (Localization.AtPrime P.asIdeal) :=
          IsLocalization.isNoetherianRing P.asIdeal.primeCompl _ inferInstance
        have hdim := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular
          ([rx2, ry2, rz].map (algebraMap R0 (Localization.AtPrime P.asIdeal))) hreg
        have hlen : ([rx2, ry2, rz].map (algebraMap R0 (Localization.AtPrime P.asIdeal))).length = 3 := rfl
        rw [hlen, IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal (Localization.AtPrime P.asIdeal)] at hdim
        have hnt : Nontrivial (Localization.AtPrime P.asIdeal ⧸
            Ideal.ofList ([rx2, ry2, rz].map (algebraMap R0 (Localization.AtPrime P.asIdeal)))) := by
          rw [Ideal.Quotient.nontrivial_iff]
          have htop := (RingTheory.Sequence.isRegular_iff _ _).mp hreg |>.2
          exact Ne.symm (by simpa using htop)
        have hnonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime P.asIdeal ⧸
            Ideal.ofList ([rx2, ry2, rz].map (algebraMap R0 (Localization.AtPrime P.asIdeal)))) :=
          ringKrullDim_nonneg_of_nontrivial
        have h3le : (3 : WithBot ℕ∞) ≤ (P.asIdeal.height : WithBot ℕ∞) := by
          calc (3 : WithBot ℕ∞) = 0 + 3 := by simp
            _ ≤ _ + 3 := add_le_add_left hnonneg 3
            _ = (P.asIdeal.height : WithBot ℕ∞) := hdim
        have h3le' : (3 : ℕ∞) ≤ P.asIdeal.height := WithBot.coe_le_coe.mp h3le
        exact absurd (le_trans h3le' hht) (by decide)

lemma isDeminormal_R0 : IsDeminormal R0 :=
  ⟨satisfiesS2_R0, satisfiesG1_R0, isSeminormal_R0⟩

/-! ## Part 4: `R0` is NOT Gorenstein at the Origin `m0` -/

/-- The 4-dimensional Artinian local `ℂ`-algebra `ℂ ⊕ ℂ³` with square-zero maximal ideal. -/
structure SqZero3 where
  scalar : ℂ
  vec : Fin 3 → ℂ

lemma SqZero3.ext {a b : SqZero3} (h1 : a.scalar = b.scalar) (h2 : a.vec = b.vec) :
    a = b := by
  cases a; cases b; cases h1; cases h2; rfl

instance instCommRingSqZero3 : CommRing SqZero3 where
  add a b := ⟨a.scalar + b.scalar, a.vec + b.vec⟩
  zero := ⟨0, 0⟩
  neg a := ⟨-a.scalar, -a.vec⟩
  sub a b := ⟨a.scalar - b.scalar, a.vec - b.vec⟩
  nsmul n a := ⟨n • a.scalar, n • a.vec⟩
  zsmul n a := ⟨n • a.scalar, n • a.vec⟩
  mul a b := ⟨a.scalar * b.scalar, a.scalar • b.vec + b.scalar • a.vec⟩
  one := ⟨1, 0⟩
  add_assoc a b c := SqZero3.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := SqZero3.ext (zero_add _) (zero_add _)
  add_zero a := SqZero3.ext (add_zero _) (add_zero _)
  add_comm a b := SqZero3.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := SqZero3.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := SqZero3.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero a := SqZero3.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := SqZero3.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := SqZero3.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := SqZero3.ext (SubNegMonoid.zsmul_succ' n a.scalar) (SubNegMonoid.zsmul_succ' n a.vec)
  zsmul_neg' n a := SqZero3.ext (SubNegMonoid.zsmul_neg' n a.scalar) (SubNegMonoid.zsmul_neg' n a.vec)
  mul_assoc a b c := SqZero3.ext (mul_assoc _ _ _) (funext fun i => by
    change (a.scalar * b.scalar) * c.vec i + c.scalar * (a.scalar * b.vec i + b.scalar * a.vec i) =
      a.scalar * (b.scalar * c.vec i + c.scalar * b.vec i) + (b.scalar * c.scalar) * a.vec i; ring)
  one_mul a := SqZero3.ext (one_mul _) (funext fun i => by
    change (1 : ℂ) * a.vec i + a.scalar * 0 = a.vec i; ring)
  mul_one a := SqZero3.ext (mul_one _) (funext fun i => by
    change a.scalar * 0 + (1 : ℂ) * a.vec i = a.vec i; ring)
  left_distrib a b c := SqZero3.ext (mul_add _ _ _) (funext fun i => by
    change a.scalar * (b.vec i + c.vec i) + (b.scalar + c.scalar) * a.vec i =
      (a.scalar * b.vec i + b.scalar * a.vec i) + (a.scalar * c.vec i + c.scalar * a.vec i); ring)
  right_distrib a b c := SqZero3.ext (add_mul _ _ _) (funext fun i => by
    change (a.scalar + b.scalar) * c.vec i + c.scalar * (a.vec i + b.vec i) =
      (a.scalar * c.vec i + c.scalar * a.vec i) + (b.scalar * c.vec i + c.scalar * b.vec i); ring)
  zero_mul a := SqZero3.ext (zero_mul _) (funext fun i => by
    change (0 : ℂ) * a.vec i + a.scalar * 0 = 0; ring)
  mul_zero a := SqZero3.ext (mul_zero _) (funext fun i => by
    change a.scalar * 0 + (0 : ℂ) * a.vec i = 0; ring)
  mul_comm a b := SqZero3.ext (mul_comm _ _) (funext fun i => by
    change a.scalar * b.vec i + b.scalar * a.vec i = b.scalar * a.vec i + a.scalar * b.vec i; ring)

@[simp] lemma SqZero3.add_scalar (a b : SqZero3) : (a + b).scalar = a.scalar + b.scalar := rfl
@[simp] lemma SqZero3.add_vec (a b : SqZero3) : (a + b).vec = a.vec + b.vec := rfl
@[simp] lemma SqZero3.mul_scalar (a b : SqZero3) : (a * b).scalar = a.scalar * b.scalar := rfl
@[simp] lemma SqZero3.mul_vec (a b : SqZero3) : (a * b).vec = a.scalar • b.vec + b.scalar • a.vec := rfl
@[simp] lemma SqZero3.zero_scalar : (0 : SqZero3).scalar = 0 := rfl
@[simp] lemma SqZero3.zero_vec : (0 : SqZero3).vec = 0 := rfl
@[simp] lemma SqZero3.one_scalar : (1 : SqZero3).scalar = 1 := rfl
@[simp] lemma SqZero3.one_vec : (1 : SqZero3).vec = 0 := rfl

/-- The residue field `ℂ` as a `SqZero3`-module. -/
abbrev K0Type := ℂ
instance instModuleK0 : Module SqZero3 K0Type where
  smul a c := a.scalar * c
  one_smul c := one_mul c
  mul_smul a b c := mul_assoc a.scalar b.scalar c
  smul_zero a := mul_zero a.scalar
  smul_add a c₁ c₂ := mul_add a.scalar c₁ c₂
  add_smul a b c := add_mul a.scalar b.scalar c
  zero_smul c := zero_mul c

/-- The maximal ideal `ℂ³` as a `SqZero3`-module. -/
abbrev J0Type := Fin 3 → ℂ
instance instModuleJ0 : Module SqZero3 J0Type where
  smul a v := a.scalar • v
  one_smul v := one_smul ℂ v
  mul_smul a b v := mul_smul a.scalar b.scalar v
  smul_zero a := smul_zero a.scalar
  smul_add a v₁ v₂ := smul_add a.scalar v₁ v₂
  add_smul a b v := add_smul a.scalar b.scalar v
  zero_smul v := zero_smul ℂ v

/-- `Ext_{SqZero3}^k(K0, SqZero3)` is nontrivial for EVERY `k ≥ 1`. -/
lemma nontrivial_ext_sqZero3 :
    ∀ k : ℕ, 1 ≤ k →
      Nontrivial (Abelian.Ext.{0} (ModuleCat.of SqZero3 K0Type) (ModuleCat.of SqZero3 SqZero3) k) := by
  let K0 : ModuleCat.{0} SqZero3 := ModuleCat.of SqZero3 K0Type
  let J0 : ModuleCat.{0} SqZero3 := ModuleCat.of SqZero3 J0Type
  let A0 : ModuleCat.{0} SqZero3 := ModuleCat.of SqZero3 SqZero3
  let ιJ : J0 ⟶ A0 := ModuleCat.ofHom
    { toFun := fun v => ⟨0, v⟩
      map_add' := fun _ _ => SqZero3.ext (by simp) rfl
      map_smul' := fun a v => SqZero3.ext (by simp) (by
        change a.scalar • v = a.scalar • v + 0 • a.vec; simp) }
  let πK : A0 ⟶ K0 := ModuleCat.ofHom
    { toFun := fun a => a.scalar
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcomp : ιJ ≫ πK = 0 := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  let SA : ShortComplex (ModuleCat.{0} SqZero3) := ShortComplex.mk ιJ πK hcomp
  have hSA : SA.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro a; constructor
      · intro ha; exact ⟨a.vec, SqZero3.ext ha.symm rfl⟩
      · rintro ⟨v, rfl⟩; rfl
    · intro v₁ v₂ h; exact congrArg SqZero3.vec h
    · intro c; exact ⟨⟨c, 0⟩, rfl⟩
  have hA0_proj : Projective A0 :=
    (IsProjective.iff_projective (R := SqZero3) A0).mp Module.Projective.of_free
  -- Base case `k = 1`.
  have hbase : Nontrivial (Abelian.Ext.{0} K0 A0 1) := by
    let ψ : J0 ⟶ A0 := ModuleCat.ofHom
      { toFun := fun v => ⟨0, ![v 1, 0, 0]⟩
        map_add' := fun v₁ v₂ => SqZero3.ext (by simp) (funext fun i => by fin_cases i <;> simp)
        map_smul' := fun a v => SqZero3.ext (by simp) (funext fun i => by
          fin_cases i
          · change a.scalar * v 1 = a.scalar * v 1 + 0 * a.vec 0; ring
          · change (0 : ℂ) = a.scalar * 0 + 0 * a.vec 1; ring
          · change (0 : ℂ) = a.scalar * 0 + 0 * a.vec 2; ring) }
    let e₁ : Abelian.Ext.{0} K0 A0 1 := hSA.extClass.comp (Abelian.Ext.mk₀ ψ) (add_zero 1)
    refine ⟨⟨e₁, 0, fun h0 => ?_⟩⟩
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSA A0
      (Abelian.Ext.mk₀ ψ) (add_zero 1) h0
    let f₂ : A0 ⟶ A0 := Abelian.Ext.addEquiv₀ x₂
    have hcomp_f : ιJ ≫ f₂ = ψ := (Abelian.Ext.mk₀_bijective _ _).1 (by
      rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_addEquiv₀_apply]; exact hx₂)
    let b : SqZero3 := f₂ (1 : SqZero3)
    have hf₂_mul : ∀ a : SqZero3, f₂ a = a * b := fun a => by
      have h1 : f₂ (a • (1 : SqZero3)) = a • f₂ 1 := f₂.hom.map_smul a 1
      simpa [b] using h1
    let v0 : J0Type := ![0, 1, 0]
    have hev := congrArg (fun u : J0 ⟶ A0 => u v0) hcomp_f
    have hL : (ιJ ≫ f₂) v0 = ⟨0, v0⟩ * b := hf₂_mul ⟨0, v0⟩
    have hR : ψ v0 = ⟨0, ![1, 0, 0]⟩ := SqZero3.ext rfl (funext fun i => by fin_cases i <;> simp [ψ, v0])
    rw [hL, hR] at hev
    have h01 := congrArg (fun x : SqZero3 => x.vec 0) hev
    change (0 : ℂ) * b.vec 0 + b.scalar * v0 0 = 1 at h01
    simp [v0] at h01
  -- Retract `K0 → J0 → K0`.
  let i0 : K0 ⟶ J0 := ModuleCat.ofHom
    { toFun := fun c => ![c, 0, 0]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun a c => by
        ext i; fin_cases i
        · change a.scalar * c = a.scalar * c; rfl
        · change (0 : ℂ) = a.scalar * 0; ring
        · change (0 : ℂ) = a.scalar * 0; ring }
  let p0 : J0 ⟶ K0 := ModuleCat.ofHom
    { toFun := fun v => v 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hip : i0 ≫ p0 = 𝟙 K0 := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [add_comm]
  induction m with
  | zero => exact hbase
  | succ m ih =>
    obtain ⟨a, b, hab⟩ := ih
    let aJ : Abelian.Ext.{0} J0 A0 (m + 1) := (Abelian.Ext.mk₀ p0).comp a (zero_add (m + 1))
    let bJ : Abelian.Ext.{0} J0 A0 (m + 1) := (Abelian.Ext.mk₀ p0).comp b (zero_add (m + 1))
    have hneJ : aJ ≠ bJ := by
      intro h
      have h1 := congrArg (fun x => (Abelian.Ext.mk₀ i0).comp x (zero_add (m + 1))) h
      dsimp only [aJ, bJ] at h1
      rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add (m + 1)) (zero_add (m + 1)),
        ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add (m + 1)) (zero_add (m + 1)),
        Abelian.Ext.mk₀_comp_mk₀, hip, Abelian.Ext.mk₀_id_comp, Abelian.Ext.mk₀_id_comp] at h1
      exact hab h1
    have hdeg : 1 + (m + 1) = m + 2 := by omega
    let a' : Abelian.Ext.{0} K0 A0 (m + 2) := hSA.extClass.comp aJ hdeg
    let b' : Abelian.Ext.{0} K0 A0 (m + 2) := hSA.extClass.comp bJ hdeg
    refine ⟨⟨a', b', fun h => hneJ ?_⟩⟩
    have hadd : hSA.extClass.comp (aJ - bJ) hdeg + b' = a' := by
      dsimp only [a', b']
      rw [← Abelian.Ext.comp_add, sub_add_cancel]
    have h0 : hSA.extClass.comp (aJ - bJ) hdeg = 0 := by
      apply add_right_cancel (b := b')
      rw [zero_add, hadd, h]
    obtain ⟨y, hy⟩ := Abelian.Ext.contravariant_sequence_exact₁ hSA A0 (aJ - bJ) hdeg h0
    have hy0 : y = 0 := Abelian.Ext.eq_zero_of_projective y
    rw [hy0, Abelian.Ext.comp_zero] at hy
    exact sub_eq_zero.mp hy.symm

/-- Evaluation at the origin `0 : Fin 3 → ℂ` on `R0`. -/
noncomputable def eval0R0 : R0 →+* ℂ :=
  (MvPolynomial.eval (0 : Fin 3 → ℂ)).comp R0.toS3

noncomputable def m0 : Ideal R0 := RingHom.ker eval0R0

lemma eval0R0_eq_coeff_zero (r : R0) : eval0R0 r = r.val.coeff 0 := by
  change MvPolynomial.eval (0 : Fin 3 → ℂ) r.val = r.val.coeff 0
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

lemma m0_isPrime : m0.IsPrime := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · intro htop
    have h1 : (1 : R0) ∈ m0 := htop ▸ Submodule.mem_top
    simp only [m0, RingHom.mem_ker, map_one] at h1
    exact (one_ne_zero : (1 : ℂ) ≠ 0) h1
  · simp only [m0, RingHom.mem_ker, map_mul] at hab ⊢
    exact mul_eq_zero.mp hab

lemma rx2_mem_m0 : rx2 ∈ m0 := by simp [m0, eval0R0, rx2, vx]
lemma ry2_mem_m0 : ry2 ∈ m0 := by simp [m0, eval0R0, ry2, vy]
lemma rz_mem_m0 : rz ∈ m0 := by simp [m0, eval0R0, rz, vz]

/-- Quotient ring map `R0 →+* SqZero3` projecting to `1, xy, xz, yz`. -/
noncomputable def psiR0 : R0 →+* SqZero3 := by
  classical
  let e01 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let e02 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  let e12 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
  have hmul_e : ∀ (i j : Fin 3) (hij : i ≠ j) (f g : R0),
      (f.val * g.val).coeff (Finsupp.single i 1 + Finsupp.single j 1) =
        f.val.coeff 0 * g.val.coeff (Finsupp.single i 1 + Finsupp.single j 1) +
        g.val.coeff 0 * f.val.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
    intro i j hij f g
    have hsing : ∀ (k : Fin 3) (r : R0), k ≠ 2 → r.val.coeff (Finsupp.single k 1) = 0 := by
      intro k r hk2
      apply (mem_R0_iff_coeff r.val).mp r.prop
      · simp [hk2.symm]
      · fin_cases k
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp⟩
        · exact (hk2 rfl).elim
    let d : Fin 3 →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
    have hsplit : ∀ a b : Fin 3 →₀ ℕ, a + b = d →
        (a = 0 ∧ b = d) ∨ (a = d ∧ b = 0) ∨
        (a = Finsupp.single i 1 ∧ b = Finsupp.single j 1) ∨
        (a = Finsupp.single j 1 ∧ b = Finsupp.single i 1) := by
      intro a b hab
      have hval : ∀ k, a k + b k = d k := fun k => by
        have := congrArg (fun u : Fin 3 →₀ ℕ => u k) hab; simpa using this
      have hi1 : a i + b i = 1 := by simpa [d, hij] using hval i
      have hj1 : a j + b j = 1 := by simpa [d, hij.symm] using hval j
      have hoth : ∀ k, k ≠ i → k ≠ j → a k = 0 ∧ b k = 0 := fun k hki hkj => by
        have hk0 : a k + b k = 0 := by simpa [d, hki, hkj] using hval k
        omega
      have hai : a i = 0 ∨ a i = 1 := by omega
      have haj : a j = 0 ∨ a j = 1 := by omega
      rcases hai with ha0 | ha1 <;> rcases haj with hb0 | hb1
      · left; constructor <;> (apply Finsupp.ext; intro k)
        · by_cases hki : k = i
          · rw [hki]; simpa using ha0
          · by_cases hkj : k = j
            · rw [hkj]; simpa using hb0
            · simpa using (hoth k hki hkj).1
        · by_cases hki : k = i
          · rw [hki]; have : b i = 1 := by omega
            simpa [d, hij] using this
          · by_cases hkj : k = j
            · rw [hkj]; have : b j = 1 := by omega
              simpa [d, hij.symm] using this
            · simpa [d, hki, hkj] using (hoth k hki hkj).2
      · right; right; right; constructor <;> (apply Finsupp.ext; intro k)
        · by_cases hki : k = i
          · rw [hki]; simpa [hij.symm] using ha0
          · by_cases hkj : k = j
            · rw [hkj]; simpa using hb1
            · simpa [hkj] using (hoth k hki hkj).1
        · by_cases hki : k = i
          · rw [hki]; have : b i = 1 := by omega
            simpa using this
          · by_cases hkj : k = j
            · rw [hkj]; have : b j = 0 := by omega
              simpa [hij] using this
            · simpa [hki] using (hoth k hki hkj).2
      · right; right; left; constructor <;> (apply Finsupp.ext; intro k)
        · by_cases hki : k = i
          · rw [hki]; simpa using ha1
          · by_cases hkj : k = j
            · rw [hkj]; simpa [hij] using hb0
            · simpa [hki] using (hoth k hki hkj).1
        · by_cases hki : k = i
          · rw [hki]; have : b i = 0 := by omega
            simpa [hij.symm] using this
          · by_cases hkj : k = j
            · rw [hkj]; have : b j = 1 := by omega
              simpa using this
            · simpa [hkj] using (hoth k hki hkj).2
      · right; left; constructor <;> (apply Finsupp.ext; intro k)
        · by_cases hki : k = i
          · rw [hki]; simpa [d, hij] using ha1
          · by_cases hkj : k = j
            · rw [hkj]; simpa [d, hij.symm] using hb1
            · simpa [d, hki, hkj] using (hoth k hki hkj).1
        · by_cases hki : k = i
          · rw [hki]; have : b i = 0 := by omega
            simpa using this
          · by_cases hkj : k = j
            · rw [hkj]; have : b j = 0 := by omega
              simpa using this
            · simpa using (hoth k hki hkj).2
    have hcoeff_prod : ∀ a b : Fin 3 →₀ ℕ, a + b = d → a ≠ 0 → a ≠ d →
        f.val.coeff a * g.val.coeff b = 0 := by
      intro a b hab ha0 had
      rcases hsplit a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (ha0 rfl).elim
      · exact (had rfl).elim
      · by_cases hi2 : i = 2
        · have hj2 : j ≠ 2 := fun h => hij (hi2.trans h.symm)
          simp [hsing j g hj2]
        · simp [hsing i f hi2]
      · by_cases hi2 : i = 2
        · have hj2 : j ≠ 2 := fun h => hij (hi2.trans h.symm)
          simp [hsing j f hj2]
        · simp [hsing i g hi2]
    have hd_ne0 : (0 : Fin 3 →₀ ℕ) ≠ d := by
      intro h; have h1 := congrArg (fun u : Fin 3 →₀ ℕ => u i) h
      simp [d] at h1; omega
    conv_lhs => rw [f.val.as_sum, g.val.as_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    have hinner : ∀ a ∈ f.val.support,
        (∑ b ∈ g.val.support, if a + b = d then f.val.coeff a * g.val.coeff b else 0) =
          if a = 0 then f.val.coeff 0 * g.val.coeff d
          else if a = d then f.val.coeff d * g.val.coeff 0
          else 0 := by
      intro a _
      by_cases ha0 : a = 0
      · subst ha0; rw [if_pos rfl]
        by_cases hdg : d ∈ g.val.support
        · rw [Finset.sum_eq_single d]
          · simp
          · intro b _ hbd; rw [if_neg (by simpa using hbd)]
          · intro h; exact (h hdg).elim
        · rw [MvPolynomial.notMem_support_iff.mp hdg, mul_zero]
          apply Finset.sum_eq_zero; intro b hb
          rw [if_neg (fun h => hdg (by rw [zero_add] at h; exact h ▸ hb))]
      · rw [if_neg ha0]
        by_cases had : a = d
        · subst had; rw [if_pos rfl]
          by_cases h0g : (0 : Fin 3 →₀ ℕ) ∈ g.val.support
          · rw [Finset.sum_eq_single 0]
            · simp
            · intro b _ hb0; rw [if_neg (fun h => hb0 (by simpa using h))]
            · intro h; exact (h h0g).elim
          · rw [MvPolynomial.notMem_support_iff.mp h0g, mul_zero]
            apply Finset.sum_eq_zero; intro b hb
            rw [if_neg (fun h => h0g (by have hb0 : b = 0 := add_eq_left.mp h; exact hb0 ▸ hb))]
        · rw [if_neg had]
          apply Finset.sum_eq_zero; intro b _
          split_ifs with hab
          · exact hcoeff_prod a b hab ha0 had
          · rfl
    rw [Finset.sum_congr rfl hinner]
    have hsum0 : (∑ a ∈ f.val.support, if a = 0 then f.val.coeff 0 * g.val.coeff d else 0) =
        f.val.coeff 0 * g.val.coeff d := by
      by_cases h0f : (0 : Fin 3 →₀ ℕ) ∈ f.val.support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro a _ ha0; rw [if_neg ha0]
        · intro h; exact (h h0f).elim
      · rw [MvPolynomial.notMem_support_iff.mp h0f, zero_mul]
        apply Finset.sum_eq_zero; intro a ha
        rw [if_neg (fun (h : a = 0) => h0f (h ▸ ha))]
    have hsumd : (∑ a ∈ f.val.support, if a = d then f.val.coeff d * g.val.coeff 0 else 0) =
        f.val.coeff d * g.val.coeff 0 := by
      by_cases hdf : d ∈ f.val.support
      · rw [Finset.sum_eq_single d]
        · simp
        · intro a _ had; rw [if_neg had]
        · intro h; exact (h hdf).elim
      · rw [MvPolynomial.notMem_support_iff.mp hdf, zero_mul]
        apply Finset.sum_eq_zero; intro a ha
        rw [if_neg (fun (h : a = d) => hdf (h ▸ ha))]
    have hsplit_sum : ∀ a ∈ f.val.support,
        (if a = 0 then f.val.coeff 0 * g.val.coeff d
          else if a = d then f.val.coeff d * g.val.coeff 0 else 0) =
        (if a = 0 then f.val.coeff 0 * g.val.coeff d else 0) +
        (if a = d then f.val.coeff d * g.val.coeff 0 else 0) := by
      intro a _
      by_cases ha0 : a = 0
      · subst ha0; rw [if_pos rfl, if_pos rfl, if_neg hd_ne0, add_zero]
      · rw [if_neg ha0, if_neg ha0, zero_add]
    rw [Finset.sum_congr rfl hsplit_sum, Finset.sum_add_distrib, hsum0, hsumd]; ring
  exact
    { toFun := fun r => ⟨r.val.coeff 0, ![r.val.coeff e01, r.val.coeff e02, r.val.coeff e12]⟩
      map_one' := SqZero3.ext (by simp) (funext fun i => by
        fin_cases i <;> simp [e01, e02, e12, MvPolynomial.coeff_one]
        · intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
        · intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
        · intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 1) h; simp at this)
      map_mul' := fun f g => SqZero3.ext (by
        change (f.val * g.val).coeff 0 = f.val.coeff 0 * g.val.coeff 0
        rw [← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_eq]) (funext fun i => by
        fin_cases i
        · simpa [e01] using hmul_e 0 1 (by decide) f g
        · simpa [e02] using hmul_e 0 2 (by decide) f g
        · simpa [e12] using hmul_e 1 2 (by decide) f g)
      map_zero' := SqZero3.ext (by simp) (funext fun i => by fin_cases i <;> simp)
      map_add' := fun f g => SqZero3.ext (by simp) (funext fun i => by fin_cases i <;> simp) }

lemma ker_psiR0_le_span :
    ∀ r : R0, psiR0 r = 0 → r ∈ Ideal.span ({rx2, ry2, rz} : Set R0) := by
  classical
  intro r hr
  have hc0 : r.val.coeff 0 = 0 := congrArg SqZero3.scalar hr
  have hc01 : r.val.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 :=
    congrArg (fun x : SqZero3 => x.vec 0) hr
  have hc02 : r.val.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) = 0 :=
    congrArg (fun x : SqZero3 => x.vec 1) hr
  have hc12 : r.val.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) = 0 :=
    congrArg (fun x : SqZero3 => x.vec 2) hr
  have hterm : ∀ d ∈ r.val.support,
      ∃ s : R0, s.val = MvPolynomial.monomial d (r.val.coeff d) ∧
        s ∈ Ideal.span ({rx2, ry2, rz} : Set R0) := by
    intro d hd
    have hne : r.val.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hrx2 : rx2 ∈ Ideal.span ({rx2, ry2, rz} : Set R0) := Ideal.subset_span (by simp)
    have hry2 : ry2 ∈ Ideal.span ({rx2, ry2, rz} : Set R0) := Ideal.subset_span (by simp)
    have hrz : rz ∈ Ideal.span ({rx2, ry2, rz} : Set R0) := Ideal.subset_span (by simp)
    by_cases h0 : 2 ≤ d 0
    · let d' := d - Finsupp.single 0 2
      have hmem : MvPolynomial.monomial d' (r.val.coeff d) ∈ R0Sub := by
        rw [mem_R0_iff_coeff]; intro e he2 hodd
        rw [MvPolynomial.coeff_monomial]; split_ifs with heq
        · subst heq
          apply (mem_R0_iff_coeff r.val).mp r.prop
          · simpa [d'] using he2
          · rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by simp [d'] at hk; omega⟩
        · rfl
      refine ⟨rx2 * ⟨MvPolynomial.monomial d' (r.val.coeff d), hmem⟩, ?_, Ideal.mul_mem_right _ _ hrx2⟩
      simp only [R0.val_mul, rx2, vx, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, one_mul]
      congr 2; apply Finsupp.ext; intro i; fin_cases i <;> simp [d', h0]
    · by_cases h1 : 2 ≤ d 1
      · let d' := d - Finsupp.single 1 2
        have hmem : MvPolynomial.monomial d' (r.val.coeff d) ∈ R0Sub := by
          rw [mem_R0_iff_coeff]; intro e he2 hodd
          rw [MvPolynomial.coeff_monomial]; split_ifs with heq
          · subst heq
            apply (mem_R0_iff_coeff r.val).mp r.prop
            · simpa [d'] using he2
            · rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by simp [d'] at hk; omega⟩
          · rfl
        refine ⟨ry2 * ⟨MvPolynomial.monomial d' (r.val.coeff d), hmem⟩, ?_, Ideal.mul_mem_right _ _ hry2⟩
        simp only [R0.val_mul, ry2, vy, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, one_mul]
        congr 2; apply Finsupp.ext; intro i; fin_cases i <;> simp [d', h1]
      · by_cases h2 : 2 ≤ d 2
        · let d' := d - Finsupp.single 2 1
          have hmem : MvPolynomial.monomial d' (r.val.coeff d) ∈ R0Sub := by
            rw [mem_R0_iff_coeff]; intro e he2 _
            rw [MvPolynomial.coeff_monomial]; split_ifs with heq
            · subst heq; simp [d'] at he2; omega
            · rfl
          refine ⟨rz * ⟨MvPolynomial.monomial d' (r.val.coeff d), hmem⟩, ?_, Ideal.mul_mem_right _ _ hrz⟩
          simp only [R0.val_mul, rz, vz, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
          congr 2; apply Finsupp.ext; intro i; fin_cases i <;> (simp [d']; try omega)
        · have hd0 : d 0 = 0 ∨ d 0 = 1 := by omega
          have hd1 : d 1 = 0 ∨ d 1 = 1 := by omega
          have hd2 : d 2 = 0 ∨ d 2 = 1 := by omega
          rcases hd2 with hz0 | hz1
          · rcases hd0 with hx0 | hx1 <;> rcases hd1 with hy0 | hy1
            · exfalso; apply hne
              have : d = 0 := by apply Finsupp.ext; intro i; fin_cases i <;> simp [hx0, hy0, hz0]
              rw [this]; exact hc0
            · exfalso; apply hne
              exact (mem_R0_iff_coeff r.val).mp r.prop d hz0 ⟨0, by omega⟩
            · exfalso; apply hne
              exact (mem_R0_iff_coeff r.val).mp r.prop d hz0 ⟨0, by omega⟩
            · exfalso; apply hne
              have : d = Finsupp.single 0 1 + Finsupp.single 1 1 := by
                apply Finsupp.ext; intro i; fin_cases i <;> simp [hx1, hy1, hz0]
              rw [this]; exact hc01
          · rcases hd0 with hx0 | hx1 <;> rcases hd1 with hy0 | hy1
            · refine ⟨rz * algebraMap ℂ R0 (r.val.coeff d), ?_, Ideal.mul_mem_right _ _ hrz⟩
              have hd_eq : d = Finsupp.single 2 1 := by
                apply Finsupp.ext; intro i; fin_cases i <;> simp [hx0, hy0, hz1]
              rw [hd_eq]
              simp only [R0.val_mul, R0.val_algebraMap, rz, vz, MvPolynomial.X]
              rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one]
            · exfalso; apply hne
              have : d = Finsupp.single 1 1 + Finsupp.single 2 1 := by
                apply Finsupp.ext; intro i; fin_cases i <;> simp [hx0, hy1, hz1]
              rw [this]; exact hc12
            · exfalso; apply hne
              have : d = Finsupp.single 0 1 + Finsupp.single 2 1 := by
                apply Finsupp.ext; intro i; fin_cases i <;> simp [hx1, hy0, hz1]
              rw [this]; exact hc02
            · refine ⟨rz * (rxy * algebraMap ℂ R0 (r.val.coeff d)), ?_, Ideal.mul_mem_right _ _ hrz⟩
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                Fin.prod_univ_three]
              simp only [R0.val_mul, R0.val_algebraMap, rz, rxy, vx, vy, vz,
                hx1, hy1, hz1, pow_one]
              ring
  let s : (Fin 3 →₀ ℕ) → R0 := fun d =>
    if hd : d ∈ r.val.support then Classical.choose (hterm d hd) else 0
  have hr_eq : r = ∑ d ∈ r.val.support, s d := by
    apply R0.ext
    rw [R0.val_finsetSum]
    conv_lhs => rw [r.val.as_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [s, dif_pos hd]
    exact (Classical.choose_spec (hterm d hd)).1.symm
  rw [hr_eq]
  refine Ideal.sum_mem _ fun d hd => ?_
  simp only [s, dif_pos hd]
  exact (Classical.choose_spec (hterm d hd)).2

instance instIsPrimeM0 : m0.IsPrime := m0_isPrime

noncomputable abbrev Rm0 := Localization.AtPrime m0
noncomputable abbrev x2m0 : Rm0 := algebraMap R0 Rm0 rx2
noncomputable abbrev y2m0 : Rm0 := algebraMap R0 Rm0 ry2
noncomputable abbrev zm0 : Rm0 := algebraMap R0 Rm0 rz

noncomputable def Rm1 : Type := Rm0 ⧸ Ideal.span {x2m0}
noncomputable instance instCommRingRm1 : CommRing Rm1 :=
  Ideal.Quotient.commRing (Ideal.span {x2m0})
noncomputable def πm1 : Rm0 →+* Rm1 := Ideal.Quotient.mk (Ideal.span {x2m0})
noncomputable def y2m1 : Rm1 := πm1 y2m0

noncomputable def Rm2 : Type := Rm1 ⧸ Ideal.span {y2m1}
noncomputable instance instCommRingRm2 : CommRing Rm2 :=
  Ideal.Quotient.commRing (Ideal.span {y2m1})
noncomputable def πm2 : Rm1 →+* Rm2 := Ideal.Quotient.mk (Ideal.span {y2m1})
noncomputable def zm2 : Rm2 := πm2 (πm1 zm0)

noncomputable def Rm3 : Type := Rm2 ⧸ Ideal.span {zm2}
noncomputable instance instCommRingRm3 : CommRing Rm3 :=
  Ideal.Quotient.commRing (Ideal.span {zm2})
noncomputable def πm3 : Rm2 →+* Rm3 := Ideal.Quotient.mk (Ideal.span {zm2})

lemma isSMulRegular_Rm_seq :
    IsSMulRegular Rm0 x2m0 ∧ IsSMulRegular Rm1 y2m1 ∧ IsSMulRegular Rm2 zm2 := by
  have hreg_m : RingTheory.Sequence.IsRegular Rm0 [x2m0, y2m0, zm0] :=
    isWeaklyRegular_x2_y2_z.isRegular_of_isLocalization_of_mem Rm0 m0 (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact rx2_mem_m0
      · exact ry2_mem_m0
      · exact rz_mem_m0)
  rw [RingTheory.Sequence.isRegular_cons_iff, RingTheory.Sequence.isRegular_cons_iff,
    RingTheory.Sequence.isRegular_cons_iff] at hreg_m
  refine ⟨hreg_m.1, ?_, ?_⟩
  · intro a b hab
    change y2m1 * a = y2m1 * b at hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h1 : Ideal.Quotient.mk (Ideal.span {x2m0}) (y2m0 * a) =
        Ideal.Quotient.mk (Ideal.span {x2m0}) (y2m0 * b) := by
      rw [map_mul, map_mul]; exact hab
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1)
    have hq_eq : (y2m0 • (Submodule.Quotient.mk a : QuotSMulTop x2m0 Rm0)) =
        y2m0 • (Submodule.Quotient.mk b : QuotSMulTop x2m0 Rm0) := by
      simp only [← Submodule.Quotient.mk_smul, smul_eq_mul]
      rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨t, Submodule.mem_top, by rw [smul_eq_mul]; exact ht.symm⟩
    have hq := hreg_m.2.1 hq_eq
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hq
    obtain ⟨q, _, hq⟩ := hq
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨q, by rw [smul_eq_mul] at hq; exact hq.symm⟩)
  · intro a b hab
    change zm2 * a = zm2 * b at hab
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h1 : πm2 (πm1 (zm0 * a)) = πm2 (πm1 (zm0 * b)) := by
      rw [map_mul, map_mul, map_mul, map_mul]; exact hab
    obtain ⟨t₂q, ht₂⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1)
    obtain ⟨t₂, rfl⟩ := Ideal.Quotient.mk_surjective t₂q
    have h2 : πm1 (zm0 * (a - b) - y2m0 * t₂) = 0 := by
      have ht₂' : πm1 (zm0 * a) - πm1 (zm0 * b) = πm1 (y2m0 * t₂) := by
        rw [map_mul]; exact ht₂
      rw [map_sub, mul_sub, map_sub, ht₂', sub_self]
    obtain ⟨t₁, ht₁⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h2)
    have hq_eq : (zm0 • (Submodule.Quotient.mk (Submodule.Quotient.mk a : QuotSMulTop x2m0 Rm0) :
        QuotSMulTop y2m0 (QuotSMulTop x2m0 Rm0))) =
        zm0 • (Submodule.Quotient.mk (Submodule.Quotient.mk b : QuotSMulTop x2m0 Rm0) :
        QuotSMulTop y2m0 (QuotSMulTop x2m0 Rm0)) := by
      simp only [← Submodule.Quotient.mk_smul, smul_eq_mul]
      rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨Submodule.Quotient.mk t₂, Submodule.mem_top, ?_⟩
      simp only [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub, smul_eq_mul]
      rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨-t₁, Submodule.mem_top, by rw [smul_eq_mul]; linear_combination ht₁⟩
    have hq := hreg_m.2.2.1 hq_eq
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hq
    obtain ⟨q₂q, _, hq₂⟩ := hq
    induction q₂q using Submodule.Quotient.induction_on with | _ q₂ =>
    simp only [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub, smul_eq_mul] at hq₂
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hq₂
    obtain ⟨q₁, _, hq₁⟩ := hq₂
    apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton]
    refine ⟨πm1 q₂, ?_⟩
    have hsub : πm1 (a - b - y2m0 * q₂) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr ⟨-q₁, by rw [smul_eq_mul] at hq₁; linear_combination hq₁⟩)
    rw [map_sub, map_sub, map_mul] at hsub
    exact sub_eq_zero.mp hsub

noncomputable def equiv_Rm3_SqZero3 : Rm3 ≃+* SqZero3 := by
  have hpsi_unit : ∀ s : m0.primeCompl, IsUnit (psiR0 s.1) := by
    rintro ⟨s, hs⟩
    have hs0 : (psiR0 s).scalar ≠ 0 := by
      have : eval0R0 s ≠ 0 := hs
      rwa [eval0R0_eq_coeff_zero] at this
    let c : ℂ := (psiR0 s).scalar
    refine ⟨⟨psiR0 s, ⟨c⁻¹, -(c⁻¹ ^ 2) • (psiR0 s).vec⟩, ?_, ?_⟩, rfl⟩
    · exact SqZero3.ext (mul_inv_cancel₀ hs0) (funext fun i => by
        change c * (-(c⁻¹ ^ 2) * (psiR0 s).vec i) + c⁻¹ * (psiR0 s).vec i = 0
        have : c * (-(c⁻¹ ^ 2) * (psiR0 s).vec i) + c⁻¹ * (psiR0 s).vec i =
            (-(c * c⁻¹) + 1) * (c⁻¹ * (psiR0 s).vec i) := by ring
        rw [this, mul_inv_cancel₀ hs0]; ring)
    · exact SqZero3.ext (inv_mul_cancel₀ hs0) (funext fun i => by
        change c⁻¹ * (psiR0 s).vec i + c * (-(c⁻¹ ^ 2) * (psiR0 s).vec i) = 0
        have : c⁻¹ * (psiR0 s).vec i + c * (-(c⁻¹ ^ 2) * (psiR0 s).vec i) =
            (1 - c * c⁻¹) * (c⁻¹ * (psiR0 s).vec i) := by ring
        rw [this, mul_inv_cancel₀ hs0]; ring)
  let psiM : Rm0 →+* SqZero3 := IsLocalization.lift (M := m0.primeCompl) (g := psiR0) hpsi_unit
  have hpsi_x2 : psiM x2m0 = 0 := by
    change psiM (algebraMap R0 Rm0 rx2) = 0
    rw [IsLocalization.lift_eq]
    apply SqZero3.ext
    · change rx2.val.coeff 0 = 0
      simp only [rx2, vx, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      rw [if_neg]; intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
    · funext i; fin_cases i
      · change rx2.val.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0
        simp only [rx2, vx, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        rw [if_neg]; intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
      · change rx2.val.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) = 0
        simp only [rx2, vx, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        rw [if_neg]; intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
      · change rx2.val.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) = 0
        simp only [rx2, vx, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        rw [if_neg]; intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
  have hpsi_y2 : psiM y2m0 = 0 := by
    change psiM (algebraMap R0 Rm0 ry2) = 0
    rw [IsLocalization.lift_eq]
    apply SqZero3.ext
    · change ry2.val.coeff 0 = 0
      simp only [ry2, vy, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      rw [if_neg]; intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 1) h; simp at this
    · funext i; fin_cases i
      · change ry2.val.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0
        simp only [ry2, vy, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        rw [if_neg]; intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 1) h; simp at this
      · change ry2.val.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) = 0
        simp only [ry2, vy, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        rw [if_neg]; intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 1) h; simp at this
      · change ry2.val.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) = 0
        simp only [ry2, vy, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        rw [if_neg]; intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 1) h; simp at this
  have hpsi_z : psiM zm0 = 0 := by
    change psiM (algebraMap R0 Rm0 rz) = 0
    rw [IsLocalization.lift_eq]
    apply SqZero3.ext
    · change rz.val.coeff 0 = 0
      simp only [rz, vz, MvPolynomial.X, MvPolynomial.coeff_monomial]
      rw [if_neg]; intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 2) h; simp at this
    · funext i; fin_cases i
      · change rz.val.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0
        simp only [rz, vz, MvPolynomial.X, MvPolynomial.coeff_monomial]
        rw [if_neg]; intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 2) h; simp at this
      · change rz.val.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) = 0
        simp only [rz, vz, MvPolynomial.X, MvPolynomial.coeff_monomial]
        rw [if_neg]; intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
      · change rz.val.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) = 0
        simp only [rz, vz, MvPolynomial.X, MvPolynomial.coeff_monomial]
        rw [if_neg]; intro h; have := congrArg (fun u : Fin 3 →₀ ℕ => u 1) h; simp at this
  let psi1 : Rm1 →+* SqZero3 := Ideal.Quotient.lift (Ideal.span {x2m0}) psiM (fun a ha => by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp ha; rw [map_mul, hpsi_x2, zero_mul])
  let psi2 : Rm2 →+* SqZero3 := Ideal.Quotient.lift (Ideal.span {y2m1}) psi1 (fun a ha => by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have : psi1 y2m1 = 0 := hpsi_y2
    rw [map_mul, this, zero_mul])
  let psi3 : Rm3 →+* SqZero3 := Ideal.Quotient.lift (Ideal.span {zm2}) psi2 (fun a ha => by
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have : psi2 zm2 = 0 := hpsi_z
    rw [map_mul, this, zero_mul])
  have hpsi3_surj : Function.Surjective psi3 := by
    rintro ⟨c, v⟩
    let r : R0 := algebraMap ℂ R0 c + algebraMap ℂ R0 (v 0) * rxy +
      algebraMap ℂ R0 (v 1) * rxz + algebraMap ℂ R0 (v 2) * ryz
    refine ⟨πm3 (πm2 (πm1 (algebraMap R0 Rm0 r))), ?_⟩
    change psiM (algebraMap R0 Rm0 r) = ⟨c, v⟩
    rw [IsLocalization.lift_eq]
    have hcoeff_r : ∀ d : Fin 3 →₀ ℕ,
        r.val.coeff d = (MvPolynomial.C c).coeff d +
          v 0 * (vx * vy).coeff d + v 1 * (vx * vz).coeff d + v 2 * (vy * vz).coeff d := fun d => by
      simp [r, rxy, rxz, ryz, MvPolynomial.coeff_C_mul]
    have hxy_mon : vx * vy = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      simp [vx, vy, MvPolynomial.X, MvPolynomial.monomial_mul]
    have hxz_mon : vx * vz = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 := by
      simp [vx, vz, MvPolynomial.X, MvPolynomial.monomial_mul]
    have hyz_mon : vy * vz = MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
      simp [vy, vz, MvPolynomial.X, MvPolynomial.monomial_mul]
    apply SqZero3.ext
    · change r.val.coeff 0 = c
      rw [hcoeff_r, hxy_mon, hxz_mon, hyz_mon]
      have h1 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 ≠ 0 := fun h => by
        have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
      have h2 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ≠ 0 := fun h => by
        have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
      have h3 : Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1 ≠ 0 := fun h => by
        have := congrArg (fun u : Fin 3 →₀ ℕ => u 1) h; simp at this
      simp [MvPolynomial.coeff_monomial, h1, h2, h3]
    · funext i; fin_cases i
      · change r.val.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = v 0
        rw [hcoeff_r, hxy_mon, hxz_mon, hyz_mon]
        have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h => by
          have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
        have h2 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ≠
            Finsupp.single 0 1 + Finsupp.single 1 1 := fun h => by
          have := congrArg (fun u : Fin 3 →₀ ℕ => u 1) h; simp at this
        have h3 : Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1 ≠
            Finsupp.single 0 1 + Finsupp.single 1 1 := fun h => by
          have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
        simp [MvPolynomial.coeff_C, MvPolynomial.coeff_monomial, h0, h2, h3]
      · change r.val.coeff (Finsupp.single 0 1 + Finsupp.single 2 1) = v 1
        rw [hcoeff_r, hxy_mon, hxz_mon, hyz_mon]
        have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 2 1 := fun h => by
          have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
        have h1 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 ≠
            Finsupp.single 0 1 + Finsupp.single 2 1 := fun h => by
          have := congrArg (fun u : Fin 3 →₀ ℕ => u 1) h; simp at this
        have h3 : Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1 ≠
            Finsupp.single 0 1 + Finsupp.single 2 1 := fun h => by
          have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
        simp [MvPolynomial.coeff_C, MvPolynomial.coeff_monomial, h0, h1, h3]
      · change r.val.coeff (Finsupp.single 1 1 + Finsupp.single 2 1) = v 2
        rw [hcoeff_r, hxy_mon, hxz_mon, hyz_mon]
        have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 + Finsupp.single 2 1 := fun h => by
          have := congrArg (fun u : Fin 3 →₀ ℕ => u 1) h; simp at this
        have h1 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 ≠
            Finsupp.single 1 1 + Finsupp.single 2 1 := fun h => by
          have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
        have h2 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ≠
            Finsupp.single 1 1 + Finsupp.single 2 1 := fun h => by
          have := congrArg (fun u : Fin 3 →₀ ℕ => u 0) h; simp at this
        simp [MvPolynomial.coeff_C, MvPolynomial.coeff_monomial, h0, h1, h2]
  have hpsi3_inj : Function.Injective psi3 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨r, s⟩, ha⟩ := IsLocalization.surj m0.primeCompl a
    have hr0 : psiR0 r = 0 := by
      have h1 : psiM a = 0 := hx
      have h2 := congrArg psiM ha
      rw [map_mul, h1, zero_mul, IsLocalization.lift_eq] at h2
      exact h2.symm
    have hr_span : r ∈ Ideal.span ({rx2, ry2, rz} : Set R0) := ker_psiR0_le_span r hr0
    let compMap : R0 →+* Rm3 := (πm3.comp (πm2.comp πm1)).comp (algebraMap R0 Rm0)
    have hcomp_span : ∀ t ∈ Ideal.span ({rx2, ry2, rz} : Set R0), compMap t = 0 := by
      intro t ht
      have hle : Ideal.span ({rx2, ry2, rz} : Set R0) ≤ RingHom.ker compMap := by
        rw [Ideal.span_le]
        intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl | rfl
        · change πm3 (πm2 (πm1 x2m0)) = 0
          have h1 : πm1 x2m0 = 0 := by rw [πm1]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [h1, map_zero, map_zero]
        · change πm3 (πm2 y2m1) = 0
          have h2 : πm2 y2m1 = 0 := by rw [πm2]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [h2, map_zero]
        · change πm3 zm2 = 0
          rw [πm3]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      exact hle ht
    have hu : IsUnit (πm3 (πm2 (πm1 (algebraMap R0 Rm0 s.1)))) :=
      (IsLocalization.map_units Rm0 s).map (πm3.comp (πm2.comp πm1))
    have hmul0 : πm3 (πm2 (πm1 a)) * πm3 (πm2 (πm1 (algebraMap R0 Rm0 s.1))) = 0 := by
      rw [← map_mul, ← map_mul, ← map_mul, ha]; exact hcomp_span r hr_span
    change πm3 (πm2 (πm1 a)) = 0
    exact hu.mul_right_cancel (hmul0.trans (zero_mul _).symm)
  exact RingEquiv.ofBijective psi3 ⟨hpsi3_inj, hpsi3_surj⟩

/-- `R0` is NOT a Gorenstein ring: its localization at `m0` has infinite self-injective dimension. -/
lemma not_isGorensteinRing_R0 : ¬ IsGorensteinRing R0 := by
  intro hGor
  have hLoc := hGor ⟨m0, m0_isPrime⟩
  rcases hLoc with ⟨_, _, d, hd⟩
  obtain ⟨hreg1, hreg2, hreg3⟩ := isSMulRegular_Rm_seq
  have hnt0 : Nontrivial (Abelian.Ext.{0} (ModuleCat.of SqZero3 K0Type)
      (ModuleCat.of SqZero3 SqZero3) (d + 1)) :=
    nontrivial_ext_sqZero3 (d + 1) (by omega)
  obtain ⟨M2, hnt2⟩ := nontrivial_ext_of_quot_regular zm2 hreg3 equiv_Rm3_SqZero3 hnt0
  obtain ⟨M1, hnt1⟩ := nontrivial_ext_of_quot_regular y2m1 hreg2 (RingEquiv.refl Rm2) hnt2
  obtain ⟨M0, hntm⟩ := nontrivial_ext_of_quot_regular x2m0 hreg1 (RingEquiv.refl Rm1) hnt1
  obtain ⟨a, b, hab⟩ := hntm
  have ha0 : a = 0 := Abelian.Ext.eq_zero_of_hasInjectiveDimensionLT a (d + 1) (by omega)
  have hb0 : b = 0 := Abelian.Ext.eq_zero_of_hasInjectiveDimensionLT b (d + 1) (by omega)
  exact hab (ha0.trans hb0.symm)

end MO281854Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281854.main) := fun h =>
  MO281854Proof.not_isGorensteinRing_R0
    (h ℂ MO281854Proof.R0 MO281854Proof.isDeminormal_R0 MO281854Proof.isGorensteinRing_norm)
