import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1

/-!
Compute the intersection multiplicity of a prime quotient and a principal quotient in both
orders. The two-term resolution and the homology sequence for multiplication by the generator
identify degree-one Tor with the same kernel in the prime quotient.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct Pointwise

namespace PrincipalIntersection

noncomputable section

variable {R : Type} [CommRing R]

abbrev principal (x : R) := Ideal.span ({x} : Set R)

private def quotientTerm (x : R) (M : ModuleCat.{0} R) :
    M ⟶ ((tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R (R ⧸ principal x))).obj M :=
  ModuleCat.ofHom (TensorProduct.mk R (R ⧸ principal x) M 1)

private lemma quotientTerm_surjective (x : R) (M : ModuleCat.{0} R) :
    Function.Surjective (quotientTerm x M) := by
  let e := TensorProduct.quotTensorEquivQuotSMul M (principal x)
  intro a
  obtain ⟨b, hb⟩ := (principal x • (⊤ : Submodule R M)).mkQ_surjective (e a)
  refine ⟨b, e.injective ?_⟩
  change e ((1 : R ⧸ principal x) ⊗ₜ[R] b) = e a
  rw [show e ((1 : R ⧸ principal x) ⊗ₜ[R] b) = Submodule.Quotient.mk b from
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul _ _]
  exact hb

private lemma quotientTerm_kernel (x : R) (M : ModuleCat.{0} R) (m : M) :
    quotientTerm x M m = 0 ↔ ∃ v : M, x • v = m := by
  let e := TensorProduct.quotTensorEquivQuotSMul M (principal x)
  rw [← e.map_eq_zero_iff]
  change TensorProduct.quotTensorEquivQuotSMul M (principal x) (1 ⊗ₜ[R] m) = 0 ↔ _
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

private def quotientMap (x : R) (K : ChainComplex (ModuleCat.{0} R) ℕ) :
    K ⟶ (((tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R (R ⧸ principal x))).mapHomologicalComplex _).obj K where
  f i := quotientTerm x (K.X i)
  comm' i j _ := by
    ext v
    change (1 : R ⧸ principal x) ⊗ₜ[R] ((K.d i j).hom v) =
      (K.d i j).hom.lTensor (R ⧸ principal x) ((1 : R ⧸ principal x) ⊗ₜ[R] v)
    simp

private def quotientSequence (x : R) (K : ChainComplex (ModuleCat.{0} R) ℕ) :
    ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ) :=
  ShortComplex.mk (x • 𝟙 K) (quotientMap x K) (by
    ext i v
    change quotientTerm x (K.X i) (x • v) = 0
    exact (quotientTerm_kernel x _ _).2 ⟨v, rfl⟩)

private lemma quotientSequence_exact (x : R) (K : ChainComplex (ModuleCat.{0} R) ℕ)
    (hx : ∀ i, IsSMulRegular (K.X i) x) :
    (quotientSequence x K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  apply ShortComplex.ShortExact.mk'
  · apply (ShortComplex.moduleCat_exact_iff _).2
    intro z hz
    exact (quotientTerm_kernel x (K.X i) z).1 hz
  · apply (ModuleCat.mono_iff_injective _).2
    exact hx i
  · apply (ModuleCat.epi_iff_surjective _).2
    exact quotientTerm_surjective x (K.X i)


private abbrev quotientFunctor (x : R) :=
  (tensoringLeft (ModuleCat.{0} R)).obj (ModuleCat.of R (R ⧸ principal x))

private noncomputable def resolutionH0 (N : ModuleCat.{0} R) (P : ProjectiveResolution N) :
    P.complex.homology 0 ≅ N :=
  asIso (HomologicalComplex.homologyMap P.π 0) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 N

private lemma homology_scalar (K : ChainComplex (ModuleCat.{0} R) ℕ) (x : R) (i : ℕ) :
    HomologicalComplex.homologyMap (x • 𝟙 K) i = x • 𝟙 (K.homology i) := by
  change ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ i).map (x • 𝟙 K)) = _
  have h : (HomologicalComplex.shortComplexFunctor _ _ i).map (x • 𝟙 K) = x • 𝟙 (K.sc i) := by
    ext <;> rfl
  rw [h, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
  rfl

/-- The homology sequence for multiplication by `x` computes Tor with the quotient on the left. -/
private lemma quotient_left_homology {x : R} (hx : x ∈ nonZeroDivisors R)
    (N : ModuleCat.{0} R) (P : ProjectiveResolution N) :
    (∀ n : ℕ, IsZero ((((quotientFunctor x).mapHomologicalComplex _).obj P.complex).homology (n + 2))) ∧
    Nonempty (((((quotientFunctor x).mapHomologicalComplex _).obj P.complex).homology 1) ≃ₗ[R]
      LinearMap.ker (x • (LinearMap.id : N →ₗ[R] N))) := by
  let K := P.complex
  let S := quotientSequence x K
  have hS : S.ShortExact := quotientSequence_exact x K fun i =>
    Module.Flat.isSMulRegular_of_nonZeroDivisors hx
  have hK (i : ℕ) : IsZero (K.homology (i + 1)) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (P.complex_exactAt_succ i)
  constructor
  · intro n
    exact (hS.homology_exact₃ (n + 2) (n + 1) rfl).isZero_X₂
      ((hK (n + 1)).eq_of_src _ _) ((hK n).eq_of_tgt _ _)
  · let e := (resolutionH0 N P).toLinearEquiv
    let d : S.X₃.homology 1 ⟶ K.homology 0 := hS.δ 1 0 rfl
    have inj : Function.Injective d := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.2
      intro u hu
      obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₃ 1 0 rfl) u hu
      have hs : Subsingleton (K.homology 1) := ModuleCat.isZero_iff_subsingleton.mp (hK 0)
      have hv0 : v = 0 := @Subsingleton.elim (K.homology 1) hs v 0
      rw [← hv, hv0, map_zero]
    have scalar (z : K.homology 0) : HomologicalComplex.homologyMap S.f 0 z = x • z := by
      change HomologicalComplex.homologyMap (x • 𝟙 K) 0 z = _
      rw [homology_scalar]
      rfl
    have rangeD (z : K.homology 0) : (∃ u, d u = z) ↔ x • z = 0 := by
      constructor
      · rintro ⟨u, rfl⟩
        rw [← scalar]
        exact congrArg (fun f => (f : S.X₃.homology 1 ⟶ S.X₂.homology 0) u) (hS.δ_comp 1 0 rfl)
      · intro hz
        exact (ShortComplex.moduleCat_exact_iff _).1 (hS.homology_exact₁ 1 0 rfl) z ((scalar z).trans hz)
    let g : S.X₃.homology 1 →ₗ[R] N := e.toLinearMap.comp d.hom
    have rg : LinearMap.range g = LinearMap.ker (x • (LinearMap.id : N →ₗ[R] N)) := by
      ext z
      change (∃ u, e (d u) = z) ↔ x • z = 0
      obtain ⟨v, rfl⟩ := e.surjective z
      simp only [← map_smul, e.map_eq_zero_iff]
      constructor
      · rintro ⟨u, hu⟩
        exact (rangeD v).1 ⟨u, e.injective hu⟩
      · intro hv
        obtain ⟨u, hu⟩ := (rangeD v).2 hv
        exact ⟨u, congrArg e hu⟩
    exact ⟨(LinearEquiv.ofInjective g (e.injective.comp inj)).trans (LinearEquiv.ofEq _ _ rg)⟩

private def term (R : Type) [CommRing R] : ℕ → ModuleCat.{0} R
  | 0 => ModuleCat.of R R
  | 1 => ModuleCat.of R R
  | _ + 2 => ModuleCat.of R PUnit

private def differential (x : R) : ∀ n : ℕ, term R (n + 1) ⟶ term R n
  | 0 => x • 𝟙 (ModuleCat.of R R)
  | _ + 1 => 0

private abbrev twoTerm (x : R) : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (term R) (differential x) (by
    intro n
    cases n <;> exact Limits.zero_comp)

private lemma first_d (x : R) :
    (twoTerm x).d 1 0 = x • 𝟙 (ModuleCat.of R R) :=
  ChainComplex.of_d _ _ 0

private lemma later_d (x : R) (i : ℕ) :
    (twoTerm x).d (i + 2) (i + 1) = 0 :=
  ChainComplex.of_d _ _ (i + 1)

private lemma augmentation_comp (x : R) :
    CategoryStruct.comp ((twoTerm x).d 1 0) (ModuleCat.ofHom (principal x).mkQ) = 0 := by
  rw [first_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change R at t
  change (Ideal.Quotient.mk (principal x)) (x * t) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

private def augmentation (x : R) : twoTerm x ⟶
    (ChainComplex.single₀ (ModuleCat.{0} R)).obj (ModuleCat.of R (R ⧸ principal x)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom (principal x).mkQ, augmentation_comp x⟩

private lemma augmentation_zero (x : R) :
    (augmentation x).f 0 = ModuleCat.ofHom (principal x).mkQ :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := twoTerm x)
    (X := ModuleCat.of R (R ⧸ principal x)) (ModuleCat.ofHom (principal x).mkQ) (augmentation_comp x)

private lemma exact_positive {x : R} (hx : x ∈ nonZeroDivisors R) (n : ℕ) :
    (twoTerm x).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp only [ChainComplex.prev]; rfl) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro z hz
  cases n with
  | zero =>
    change R at z
    change ((twoTerm x).d 1 0) z = 0 at hz
    rw [first_d] at hz
    change x * z = 0 at hz
    have hzero : z = 0 := (mem_nonZeroDivisors_iff_right.mp hx) z (by simpa only [mul_comm z x] using hz)
    refine ⟨0, ?_⟩
    rw [map_zero]
    change (0 : R) = z
    exact hzero.symm
  | succ n =>
    change ∃ w : term R (n + 3), ((twoTerm x).d (n + 3) (n + 2)) w = z
    exact ⟨0, @Subsingleton.elim PUnit _ _ _⟩

/-- Multiplication by a non-zero-divisor gives a two-term free resolution of the quotient. -/
private def quotientResolution {x : R} (hx : x ∈ nonZeroDivisors R) :
    ProjectiveResolution (ModuleCat.of R (R ⧸ principal x)) where
  complex := twoTerm x
  projective n := by
    change Projective (term R n)
    match n with
    | 0 | 1 => change Projective (ModuleCat.of R R); infer_instance
    | _ + 2 => change Projective (ModuleCat.of R PUnit); infer_instance
  π := augmentation x
  quasiIso := by
    rw [quasiIso_iff]
    intro n
    cases n with
    | succ n =>
      apply (quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)).2
      exact exact_positive hx n
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,
        ShortComplex.quasiIso_iff_of_zeros' _ ((twoTerm x).shape 0 0 (by decide))
          (by rfl) (by rfl)]
      constructor
      · apply (ShortComplex.moduleCat_exact_iff _).2
        intro a ha
        change (augmentation x).f 0 a = 0 at ha
        rw [augmentation_zero] at ha
        change (Ideal.Quotient.mk (principal x)) a = 0 at ha
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
        refine ⟨b, ?_⟩
        change (twoTerm x).d 1 0 b = a
        rw [first_d]
        exact hb.symm
      · change Epi ((augmentation x).f 0)
        rw [augmentation_zero]
        exact (ModuleCat.epi_iff_surjective _).2 (principal x).mkQ_surjective

/-- After tensoring the two-term resolution, the only positive homology is the scalar kernel. -/
private lemma right_homology (M : ModuleCat.{0} R) (x : R) :
    let F := (tensoringLeft (ModuleCat.{0} R)).obj M
    let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (twoTerm x)
    (∀ n : ℕ, IsZero (K.homology (n + 2))) ∧
      Nonempty ((K.homology 1) ≃ₗ[R] LinearMap.ker (x • (LinearMap.id : M →ₗ[R] M))) := by
  let F := (tensoringLeft (ModuleCat.{0} R)).obj M
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (twoTerm x)
  have hzero (n : ℕ) : IsZero (K.X (n + 2)) := by
    change IsZero (F.obj (ModuleCat.of R PUnit))
    exact F.map_isZero (ModuleCat.isZero_of_subsingleton _)
  constructor
  · intro n
    exact ShortComplex.isZero_homology_of_isZero_X₂ _ (hzero n)
  · let S := K.sc' 2 1 0
    have hf : S.f = 0 := (hzero 0).eq_of_src _ _
    have : IsIso S.homologyπ := ShortComplex.isIso_homologyπ S hf
    let eS : K.homology 1 ≅ S.homology := (ShortComplex.homologyFunctor _).mapIso
      (K.isoSc' 2 1 0 (by simp only [ChainComplex.prev]; rfl) (by simp))
    let eH : K.homology 1 ≅ ModuleCat.of R (LinearMap.ker S.g.hom) :=
      eS ≪≫ (asIso S.homologyπ).symm ≪≫ S.moduleCatCyclesIso
    let e := TensorProduct.rid R M
    have hmap : S.g.hom = x • (LinearMap.id : (M ⊗[R] R) →ₗ[R] (M ⊗[R] R)) := by
      change (F.map ((twoTerm x).d 1 0)).hom = _
      rw [first_d]
      apply TensorProduct.ext'
      intro m a
      change m ⊗ₜ[R] (x • a) = x • (m ⊗ₜ[R] a)
      simp
    have hk : (LinearMap.ker S.g.hom).map e.toLinearMap =
        LinearMap.ker (x • (LinearMap.id : M →ₗ[R] M)) := by
      rw [hmap]
      ext m
      obtain ⟨v, rfl⟩ := e.surjective m
      change (∃ w, x • w = 0 ∧ e w = e v) ↔ x • e v = 0
      constructor
      · rintro ⟨w, hw, hv⟩
        rw [← hv, ← map_smul, hw, map_zero]
      · intro hv
        refine ⟨v, e.injective ?_, rfl⟩
        simpa only [map_smul, map_zero] using hv
    exact ⟨eH.toLinearEquiv.trans (e.ofSubmodules _ _ hk)⟩


private abbrev torModule (M N : ModuleCat.{0} R) (i : ℕ) :=
  ((Tor (ModuleCat.{0} R) i).obj M).obj N

/-- Only degrees zero and one contribute to the alternating sum of lengths. -/
private lemma inter_from_resolution (M N : ModuleCat.{0} R) (P : ProjectiveResolution N)
    (U : Type) [AddCommGroup U] [Module R U]
    (hz : ∀ n : ℕ, IsZero (((((tensoringLeft (ModuleCat.{0} R)).obj M).mapHomologicalComplex _).obj
      P.complex).homology (n + 2)))
    (h₁ : Nonempty ((((((tensoringLeft (ModuleCat.{0} R)).obj M).mapHomologicalComplex _).obj
      P.complex).homology 1) ≃ₗ[R] U)) :
    Module.intersectionMultiplicity R M N =
      ((Module.length R (M ⊗[R] N)).toNat : ℤ) - (Module.length R U).toNat := by
  let F := (tensoringLeft (ModuleCat.{0} R)).obj M
  have e₀ : torModule M N 0 ≅ ModuleCat.of R (M ⊗[R] N) := F.leftDerivedZeroIsoSelf.app N
  obtain ⟨e⟩ := h₁
  let e₁ : torModule M N 1 ≃ₗ[R] U := (P.isoLeftDerivedObj F 1).toLinearEquiv.trans e
  change (∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (Module.length R (torModule M N i)).toNat) = _
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
      pow_one, neg_one_mul, e₀.toLinearEquiv.length_eq, e₁.length_eq]
    rfl
  · intro i hi
    change i ∈ Finset.range 2
    rw [Finset.mem_range]
    by_contra! h
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 2 := ⟨i - 2, by omega⟩
    have hzero : IsZero (torModule M N (n + 2)) := (hz n).of_iso (P.isoLeftDerivedObj F (n + 2))
    have : Subsingleton (torModule M N (n + 2)) := ModuleCat.isZero_iff_subsingleton.mp hzero
    apply hi
    simp

open scoped Classical in
private theorem principal_formula (R : Type) [CommRing R] [IsDomain R]
    (P : Ideal R) [P.IsPrime] (x : R) (hx : x ≠ 0) :
    let A := R ⧸ P
    let B := R ⧸ principal x
    let v : ℤ := if x ∈ P then 0 else ((Module.length R (A ⊗[R] B)).toNat : ℤ)
    Module.intersectionMultiplicity R A B = v ∧ Module.intersectionMultiplicity R B A = v := by
  classical
  let A := ModuleCat.of R (R ⧸ P)
  let B := ModuleCat.of R (R ⧸ principal x)
  let U := LinearMap.ker (x • (LinearMap.id : A →ₗ[R] A))
  have hx' : x ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hx
  obtain ⟨hz₁, he₁⟩ := right_homology A x
  have hab := inter_from_resolution A B (quotientResolution hx') U hz₁ he₁
  obtain ⟨hz₂, he₂⟩ := quotient_left_homology hx' A (projectiveResolution A)
  have hba := inter_from_resolution B A (projectiveResolution A) U hz₂ he₂
  have hcomm : Module.length R (B ⊗[R] A) = Module.length R (A ⊗[R] B) :=
    (TensorProduct.comm R B A).length_eq
  change Module.intersectionMultiplicity R A B = _ ∧ Module.intersectionMultiplicity R B A = _
  rw [hab, hba, hcomm]
  by_cases hp : x ∈ P
  · have zeroScalar (a : A) : x • a = 0 := by
      change R ⧸ P at a
      change Ideal.Quotient.mk P x * a = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, zero_mul]
    have kerTop : U = ⊤ := by
      apply eq_top_iff.mpr
      intro a _
      exact zeroScalar a
    have lU : Module.length R U = Module.length R A :=
      ((LinearEquiv.ofEq _ _ kerTop).trans Submodule.topEquiv).length_eq
    have hsub : (principal x • (⊤ : Submodule R A)) = ⊥ := by
      rw [Submodule.ideal_span_singleton_smul]
      apply eq_bot_iff.mpr
      intro a ha
      obtain ⟨v, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 ha
      rw [zeroScalar v]
      exact Submodule.zero_mem _
    have lAB : Module.length R (A ⊗[R] B) = Module.length R A :=
      ((TensorProduct.tensorQuotEquivQuotSMul A (principal x)).trans
        (Submodule.quotEquivOfEqBot _ hsub)).length_eq
    simp [hp, lAB, lU]
  · have kerBot : U = ⊥ := by
      apply eq_bot_iff.mpr
      intro a ha
      change R ⧸ P at a
      change Ideal.Quotient.mk P x * a = 0 at ha
      exact (mul_eq_zero.mp ha).resolve_left fun h => hp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hlen : Module.length R U = 0 := by rw [kerBot]; simp
    simp [hp, hlen]
    rfl

end
end PrincipalIntersection

open PrincipalIntersection in
theorem OMA.solution : OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1.H1 := by
  intro R _ _ P _ x hx
  have : IsDomain R := OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R1.isDomain_of_isRegularLocalRing R
  exact principal_formula R P x hx
