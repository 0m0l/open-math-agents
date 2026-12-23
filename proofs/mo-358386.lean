import OMAStatements.S_mo_358386

namespace OMA.P_mo_358386

open NumberField IsDedekindDomain OMA.S_mo_358386
open scoped NumberField.AdeleRing NNReal RestrictedProduct

noncomputable section

private lemma conjIntEquiv_symm_eq (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    (conjIntEquiv K).symm = conjIntEquiv K := by
  ext r
  dsimp only [conjIntEquiv]
  rw [NumberField.RingOfIntegers.mapRingEquiv_symm_apply,
    NumberField.RingOfIntegers.mapRingEquiv_apply]
  change (IsCMField.complexConj K).symm (r : K) = IsCMField.complexConj K (r : K)
  rw [AlgEquiv.symm_apply_eq]
  exact (IsCMField.complexConj_apply_apply K (r : K)).symm

private lemma conjHeightOne_involutive (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    conjHeightOne K (conjHeightOne K v) = v := by
  ext r
  change r ∈ (v.asIdeal.comap (conjIntEquiv K).symm.toRingHom).comap
    (conjIntEquiv K).symm.toRingHom ↔ r ∈ v.asIdeal
  simp only [Ideal.mem_comap, conjIntEquiv_symm_eq]
  have h : conjIntEquiv K (conjIntEquiv K r) = r := by
    apply Subtype.ext
    change ((conjIntEquiv K (conjIntEquiv K r) : 𝓞 K) : K) = (r : K)
    dsimp only [conjIntEquiv]
    rw [NumberField.RingOfIntegers.mapRingEquiv_apply,
      NumberField.RingOfIntegers.mapRingEquiv_apply]
    exact IsCMField.complexConj_apply_apply K (r : K)
  change ((conjIntEquiv K).toRingHom ((conjIntEquiv K).toRingHom r)) ∈ v.asIdeal ↔ r ∈ v.asIdeal
  change conjIntEquiv K (conjIntEquiv K r) ∈ v.asIdeal ↔ r ∈ v.asIdeal
  rw [h]

private lemma conjIntEquiv_intCast (K : Type*) [Field K] [NumberField K] [IsCMField K] (z : ℤ) :
    conjIntEquiv K (algebraMap ℤ (𝓞 K) z) = algebraMap ℤ (𝓞 K) z := by
  simp [map_intCast]

private lemma valuation_conjHeightOne (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (conjHeightOne K v).valuation K x = v.valuation K (conjRingEquiv K x) := by
  have hint : ∀ r : 𝓞 K, (conjHeightOne K v).intValuation r = v.intValuation (conjIntEquiv K r) := by
    intro r
    by_cases hr : r = 0
    · subst hr; simp
    · have hσr : conjIntEquiv K r ≠ 0 := by simp [hr]
      rw [(conjHeightOne K v).intValuation_eq_exp_neg_multiplicity hr,
        v.intValuation_eq_exp_neg_multiplicity hσr]
      have hdvd : ∀ n : ℕ,
          (conjHeightOne K v).asIdeal ^ n ∣ Ideal.span {r} ↔
            v.asIdeal ^ n ∣ Ideal.span {conjIntEquiv K r} := by
        intro n
        rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
          Ideal.span_singleton_le_iff_mem]
        have hmap : Ideal.map (conjIntEquiv K).toRingHom ((conjHeightOne K v).asIdeal ^ n) =
            v.asIdeal ^ n := by
          rw [Ideal.map_pow]
          congr 1
          change Ideal.map (conjIntEquiv K).toRingHom
            (v.asIdeal.comap (conjIntEquiv K).symm.toRingHom) = v.asIdeal
          rw [conjIntEquiv_symm_eq]
          exact Ideal.map_comap_eq_self_of_equiv (conjIntEquiv K) v.asIdeal
        constructor
        · intro h
          rw [← hmap]
          exact Ideal.mem_map_of_mem _ h
        · intro h
          rw [← hmap] at h
          rcases (Ideal.mem_map_iff_of_surjective _ (conjIntEquiv K).surjective).mp h with
            ⟨y, hy, hyr⟩
          have : y = r := (conjIntEquiv K).injective hyr
          exact this ▸ hy
      have hfm₁ : FiniteMultiplicity (conjHeightOne K v).asIdeal (Ideal.span {r}) :=
        FiniteMultiplicity.of_prime_left (conjHeightOne K v).prime
          (Submodule.span_singleton_eq_bot.mp.mt hr)
      have hfm₂ : FiniteMultiplicity v.asIdeal (Ideal.span {conjIntEquiv K r}) :=
        FiniteMultiplicity.of_prime_left v.prime (Submodule.span_singleton_eq_bot.mp.mt hσr)
      rw [WithZero.exp_inj, neg_inj, Int.natCast_inj]
      exact le_antisymm
        (hfm₂.le_multiplicity_of_pow_dvd <| (hdvd _).mp (pow_multiplicity_dvd _ _))
        (hfm₁.le_multiplicity_of_pow_dvd <| (hdvd _).mpr (pow_multiplicity_dvd _ _))
  rcases IsFractionRing.div_surjective (𝓞 K) x with ⟨a, b, hb, rfl⟩
  rw [map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, hint a, hint b]
  change v.intValuation (conjIntEquiv K a) / v.intValuation (conjIntEquiv K b) =
    v.valuation K (algebraMap (𝓞 K) K (conjIntEquiv K a) / algebraMap (𝓞 K) K (conjIntEquiv K b))
  rw [map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap]

private lemma continuous_withValConj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) : Continuous (withValConj K v) := by
  let v' := conjHeightOne K v
  refine continuous_of_continuousAt_zero (withValConj K v) ?_
  rw [ContinuousAt, map_zero,
    (Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  obtain ⟨r, s, hr₀, hs₀, hr⟩ :=
    Valuation.restrict_exists_div_eq (Valued.v (R := WithVal (v.valuation K))) γ
  let r' : WithVal (v'.valuation K) := WithVal.toVal (v'.valuation K) (conjRingEquiv K r.ofVal)
  let s' : WithVal (v'.valuation K) := WithVal.toVal (v'.valuation K) (conjRingEquiv K s.ofVal)
  have hval_eq : ∀ y : WithVal (v'.valuation K), Valued.v (withValConj K v y) = Valued.v y := fun y =>
    (valuation_conjHeightOne K v y.ofVal).symm
  have hr'_eq : Valued.v r' = Valued.v r := by
    change v'.valuation K (conjRingEquiv K r.ofVal) = v.valuation K r.ofVal
    rw [valuation_conjHeightOne]
    exact congrArg (v.valuation K) (IsCMField.complexConj_apply_apply K r.ofVal)
  have hs'_eq : Valued.v s' = Valued.v s := by
    change v'.valuation K (conjRingEquiv K s.ofVal) = v.valuation K s.ofVal
    rw [valuation_conjHeightOne]
    exact congrArg (v.valuation K) (IsCMField.complexConj_apply_apply K s.ofVal)
  have hr'₀ : Valued.v.restrict r' ≠ 0 := by
    refine (Valuation.restrict_pos_iff Valued.v r').mpr ?_ |>.ne'
    rw [hr'_eq]
    exact hr₀
  have hs'₀ : Valued.v.restrict s' ≠ 0 := by
    refine (Valuation.restrict_pos_iff Valued.v s').mpr ?_ |>.ne'
    rw [hs'_eq]
    exact hs₀
  refine ⟨Units.mk0 (Valued.v.restrict r' / Valued.v.restrict s') (div_ne_zero hr'₀ hs'₀), trivial, ?_⟩
  intro x hx
  simp only [Set.mem_ofPred_eq, Units.val_mk0] at hx ⊢
  rw [Valuation.restrict_lt_iff_lt_embedding] at hx ⊢
  rw [map_div₀, Valuation.embedding_restrict, Valuation.embedding_restrict] at hx
  rw [← hr, map_div₀, Valuation.embedding_restrict, Valuation.embedding_restrict]
  rwa [hval_eq, ← hr'_eq, ← hs'_eq]

private lemma adicConj_continuous (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) : Continuous (adicConj K v) :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K v).comp <|
    UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion K (conjHeightOne K v))

private lemma absNorm_conjHeightOne (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm (conjHeightOne K v).asIdeal = Ideal.absNorm v.asIdeal := by
  have heq : Ideal.map (conjIntEquiv K).toRingHom (conjHeightOne K v).asIdeal = v.asIdeal := by
    change Ideal.map (conjIntEquiv K).toRingHom
      (v.asIdeal.comap (conjIntEquiv K).symm.toRingHom) = v.asIdeal
    rw [conjIntEquiv_symm_eq]
    exact Ideal.map_comap_eq_self_of_equiv (conjIntEquiv K) v.asIdeal
  let qequiv : (𝓞 K ⧸ (conjHeightOne K v).asIdeal) ≃+* (𝓞 K ⧸ v.asIdeal) :=
    Ideal.quotientEquiv (conjHeightOne K v).asIdeal v.asIdeal (conjIntEquiv K) heq.symm
  simp only [Ideal.absNorm_apply]
  exact Nat.card_congr qequiv.toEquiv

private lemma infPlaceConj_continuous (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (w : InfinitePlace K) : Continuous (infPlaceConj K w) := by
  unfold infPlaceConj
  refine (InfinitePlace.Completion.continuous_ofCompletion w).comp ?_
  refine UniformSpace.Completion.continuous_map.comp ?_
  exact InfinitePlace.Completion.continuous_toCompletion w

private lemma norm_infPlaceConj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (w : InfinitePlace K) (x : w.Completion) :
    ‖infPlaceConj K w x‖ = ‖x‖ := by
  refine InfinitePlace.Completion.induction_on w x ?_ ?_
  · exact isClosed_eq (continuous_norm.comp (infPlaceConj_continuous K w)) continuous_norm
  · intro a
    have hcoe : infPlaceConj K w (a : w.Completion) =
        ((conjRingEquiv K a.ofAbs : K) : w.Completion) := by
      apply InfinitePlace.Completion.ext
      change UniformSpace.Completion.map (WithAbs.map w.1 w.1 (conjRingEquiv K).toRingHom)
        (a : w.1.Completion) = (WithAbs.toAbs w.1 (conjRingEquiv K a.ofAbs) : w.1.Completion)
      have hiso : Isometry (WithAbs.map w.1 w.1 (conjRingEquiv K).toRingHom) :=
        AddMonoidHomClass.isometry_of_norm _ fun y => by
          rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.map_apply]
          change w (IsCMField.complexConj K y.ofAbs) = w y.ofAbs
          exact IsCMField.infinitePlace_complexConj K w y.ofAbs
      rw [UniformSpace.Completion.map_coe hiso.uniformContinuous]
      rfl
    rw [hcoe]
    have h1 : ‖(a : w.Completion)‖ = w a.ofAbs := by
      simpa using InfinitePlace.Completion.norm_coe w a
    have h2 : ‖((conjRingEquiv K a.ofAbs : K) : w.Completion)‖ = w (conjRingEquiv K a.ofAbs) := by
      simpa using InfinitePlace.Completion.norm_coe w (WithAbs.toAbs w.1 (conjRingEquiv K a.ofAbs))
    rw [h1, h2]
    exact IsCMField.infinitePlace_complexConj K w a.ofAbs

private lemma norm_adicConj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : (conjHeightOne K v).adicCompletion K) :
    ‖adicConj K v x‖ = ‖x‖ := by
  let v' := conjHeightOne K v
  have hclosed : IsClosed {y : v'.adicCompletion K | ‖adicConj K v y‖ = ‖y‖} :=
    isClosed_eq (continuous_norm.comp (adicConj_continuous K v)) continuous_norm
  have hdense : DenseRange ((HeightOneSpectrum.adicCompletion.ofCompletion (K := K) (v := v')) ∘
      ((↑) : WithVal (v'.valuation K) → (v'.valuation K).Completion)) :=
    (HeightOneSpectrum.adicCompletion.ofCompletion_surjective K v').denseRange.comp
      UniformSpace.Completion.denseRange_coe
      (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K v')
  have heq_on : ∀ a : WithVal (v'.valuation K),
      ‖adicConj K v ((HeightOneSpectrum.adicCompletion.ofCompletion (K := K) (v := v')) a)‖ =
        ‖(HeightOneSpectrum.adicCompletion.ofCompletion (K := K) (v := v')) a‖ := by
    intro a
    change ‖adicConj K v ((a.ofVal : K) : v'.adicCompletion K)‖ =
      ‖((a.ofVal : K) : v'.adicCompletion K)‖
    have hadic : adicConj K v ((a.ofVal : K) : v'.adicCompletion K) =
        ((conjRingEquiv K a.ofVal : K) : v.adicCompletion K) := by
      apply HeightOneSpectrum.adicCompletion.ext
      change UniformSpace.Completion.map (withValConj K v) (a : (v'.valuation K).Completion) =
        (WithVal.toVal (v.valuation K) (conjRingEquiv K a.ofVal) : (v.valuation K).Completion)
      rw [UniformSpace.Completion.map_coe
        (uniformContinuous_addMonoidHom_of_continuous (continuous_withValConj K v))]
      rfl
    rw [hadic, NumberField.FinitePlace.norm_def, NumberField.FinitePlace.norm_def,
      HeightOneSpectrum.adicCompletion.valued_coe, HeightOneSpectrum.adicCompletion.valued_coe,
      valuation_conjHeightOne]
    have hnorm : Ideal.absNorm v'.asIdeal = Ideal.absNorm v.asIdeal :=
      absNorm_conjHeightOne K v
    set g := v.valuation K (conjRingEquiv K a.ofVal)
    congr 1
    by_cases hg : g = 0
    · simp [hg]
    · simp only [WithZeroMulInt.toNNReal_neg_apply _ hg, hnorm]
  have hsub : Set.range ((HeightOneSpectrum.adicCompletion.ofCompletion (K := K) (v := v')) ∘
      ((↑) : WithVal (v'.valuation K) → (v'.valuation K).Completion)) ⊆
      {y : v'.adicCompletion K | ‖adicConj K v y‖ = ‖y‖} := by
    rintro _ ⟨a, rfl⟩
    exact heq_on a
  have hclos : Set.univ ⊆ {y : v'.adicCompletion K | ‖adicConj K v y‖ = ‖y‖} := by
    rw [← hdense.closure_range]
    exact closure_minimal hsub hclosed
  exact hclos (Set.mem_univ x)

private lemma ideleNorm_ideleConj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (x : 𝔸[K]ˣ) : ideleNorm K (ideleConj K x) = ideleNorm K x := by
  simp only [ideleNorm, MonoidHom.coe_mk, OneHom.coe_mk]
  have hinf : ‖adeleFst K (ideleConj K x).1‖ = ‖adeleFst K x.1‖ := by
    simp only [InfiniteAdeleRing.norm_def]
    refine Finset.prod_congr rfl fun w _ => ?_
    change ‖infPlaceConj K w (adeleFst K x.1 w)‖ ^ w.mult = ‖adeleFst K x.1 w‖ ^ w.mult
    rw [norm_infPlaceConj]
  have hfin : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      ‖(adeleSnd K (ideleConj K x).1 v : v.adicCompletion K)‖) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(adeleSnd K x.1 v : v.adicCompletion K)‖ := by
    have hcomp := finprod_comp_equiv (conjHeightOne K)
      (f := fun v => ‖(adeleSnd K x.1 v : v.adicCompletion K)‖)
    rw [← hcomp]
    refine finprod_congr fun v => ?_
    change ‖adicConj K v (adeleSnd K x.1 (conjHeightOne K v))‖ =
      ‖adeleSnd K x.1 (conjHeightOne K v)‖
    exact norm_adicConj K v _
  rw [hinf, hfin]

private lemma ideleNorm_principal (K : Type*) [Field K] [NumberField K] (a : Kˣ) :
    ideleNorm K (principalIdele K a) = 1 := by
  simp only [ideleNorm, MonoidHom.coe_mk, OneHom.coe_mk, principalIdele, Units.coe_map]
  change ‖adeleFst K (algebraMap K 𝔸[K] (a : K))‖ *
    (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      ‖(adeleSnd K (algebraMap K 𝔸[K] (a : K)) v : v.adicCompletion K)‖) = 1
  have hinf : ‖adeleFst K (algebraMap K 𝔸[K] (a : K))‖ =
      ∏ w : InfinitePlace K, w (a : K) ^ w.mult := by
    rw [InfiniteAdeleRing.norm_def]
    refine Finset.prod_congr rfl fun w _ => ?_
    change ‖((a : K) : w.Completion)‖ ^ w.mult = _
    have hcoe : ‖((a : K) : w.Completion)‖ = w (a : K) := by
      simpa using InfinitePlace.Completion.norm_coe w (WithAbs.toAbs w.1 (a : K))
    rw [hcoe]
  have hfin : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
      ‖(adeleSnd K (algebraMap K 𝔸[K] (a : K)) v : v.adicCompletion K)‖) =
      ∏ᶠ w : NumberField.FinitePlace K, w (a : K) := by
    rw [← finprod_comp_equiv (NumberField.FinitePlace.equivHeightOneSpectrum (K := K)).symm]
    refine finprod_congr fun v => ?_
    change ‖((a : K) : v.adicCompletion K)‖ = (NumberField.FinitePlace.mk v) (a : K)
    rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.embedding_apply]
  rw [hinf, hfin]
  exact NumberField.prod_abs_eq_one a.ne_zero

private lemma finSupport_adeleSnd (K : Type*) [Field K] [NumberField K] (x : 𝔸[K]ˣ) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) =>
      ‖(adeleSnd K x.1 v : v.adicCompletion K)‖).Finite := by
  let xu : 𝔸ᶠ[K]ˣ := Units.map (adeleSnd K) x
  have hfin := FiniteAdeleRing.unitsEquiv_finite_valued_eq_one xu
  rw [Filter.eventually_cofinite] at hfin
  refine hfin.subset ?_
  intro v hv
  simp only [Function.mem_mulSupport, Set.mem_ofPred_eq] at hv ⊢
  intro h1
  change Valued.v (xu.1 v) = 1 at h1
  apply hv
  rw [NumberField.FinitePlace.norm_def]
  change (WithZeroMulInt.toNNReal _ (Valued.v (xu.1 v)) : ℝ) = 1
  rw [h1, map_one, NNReal.coe_one]

private lemma ideleNorm_pos (K : Type*) [Field K] [NumberField K] (x : 𝔸[K]ˣ) :
    0 < ideleNorm K x := by
  simp only [ideleNorm, MonoidHom.coe_mk, OneHom.coe_mk]
  refine mul_pos ?_ ?_
  · rw [InfiniteAdeleRing.norm_def]
    refine Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.mpr ?_) _
    have hinv : x.1 * (x⁻¹).1 = 1 := Units.mul_inv x
    have hmul : adeleFst K x.1 w * adeleFst K (x⁻¹).1 w = 1 := by
      change (adeleFst K x.1 * adeleFst K (x⁻¹).1) w = (1 : K∞) w
      rw [← map_mul, hinv, map_one]
    exact left_ne_zero_of_mul_eq_one hmul
  · have hfin := finSupport_adeleSnd K x
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp)]
    refine Finset.prod_pos fun v _ => norm_pos_iff.mpr ?_
    have hu : IsUnit (adeleSnd K x.1) := (adeleSnd K).isUnit_map x.isUnit
    rw [FiniteAdeleRing.isUnit_iff] at hu
    exact hu.1 v

private lemma continuous_adeleFst (K : Type*) [Field K] [NumberField K] :
    Continuous (adeleFst K) :=
  continuous_fst

private lemma continuous_adeleSnd (K : Type*) [Field K] [NumberField K] :
    Continuous (adeleSnd K) :=
  continuous_snd

private lemma ideleNorm_continuous (K : Type*) [Field K] [NumberField K] :
    Continuous (ideleNorm K) := by
  have hinf : Continuous fun x : 𝔸[K]ˣ => ‖adeleFst K x.1‖ := by
    simp_rw [InfiniteAdeleRing.norm_def]
    refine continuous_finsetProd _ fun w _ => ?_
    have hproj : Continuous fun x : 𝔸[K]ˣ => adeleFst K x.1 w :=
      (continuous_apply w).comp ((continuous_adeleFst K).comp Units.continuous_val)
    exact hproj.norm.pow _
  have hfin : Continuous fun x : 𝔸[K]ˣ =>
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(adeleSnd K x.1 v : v.adicCompletion K)‖ := by
    rw [continuous_iff_continuousAt]
    intro a
    let S : Set (HeightOneSpectrum (𝓞 K)) := {v | Valued.v (adeleSnd K a.1 v) ≠ 1}
    have hS : S.Finite := by
      let au : 𝔸ᶠ[K]ˣ := Units.map (adeleSnd K) a
      have h := FiniteAdeleRing.unitsEquiv_finite_valued_eq_one au
      rwa [Filter.eventually_cofinite] at h
    have hU₀ : IsOpen {f : 𝔸ᶠ[K] | ∀ v, v ∉ S → f v ∈ v.adicCompletionIntegers K} :=
      RestrictedProduct.isOpen_forall_imp_mem (fun v => Valued.isOpen_valuationSubring _)
    have heval : ∀ v : HeightOneSpectrum (𝓞 K), Continuous fun f : 𝔸ᶠ[K] => f v := by
      intro v
      change Continuous fun f : Πʳ w : HeightOneSpectrum (𝓞 K),
          [w.adicCompletion K, w.adicCompletionIntegers K] => f v
      rw [RestrictedProduct.continuous_dom]
      intro T _
      exact (RestrictedProduct.continuous_rng_of_principal_iff_forall.mp continuous_id) v
    have hcont_snd_val : Continuous fun b : 𝔸[K]ˣ => adeleSnd K b.1 :=
      (continuous_adeleSnd K).comp Units.continuous_val
    have hcont_snd_inv : Continuous fun b : 𝔸[K]ˣ => adeleSnd K (b⁻¹).1 :=
      (continuous_adeleSnd K).comp (Units.continuous_val.comp continuous_inv)
    let N₁ : Set 𝔸[K]ˣ := (fun b : 𝔸[K]ˣ => adeleSnd K b.1) ⁻¹'
      {f : 𝔸ᶠ[K] | ∀ v, v ∉ S → f v ∈ v.adicCompletionIntegers K}
    let N₂ : Set 𝔸[K]ˣ := (fun b : 𝔸[K]ˣ => adeleSnd K (b⁻¹).1) ⁻¹'
      {f : 𝔸ᶠ[K] | ∀ v, v ∉ S → f v ∈ v.adicCompletionIntegers K}
    let N₃ : Set 𝔸[K]ˣ := ⋂ v ∈ S, {b : 𝔸[K]ˣ |
      ‖adeleSnd K b.1 v - adeleSnd K a.1 v‖ < ‖adeleSnd K a.1 v‖}
    let N : Set 𝔸[K]ˣ := N₁ ∩ (N₂ ∩ N₃)
    have hN₃_open : IsOpen N₃ := hS.isOpen_biInter fun v _ =>
      isOpen_lt
        ((((heval v).comp hcont_snd_val).sub continuous_const).norm)
        (continuous_const : Continuous fun _ : 𝔸[K]ˣ => ‖adeleSnd K a.1 v‖)
    have hN_open : IsOpen N :=
      (hU₀.preimage hcont_snd_val).inter ((hU₀.preimage hcont_snd_inv).inter hN₃_open)
    have ha_mem : a ∈ N := by
      refine ⟨fun v hv => ?_, fun v hv => ?_, Set.mem_iInter₂.mpr fun v _ => ?_⟩
      · have h1 : Valued.v (adeleSnd K a.1 v) = 1 := not_not.mp hv
        change Valued.v (adeleSnd K a.1 v) ≤ 1
        exact h1.le
      · have h1 : Valued.v (adeleSnd K a.1 v) = 1 := not_not.mp hv
        change Valued.v (adeleSnd K (a⁻¹).1 v) ≤ 1
        have hinv : a.1 * (a⁻¹).1 = 1 := Units.mul_inv a
        have hmul : adeleSnd K a.1 v * adeleSnd K (a⁻¹).1 v = 1 := by
          change (adeleSnd K a.1 * adeleSnd K (a⁻¹).1) v = (1 : 𝔸ᶠ[K]) v
          rw [← map_mul, hinv, map_one]
        rw [← inv_eq_of_mul_eq_one_right hmul, map_inv₀, h1, inv_one]
      · simp only [Set.mem_ofPred_eq, sub_self, norm_zero, norm_pos_iff]
        have hu : IsUnit (adeleSnd K a.1) := (adeleSnd K).isUnit_map a.isUnit
        rw [FiniteAdeleRing.isUnit_iff] at hu
        exact hu.1 v
    have hN_nhds : N ∈ nhds a := hN_open.mem_nhds ha_mem
    have hconst : ∀ b ∈ N,
        (∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(adeleSnd K b.1 v : v.adicCompletion K)‖) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(adeleSnd K a.1 v : v.adicCompletion K)‖ := by
      intro b hb
      refine finprod_congr fun v => ?_
      by_cases hv : v ∈ S
      · have hlt : ‖adeleSnd K b.1 v - adeleSnd K a.1 v‖ < ‖adeleSnd K a.1 v‖ :=
          Set.mem_iInter₂.mp hb.2.2 v hv
        rw [NumberField.FinitePlace.norm_def, NumberField.FinitePlace.norm_def] at hlt ⊢
        set xb := adeleSnd K b.1 v
        set xa := adeleSnd K a.1 v
        have hlt_v : Valued.v (xb - xa) < Valued.v xa :=
          (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).lt_iff_lt.mp
            (NNReal.coe_lt_coe.mp hlt)
        have h1 : Valued.v xb ≤ Valued.v xa := by
          calc Valued.v xb = Valued.v ((xb - xa) + xa) := by ring_nf
            _ ≤ max (Valued.v (xb - xa)) (Valued.v xa) := Valuation.map_add _ _ _
            _ = Valued.v xa := max_eq_right hlt_v.le
        have h2 : Valued.v xa ≤ Valued.v xb := by
          by_contra! hlt_rev
          have hbad : Valued.v xa < Valued.v xa := by
            calc Valued.v xa = Valued.v (xb + -(xb - xa)) := by ring_nf
              _ ≤ max (Valued.v xb) (Valued.v (-(xb - xa))) := Valuation.map_add _ _ _
              _ = max (Valued.v xb) (Valued.v (xb - xa)) := by rw [Valuation.map_neg]
              _ < Valued.v xa := max_lt hlt_rev hlt_v
          exact lt_irrefl _ hbad
        rw [le_antisymm h1 h2]
      · have hb1 : Valued.v (adeleSnd K b.1 v) ≤ 1 := hb.1 v hv
        have hb2 : Valued.v (adeleSnd K (b⁻¹).1 v) ≤ 1 := hb.2.1 v hv
        have hinv : b.1 * (b⁻¹).1 = 1 := Units.mul_inv b
        have hmul : adeleSnd K b.1 v * adeleSnd K (b⁻¹).1 v = 1 := by
          change (adeleSnd K b.1 * adeleSnd K (b⁻¹).1) v = (1 : 𝔸ᶠ[K]) v
          rw [← map_mul, hinv, map_one]
        have hvb : Valued.v (adeleSnd K b.1 v) = 1 := by
          rw [← inv_eq_of_mul_eq_one_right hmul, map_inv₀] at hb2
          have h0 : Valued.v (adeleSnd K b.1 v) ≠ 0 := by
            have hu : IsUnit (adeleSnd K b.1) := (adeleSnd K).isUnit_map b.isUnit
            rw [FiniteAdeleRing.isUnit_iff] at hu
            simp [hu.1 v]
          exact le_antisymm hb1 ((inv_le_one₀ (zero_lt_iff.mpr h0)).mp hb2)
        have hva : Valued.v (adeleSnd K a.1 v) = 1 := not_not.mp hv
        rw [NumberField.FinitePlace.norm_def, NumberField.FinitePlace.norm_def]
        change (WithZeroMulInt.toNNReal _ (Valued.v (adeleSnd K b.1 v)) : ℝ) =
          (WithZeroMulInt.toNNReal _ (Valued.v (adeleSnd K a.1 v)) : ℝ)
        rw [hvb, hva]
    exact ContinuousAt.congr
      (continuousAt_const : ContinuousAt
        (fun _ : 𝔸[K]ˣ => ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          ‖(adeleSnd K a.1 v : v.adicCompletion K)‖) a)
      (Filter.eventually_of_mem hN_nhds fun b hb => (hconst b hb).symm)
  exact hinf.mul hfin

private lemma localUnitsMap_ratLocalUnit (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (pIdeal p)] :
    ((localUnitsMap p v (ratLocalUnit p) : (v.adicCompletion K)ˣ) : v.adicCompletion K) =
      ((p : K) : v.adicCompletion K) := by
  change localRingHom p v ((p : ℕ) : (pSpec p).adicCompletion ℚ) = ((p : K) : v.adicCompletion K)
  rw [map_natCast]
  apply HeightOneSpectrum.adicCompletion.ext
  rw [HeightOneSpectrum.adicCompletion.coe_toCompletion]
  change (p : (v.valuation K).Completion) =
    UniformSpace.Completion.coeRingHom (WithVal.toVal (v.valuation K) (p : K))
  rw [WithVal.toVal_natCast, ← map_natCast UniformSpace.Completion.coeRingHom p]

open scoped Classical in
private lemma ideleConj_localIdele_rat (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [hv : v.asIdeal.LiesOver (pIdeal p)] (hv_conj : conjHeightOne K v = v)
    (u : (v.adicCompletion K)ˣ) (hu : (u : v.adicCompletion K) = ((p : K) : v.adicCompletion K)) :
    ideleConj K (localIdele K v u) = localIdele K v u := by
  apply Units.ext
  apply Prod.ext
  · change (fun w : InfinitePlace K => infPlaceConj K w (1 : w.Completion)) =
      (fun w : InfinitePlace K => (1 : w.Completion))
    funext w
    exact map_one _
  · apply RestrictedProduct.ext
    intro w
    change (finAdeleConj K (adeleSnd K (localIdele K v u).1)) w =
      adeleSnd K (localIdele K v u).1 w
    have hconj_app : (finAdeleConj K (adeleSnd K (localIdele K v u).1)) w =
        adicConj K w (adeleSnd K (localIdele K v u).1 (conjHeightOne K w)) := by
      dsimp [finAdeleConj, RestrictedProduct.mapAlongRingHom]
      rfl
    rw [hconj_app]
    have hlocal : ∀ z : HeightOneSpectrum (𝓞 K),
        adeleSnd K (localIdele K v u).1 z = if h : z = v then h ▸ u.1 else 1 := fun z => rfl
    rw [hlocal (conjHeightOne K w), hlocal w]
    have h_eq : ∀ z : HeightOneSpectrum (𝓞 K), ∀ hz : z = v,
        (if h : z = v then h ▸ u.1 else 1) = ((p : K) : z.adicCompletion K) := by
      rintro z rfl
      rw [dif_pos rfl]
      exact hu
    by_cases hw : w = v
    · have hw_conj : conjHeightOne K w = v := by rw [hw, hv_conj]
      rw [h_eq (conjHeightOne K w) hw_conj, h_eq w hw]
      have hnat : (((p : K) : (conjHeightOne K w).adicCompletion K)) =
          ((p : ℕ) : (conjHeightOne K w).adicCompletion K) := by
        apply HeightOneSpectrum.adicCompletion.ext
        rw [HeightOneSpectrum.adicCompletion.coe_toCompletion]
        change UniformSpace.Completion.coeRingHom
            (WithVal.toVal ((conjHeightOne K w).valuation K) (p : K)) =
          ((p : ℕ) : ((conjHeightOne K w).valuation K).Completion)
        rw [WithVal.toVal_natCast, ← map_natCast UniformSpace.Completion.coeRingHom p]
      have hnat' : (((p : K) : w.adicCompletion K)) = ((p : ℕ) : w.adicCompletion K) := by
        apply HeightOneSpectrum.adicCompletion.ext
        rw [HeightOneSpectrum.adicCompletion.coe_toCompletion]
        change UniformSpace.Completion.coeRingHom (WithVal.toVal (w.valuation K) (p : K)) =
          ((p : ℕ) : (w.valuation K).Completion)
        rw [WithVal.toVal_natCast, ← map_natCast UniformSpace.Completion.coeRingHom p]
      rw [hnat, map_natCast, ← hnat']
    · have hne : conjHeightOne K w ≠ v := by
        intro h
        apply hw
        rw [← hv_conj] at h
        exact (conjHeightOne K).injective h
      rw [dif_neg hne, dif_neg hw, map_one]

open scoped Classical in
private lemma unique_prime_over_of_deg_two (K : Type*) [Field K] [NumberField K]
    (hrank : Module.finrank ℚ K = 2) (p : ℕ) [hp : Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [hv : v.asIdeal.LiesOver (pIdeal p)]
    (hef : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2)
    (w : HeightOneSpectrum (𝓞 K)) [hw : w.asIdeal.LiesOver (pIdeal p)] :
    w = v := by
  have : (pIdeal p).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have : (pIdeal p).IsPrime := inferInstance
  have : Fintype ((pIdeal p).primesOver (𝓞 K)) :=
    (IsDedekindDomain.primesOver_finite (pIdeal p) (𝓞 K)).fintype
  have hrankO : Module.finrank ℤ (𝓞 K) = 2 := by
    rw [NumberField.RingOfIntegers.rank, hrank]
  have hsum : ∑ q : (pIdeal p).primesOver (𝓞 K),
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ = 2 := by
    rw [← hrankO]
    exact Ideal.sum_ramification_inertia_eq_finrank (pIdeal p) (𝓞 K)
  by_contra hne
  have hne_ideal : w.asIdeal ≠ v.asIdeal := fun h => hne (HeightOneSpectrum.ext h)
  let qv : (pIdeal p).primesOver (𝓞 K) := ⟨v.asIdeal, v.isPrime, hv⟩
  let qw : (pIdeal p).primesOver (𝓞 K) := ⟨w.asIdeal, w.isPrime, hw⟩
  have hqv_qw : qw ≠ qv := fun h => hne_ideal (congrArg Subtype.val h)
  have h1 := Finset.add_sum_erase Finset.univ
    (fun q : (pIdeal p).primesOver (𝓞 K) => q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ)
    (Finset.mem_univ qv)
  have hqw_mem : qw ∈ Finset.univ.erase qv := Finset.mem_erase.mpr ⟨hqv_qw, Finset.mem_univ qw⟩
  have h2 := Finset.add_sum_erase (Finset.univ.erase qv)
    (fun q : (pIdeal p).primesOver (𝓞 K) => q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) hqw_mem
  have : w.asIdeal.IsPrime := w.isPrime
  have hpos_e : 0 < w.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos w.asIdeal ℤ
  have hpos_f : 0 < w.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos w.asIdeal ℤ
  have hpos_w : 1 ≤ w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ :=
    Nat.mul_pos hpos_e hpos_f
  have hqv_val : qv.1.ramificationIdx ℤ * qv.1.inertiaDeg ℤ = 2 := hef
  have hqw_val : 1 ≤ qw.1.ramificationIdx ℤ * qw.1.inertiaDeg ℤ := hpos_w
  rw [← h2, hqv_val] at h1
  rw [hsum] at h1
  omega

private lemma norm_local_p_eq (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [hv : v.asIdeal.LiesOver (pIdeal p)]
    (hef : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2) :
    ‖((p : K) : v.adicCompletion K)‖ = (p : ℝ) ^ (-2 : ℤ) := by
  let e := v.asIdeal.ramificationIdx ℤ
  let f := v.asIdeal.inertiaDeg ℤ
  have hp_map_ne : (pIdeal p).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    apply Ideal.map_ne_bot_of_ne_bot
    simp [pIdeal, hp.out.ne_zero]
  have : v.asIdeal.IsPrime := v.isPrime
  have he_mult : e = multiplicity v.asIdeal ((pIdeal p).map (algebraMap ℤ (𝓞 K))) :=
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (pIdeal p) v.asIdeal hp_map_ne
  have hmap_span : (pIdeal p).map (algebraMap ℤ (𝓞 K)) =
      Ideal.span {algebraMap ℤ (𝓞 K) (p : ℤ)} := by
    simp [pIdeal, Ideal.map_span]
  have hp_int_ne : algebraMap ℤ (𝓞 K) (p : ℤ) ≠ 0 := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    rw [map_natCast]
    exact NeZero.natCast_ne p (𝓞 K)
  have hp_cast : (p : K) = ((algebraMap ℤ (𝓞 K) (p : ℤ) : 𝓞 K) : K) := by
    simp
  have hval_p : v.valuation K (p : K) = WithZero.exp (-(e : ℤ)) := by
    rw [hp_cast, HeightOneSpectrum.valuation_of_algebraMap,
      v.intValuation_eq_exp_neg_multiplicity hp_int_ne, ← hmap_span, ← he_mult]
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hv
  have hf_abs : Ideal.absNorm v.asIdeal = p ^ f :=
    (Ideal.pow_inertiaDeg p v.asIdeal).symm
  rw [NumberField.FinitePlace.norm_def, HeightOneSpectrum.adicCompletion.valued_coe,
    hval_p, WithZero.exp_eq_coe_ofAdd,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
  have hunz : (WithZero.unzero (WithZero.coe_ne_zero (a := Multiplicative.ofAdd (-(e : ℤ))))).toAdd =
      -(e : ℤ) := by
    rw [WithZero.unzero_coe]; rfl
  rw [hunz, NNReal.coe_zpow, NNReal.coe_natCast, hf_abs, Nat.cast_pow,
    ← zpow_natCast (p : ℝ) f, ← zpow_mul]
  have hef_int : (f : ℤ) * -(e : ℤ) = (-2 : ℤ) := by
    have : (e : ℤ) * (f : ℤ) = 2 := by exact_mod_cast hef
    linarith
  rw [hef_int]

open scoped Classical in
private lemma ideleNorm_localIdele (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (u : (v.adicCompletion K)ˣ) :
    ideleNorm K (localIdele K v u) = ‖(u : v.adicCompletion K)‖ := by
  simp only [ideleNorm, MonoidHom.coe_mk, OneHom.coe_mk]
  have hinf : ‖adeleFst K (localIdele K v u).1‖ = 1 := by
    rw [InfiniteAdeleRing.norm_def]
    refine Finset.prod_eq_one fun w _ => ?_
    change ‖(1 : w.Completion)‖ ^ w.mult = 1
    simp
  have hfin : (∏ᶠ w : HeightOneSpectrum (𝓞 K),
      ‖(adeleSnd K (localIdele K v u).1 w : w.adicCompletion K)‖) = ‖(u : v.adicCompletion K)‖ := by
    rw [finprod_eq_single _ v]
    · change ‖(if h : v = v then h ▸ u.1 else 1)‖ = ‖u.1‖
      simp
    · intro w hw
      change ‖(if h : w = v then h ▸ u.1 else 1)‖ = 1
      rw [dif_neg hw, norm_one]
  rw [hinf, one_mul, hfin]

private lemma universal_obstruction :
    ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
      Module.finrank ℚ K = 2 →
      ∀ (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (pIdeal p)],
        v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2 →
        ∀ (χ : 𝔸[K]ˣ →* ℂˣ), IsGloballySelfDual K χ →
          ((localComp K χ v (localUnitsMap p v (ratLocalUnit p)) : ℂˣ) : ℂ) ^ 2 =
            (p : ℂ) ^ (-2 : ℤ) ∧
          ¬ RestrictsToQuadraticChar p v (localComp K χ v) := by
  intro K _ _ _ hrank p hp v hv hef χ hsd
  have hconj_over : (conjHeightOne K v).asIdeal.LiesOver (pIdeal p) := by
    rw [Ideal.liesOver_iff]
    ext z
    simp only [Ideal.mem_comap, conjHeightOne, HeightOneSpectrum.equivOfRingEquiv_apply]
    have hz : (conjIntEquiv K).symm (algebraMap ℤ (𝓞 K) z) = algebraMap ℤ (𝓞 K) z := by
      rw [conjIntEquiv_symm_eq]
      exact conjIntEquiv_intCast K z
    change z ∈ pIdeal p ↔ (conjIntEquiv K).symm (algebraMap ℤ (𝓞 K) z) ∈ v.asIdeal
    rw [hz]
    have hover : pIdeal p = v.asIdeal.comap (algebraMap ℤ (𝓞 K)) := hv.over
    rw [hover, Ideal.mem_comap]
  have hv_conj : conjHeightOne K v = v :=
    unique_prime_over_of_deg_two K hrank p v hef (conjHeightOne K v)
  let u := localUnitsMap p v (ratLocalUnit p)
  have hu : (u : v.adicCompletion K) = ((p : K) : v.adicCompletion K) :=
    localUnitsMap_ratLocalUnit K p v
  have hconj_x : ideleConj K (localIdele K v u) = localIdele K v u :=
    ideleConj_localIdele_rat K p v hv_conj u hu
  have hsq : ((localComp K χ v u : ℂˣ) : ℂ) ^ 2 = (ideleNorm K (localIdele K v u) : ℂ) := by
    have h1 := hsd (localIdele K v u)
    rw [hconj_x, ← sq, map_pow, Units.val_pow_eq_pow_val] at h1
    exact h1
  have hnorm : ideleNorm K (localIdele K v u) = (p : ℝ) ^ (-2 : ℤ) := by
    rw [ideleNorm_localIdele, hu, norm_local_p_eq K p v hef]
  have hval_sq : ((localComp K χ v u : ℂˣ) : ℂ) ^ 2 = (p : ℂ) ^ (-2 : ℤ) := by
    rw [hsq, hnorm]
    push_cast
    rfl
  refine ⟨hval_sq, ?_⟩
  rintro ⟨η, hη_pm, hη_eq⟩
  have h_eq := hη_eq (ratLocalUnit p)
  have h_pm := hη_pm (ratLocalUnit p)
  have h_one : ((localComp K χ v u : ℂˣ) : ℂ) ^ 2 = 1 := by
    change ((localComp K χ v (localUnitsMap p v (ratLocalUnit p)) : ℂˣ) : ℂ) ^ 2 = 1
    rw [h_eq]
    rcases h_pm with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  rw [hval_sq] at h_one
  have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have h_re : ((p : ℂ) ^ (-2 : ℤ)).re = 1 := by rw [h_one]; simp
  have h_re_lt : ((p : ℂ) ^ (-2 : ℤ)).re < 1 := by
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hpow : ((p : ℂ) ^ (-2 : ℤ)) = (((p : ℝ) ^ (-2 : ℤ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hpow, Complex.ofReal_re, zpow_neg, zpow_two, inv_lt_one₀ (by positivity)]
    nlinarith
  linarith

theorem solution_main : type_of% @OMA.S_mo_358386.main := by
  refine ⟨?_, universal_obstruction⟩
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    @CyclotomicField.isCyclotomicExtension 4 _ ℚ _ ⟨by norm_num⟩
  have : IsCMField (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) ⟨4, Set.mem_singleton 4, by norm_num⟩
  have hrankG : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by norm_num))]
    decide
  have h4 : (2 ^ (1 + 1) : ℕ) = 4 := by norm_num
  have : IsCyclotomicExtension {2 ^ (1 + 1)} ℚ (CyclotomicField 4 ℚ) := by
    rw [h4]; infer_instance
  let hζ := IsCyclotomicExtension.zeta_spec (2 ^ (1 + 1)) ℚ (CyclotomicField 4 ℚ)
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP_prime := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one 2 1 hζ
  have hP_ne_bot := IsCyclotomicExtension.Rat.span_zeta_sub_one_ne_bot 2 1 hζ
  have hP_over := IsCyclotomicExtension.Rat.liesOver_span_zeta_sub_one 2 1 hζ
  let v : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ)) :=
    ⟨Ideal.span {hζ.toInteger - 1}, hP_prime, hP_ne_bot⟩
  have hv_over : v.asIdeal.LiesOver (pIdeal 2) := hP_over
  have he : v.asIdeal.ramificationIdx ℤ = 2 := by
    change (Ideal.span {hζ.toInteger - 1}).ramificationIdx ℤ = 2
    simpa using IsCyclotomicExtension.Rat.ramificationIdx_span_zeta_sub_one 2 1 hζ
  have hf : v.asIdeal.inertiaDeg ℤ = 1 :=
    IsCyclotomicExtension.Rat.inertiaDeg_span_zeta_sub_one 2 1 hζ
  have hef : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2 := by rw [he, hf]
  let χ : 𝔸[CyclotomicField 4 ℚ]ˣ →* ℂˣ :=
    { toFun := fun x => Units.mk0 ((Real.sqrt (ideleNorm (CyclotomicField 4 ℚ) x) : ℝ) : ℂ) (by
        have hpos := ideleNorm_pos (CyclotomicField 4 ℚ) x
        have hsqrt : 0 < Real.sqrt (ideleNorm (CyclotomicField 4 ℚ) x) := Real.sqrt_pos.mpr hpos
        exact Complex.ofReal_ne_zero.mpr hsqrt.ne')
      map_one' := by
        ext; simp [map_one]
      map_mul' := fun x y => by
        ext
        simp only [Units.val_mk0, Units.val_mul, map_mul,
          Real.sqrt_mul (ideleNorm_pos (CyclotomicField 4 ℚ) x).le, Complex.ofReal_mul] }
  have hχ_cont : Continuous χ := by
    rw [Units.isInducing_embedProduct.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · change Continuous fun x => ((Real.sqrt (ideleNorm (CyclotomicField 4 ℚ) x) : ℝ) : ℂ)
      exact Complex.continuous_ofReal.comp ((ideleNorm_continuous (CyclotomicField 4 ℚ)).sqrt)
    · change Continuous fun x => MulOpposite.op (((Real.sqrt (ideleNorm (CyclotomicField 4 ℚ) x) : ℝ) : ℂ)⁻¹)
      refine MulOpposite.continuous_op.comp ?_
      exact (Complex.continuous_ofReal.comp ((ideleNorm_continuous (CyclotomicField 4 ℚ)).sqrt)).inv₀
        fun x => by
          have hsqrt : 0 < Real.sqrt (ideleNorm (CyclotomicField 4 ℚ) x) :=
            Real.sqrt_pos.mpr (ideleNorm_pos (CyclotomicField 4 ℚ) x)
          exact Complex.ofReal_ne_zero.mpr hsqrt.ne'
  have hχ_prin : ∀ a : (CyclotomicField 4 ℚ)ˣ, χ (principalIdele (CyclotomicField 4 ℚ) a) = 1 :=
    fun a => by
      ext
      change ((Real.sqrt (ideleNorm (CyclotomicField 4 ℚ)
        (principalIdele (CyclotomicField 4 ℚ) a)) : ℝ) : ℂ) = 1
      rw [ideleNorm_principal]
      simp
  have hχ_sd : IsGloballySelfDual (CyclotomicField 4 ℚ) χ := fun x => by
    change ((Real.sqrt (ideleNorm (CyclotomicField 4 ℚ)
      (x * ideleConj (CyclotomicField 4 ℚ) x)) : ℝ) : ℂ) =
      (ideleNorm (CyclotomicField 4 ℚ) x : ℂ)
    rw [map_mul, ideleNorm_ideleConj,
      Real.sqrt_mul_self (ideleNorm_pos (CyclotomicField 4 ℚ) x).le]
  let u := localUnitsMap 2 v (ratLocalUnit 2)
  have hu : (u : v.adicCompletion (CyclotomicField 4 ℚ)) =
      (((2 : ℕ) : CyclotomicField 4 ℚ) : v.adicCompletion (CyclotomicField 4 ℚ)) := by
    simpa using localUnitsMap_ratLocalUnit (CyclotomicField 4 ℚ) 2 v
  have hval_half : ((localComp (CyclotomicField 4 ℚ) χ v u : ℂˣ) : ℂ) = (1 / 2 : ℂ) := by
    change ((Real.sqrt (ideleNorm (CyclotomicField 4 ℚ)
      (localIdele (CyclotomicField 4 ℚ) v u)) : ℝ) : ℂ) = (1 / 2 : ℂ)
    rw [ideleNorm_localIdele, hu, norm_local_p_eq (CyclotomicField 4 ℚ) 2 v hef]
    have hsqrt : Real.sqrt (((2 : ℕ) : ℝ) ^ (-2 : ℤ)) = 1 / 2 := by
      have : (((2 : ℕ) : ℝ) ^ (-2 : ℤ)) = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    norm_num
  have hnot : ¬ RestrictsToQuadraticChar 2 v (localComp (CyclotomicField 4 ℚ) χ v) :=
    (universal_obstruction (CyclotomicField 4 ℚ) hrankG 2 v hef χ hχ_sd).2
  exact ⟨v, hv_over, χ, hχ_cont, hχ_prin, hχ_sd, hval_half, hnot⟩

end

end OMA.P_mo_358386

theorem OMA.solution : type_of% @OMA.S_mo_358386.main :=
  OMA.P_mo_358386.solution_main
