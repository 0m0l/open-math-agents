import OMAStatements.S_mo_75529

namespace OMA_mo_75529

open scoped TensorProduct
open OMA.S_mo_75529

/-! ### Step 1: `A = Localization.AtPrime p.asIdeal` is Artinian local -/

private lemma localization_at_minimalPrime_krullDimLE_zero {T : Type*} [CommRing T]
    (p : PrimeSpectrum T) (hp : p.asIdeal ∈ minimalPrimes T) :
    Ring.KrullDimLE 0 (Localization.AtPrime p.asIdeal) := by
  rw [Ring.krullDimLE_zero_iff]
  intro P hP
  let A := Localization.AtPrime p.asIdeal
  have hle_max : P ≤ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal hP.ne_top
  have hcomap_prime : (P.comap (algebraMap T A)).IsPrime := hP.comap _
  have hcomap_le : P.comap (algebraMap T A) ≤ p.asIdeal := by
    intro t ht
    by_contra hnot
    have hunit : IsUnit (algebraMap T A t) :=
      IsLocalization.map_units A (⟨t, hnot⟩ : p.asIdeal.primeCompl)
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P ht hunit)
  have hcomap_eq : P.comap (algebraMap T A) = p.asIdeal :=
    le_antisymm hcomap_le (hp.2 ⟨hcomap_prime, bot_le⟩ hcomap_le)
  have hP_eq : P = IsLocalRing.maximalIdeal A := by
    refine le_antisymm hle_max ?_
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal A, Ideal.map_le_iff_le_comap,
      hcomap_eq]
  rw [hP_eq]
  exact IsLocalRing.maximalIdeal.isMaximal A

private lemma localization_at_minimalPrime_isArtinianRing {T : Type*} [CommRing T]
    [IsNoetherianRing T] (p : PrimeSpectrum T) (hp : p.asIdeal ∈ minimalPrimes T) :
    IsArtinianRing (Localization.AtPrime p.asIdeal) := by
  have : IsNoetherianRing (Localization.AtPrime p.asIdeal) :=
    IsLocalization.isNoetherianRing p.asIdeal.primeCompl _ inferInstance
  have : Ring.KrullDimLE 0 (Localization.AtPrime p.asIdeal) :=
    localization_at_minimalPrime_krullDimLE_zero p hp
  exact isArtinianRing_iff_krullDimLE_zero.mpr this

/-! ### Step 2: Existence of `e : FractionRing R →ₐ[R] A` -/

private lemma algebraMap_notMem_minimalPrime {R T : Type*} [CommRing R] [IsDomain R]
    [CommRing T] [IsNoetherianRing T] [Algebra R T] [Module.Flat R T]
    (p : PrimeSpectrum T) (hp : p.asIdeal ∈ minimalPrimes T)
    {r : R} (hr : r ≠ 0) :
    algebraMap R T r ∉ p.asIdeal := by
  intro hmem
  let A := Localization.AtPrime p.asIdeal
  have hArt : IsArtinianRing A := localization_at_minimalPrime_isArtinianRing p hp
  have hmem_max : algebraMap T A (algebraMap R T r) ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal A]
    exact Ideal.mem_map_of_mem _ hmem
  have hnil : IsNilpotent (algebraMap T A (algebraMap R T r)) := by
    have hrad : IsLocalRing.maximalIdeal A = nilradical A := by
      apply le_antisymm
      · rw [PrimeSpectrum.nilradical_eq_iInf]
        refine le_iInf (fun Q => ?_)
        have hQmax : Q.asIdeal.IsMaximal :=
          (Ring.krullDimLE_zero_iff.mp (localization_at_minimalPrime_krullDimLE_zero p hp))
            Q.asIdeal Q.isPrime
        rw [IsLocalRing.eq_maximalIdeal hQmax]
      · rw [PrimeSpectrum.nilradical_eq_iInf]
        exact iInf_le (fun Q : PrimeSpectrum A => Q.asIdeal)
          ⟨IsLocalRing.maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩
    rwa [hrad] at hmem_max
  obtain ⟨k, hk⟩ := hnil
  rw [← map_pow] at hk
  obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl A _).mp hk
  have hmul_inj : Function.Injective (fun t : T => algebraMap R T r * t) := by
    let f : R →ₗ[R] R := LinearMap.mulLeft R r
    have hf_inj : Function.Injective f := fun x y hxy => mul_left_cancel₀ hr hxy
    have hT_inj : Function.Injective (f.lTensor T) :=
      Module.Flat.lTensor_preserves_injective_linearMap f hf_inj
    intro t₁ t₂ ht
    dsimp only at ht
    have h1 : f.lTensor T (t₁ ⊗ₜ[R] 1) = f.lTensor T (t₂ ⊗ₜ[R] 1) := by
      simp only [LinearMap.lTensor_tmul, f, LinearMap.mulLeft_apply, mul_one]
      have hsmul : ∀ t : T, t ⊗ₜ[R] r = (algebraMap R T r * t) ⊗ₜ[R] (1 : R) := fun t => by
        rw [← Algebra.smul_def, TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      rw [hsmul t₁, hsmul t₂, ht]
    have h2 := hT_inj h1
    have h3 := congr_arg (TensorProduct.rid R T) h2
    simpa using h3
  have hs_zero : s = 0 := by
    clear hmem hmem_max hk hArt
    induction k generalizing s with
    | zero =>
      simpa using hs0
    | succ k ih =>
      have hstep : algebraMap R T r * (s * algebraMap R T r ^ k) = 0 := by
        calc algebraMap R T r * (s * algebraMap R T r ^ k)
            = s * algebraMap R T r ^ (k + 1) := by rw [pow_succ]; ring
          _ = 0 := hs0
      have h0 : s * algebraMap R T r ^ k = 0 := hmul_inj (by simpa using hstep)
      exact ih s hs h0
  exact hs (hs_zero ▸ p.asIdeal.zero_mem)

private noncomputable def liftFractionRing {R T : Type*} [CommRing R] [IsDomain R]
    [CommRing T] [IsNoetherianRing T] [Algebra R T] [Module.Flat R T]
    (p : PrimeSpectrum T) (hp : p.asIdeal ∈ minimalPrimes T) :
    FractionRing R →ₐ[R] Localization.AtPrime p.asIdeal :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors R) (f := Algebra.ofId R (Localization.AtPrime p.asIdeal))
    (fun ⟨r, hr⟩ => by
      have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
      have hnot : algebraMap R T r ∉ p.asIdeal := algebraMap_notMem_minimalPrime p hp hr0
      change IsUnit (algebraMap R (Localization.AtPrime p.asIdeal) r)
      rw [IsScalarTower.algebraMap_apply R T (Localization.AtPrime p.asIdeal)]
      exact IsLocalization.map_units (Localization.AtPrime p.asIdeal)
        (⟨algebraMap R T r, hnot⟩ : p.asIdeal.primeCompl))

/-! ### Step 3: Artinian commutative ring decomposition into localizations at primes -/

private noncomputable def artinianEquivPiLocalization {A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [IsArtinianRing B] :
    B ≃ₗ[A] (∀ q : PrimeSpectrum B, Localization.AtPrime q.asIdeal) := by
  classical
  haveI : Fintype (PrimeSpectrum B) := Fintype.ofFinite (PrimeSpectrum B)
  let N : ℕ := Classical.choose (IsArtinianRing.isNilpotent_nilradical (R := B))
  have hN : (nilradical B) ^ N = ⊥ :=
    Classical.choose_spec (IsArtinianRing.isNilpotent_nilradical (R := B))
  have hmax : ∀ q : PrimeSpectrum B, q.asIdeal.IsMaximal := fun q =>
    (Ring.krullDimLE_zero_iff.mp inferInstance) q.asIdeal q.isPrime
  have hcop : Pairwise (fun q₁ q₂ : PrimeSpectrum B => IsCoprime (q₁.asIdeal ^ N) (q₂.asIdeal ^ N)) := by
    intro q₁ q₂ hne
    have hne_id : q₁.asIdeal ≠ q₂.asIdeal := fun h => hne (PrimeSpectrum.ext h)
    have hcop1 : IsCoprime q₁.asIdeal q₂.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.mpr ((hmax q₁).coprime_of_ne (hmax q₂) hne_id)
    exact hcop1.pow
  have hinf_bot : (⨅ q : PrimeSpectrum B, q.asIdeal ^ N) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hprod_le : (∏ q : PrimeSpectrum B, q.asIdeal ^ N) ≤ ⊥ := by
      have h1 : (∏ q : PrimeSpectrum B, q.asIdeal ^ N) = (∏ q : PrimeSpectrum B, q.asIdeal) ^ N := by
        rw [Finset.prod_pow]
      rw [h1]
      have h2 : (∏ q : PrimeSpectrum B, q.asIdeal) ≤ nilradical B := by
        rw [PrimeSpectrum.nilradical_eq_iInf]
        refine le_iInf (fun q => ?_)
        exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ q))
      exact (Ideal.pow_right_mono h2 N).trans (by rw [hN])
    have hinf_le_prod : ∀ s : Finset (PrimeSpectrum B),
        s.inf (fun q => q.asIdeal ^ N) ≤ ∏ q ∈ s, q.asIdeal ^ N := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.inf_insert, Finset.prod_insert ha]
        have hcop_s : IsCoprime (a.asIdeal ^ N) (∏ q ∈ s, q.asIdeal ^ N) :=
          IsCoprime.prod_right (fun q hq => hcop (fun h => ha (h ▸ hq)))
        obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.mp hcop_s
        intro y hy
        rw [Submodule.mem_inf] at hy
        have hy_prod : y ∈ ∏ q ∈ s, q.asIdeal ^ N := ih hy.2
        have hy_eq : y = u * y + v * y := by
          calc y = 1 * y := (one_mul y).symm
            _ = (u + v) * y := by rw [huv]
            _ = u * y + v * y := add_mul u v y
        rw [hy_eq]
        refine Ideal.add_mem _ ?_ ?_
        · exact Ideal.mul_mem_mul hu hy_prod
        · rw [mul_comm v y]
          exact Ideal.mul_mem_mul hy.1 hv
    have h1 : x ∈ Finset.univ.inf (fun q : PrimeSpectrum B => q.asIdeal ^ N) := by
      rwa [Finset.inf_univ_eq_iInf]
    exact hprod_le (hinf_le_prod Finset.univ h1)
  let eCRT : (B ⧸ (⨅ q : PrimeSpectrum B, q.asIdeal ^ N)) ≃+*
      (∀ q : PrimeSpectrum B, B ⧸ (q.asIdeal ^ N)) :=
    Ideal.quotientInfRingEquivPiQuotient (fun q : PrimeSpectrum B => q.asIdeal ^ N) hcop
  let eBot : B ≃+* (B ⧸ (⨅ q : PrimeSpectrum B, q.asIdeal ^ N)) :=
    (RingEquiv.quotientBot B).symm.trans (Ideal.quotEquivOfEq hinf_bot.symm)
  let ePiQuot : B ≃+* (∀ q : PrimeSpectrum B, B ⧸ (q.asIdeal ^ N)) := eBot.trans eCRT
  -- For each q, B ⧸ (q^N) ≃+* Localization.AtPrime q.asIdeal
  have hker_eq : ∀ q : PrimeSpectrum B,
      RingHom.ker (algebraMap B (Localization.AtPrime q.asIdeal)) = q.asIdeal ^ N := by
    intro q
    ext x
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff q.asIdeal.primeCompl]
    constructor
    · rintro ⟨⟨s, hs⟩, hsx⟩
      have hs_cop : IsCoprime (Ideal.span {s}) (q.asIdeal ^ N) := by
        have h1 : IsCoprime (Ideal.span {s}) q.asIdeal := by
          rw [Ideal.isCoprime_iff_sup_eq]
          by_contra htop
          have heq : q.asIdeal = Ideal.span {s} ⊔ q.asIdeal := (hmax q).eq_of_le htop le_sup_right
          exact hs (heq ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self s))
        exact h1.pow_right
      obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp hs_cop
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      have hx_eq : x = (s * c) * x + b * x := by
        calc x = 1 * x := (one_mul x).symm
          _ = (s * c + b) * x := by rw [hab]
          _ = (s * c) * x + b * x := add_mul _ _ _
      rw [hx_eq]
      have h1 : (s * c) * x = 0 := by
        calc (s * c) * x = c * (s * x) := by ring
          _ = c * 0 := by rw [hsx]
          _ = 0 := mul_zero c
      rw [h1, zero_add]
      exact Ideal.mul_mem_right x _ hb
    · intro hx
      let f : ∀ q' : PrimeSpectrum B, B ⧸ (q'.asIdeal ^ N) :=
        fun q' => if q' = q then 1 else 0
      let s : B := ePiQuot.symm f
      have hs_not : s ∉ q.asIdeal := by
        intro hs_in
        have h1 : ePiQuot s q = 1 := by
          have hq : ePiQuot s q = f q := congr_fun (ePiQuot.apply_symm_apply f) q
          simpa [f] using hq
        have h2 : ePiQuot s q = Ideal.Quotient.mk (q.asIdeal ^ N) s := rfl
        rw [h2] at h1
        have hsub : (1 : B) - s ∈ q.asIdeal ^ N := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
        have hsub_q : (1 : B) - s ∈ q.asIdeal := by
          cases hNeq : N with
          | zero =>
            exfalso
            rw [hNeq, pow_zero, Ideal.one_eq_top] at hN
            exact (hmax q).ne_top (eq_top_iff.mpr (hN ▸ bot_le))
          | succ m =>
            rw [hNeq] at hsub
            exact Ideal.pow_le_self (Nat.succ_ne_zero m) hsub
        have h1_in : (1 : B) ∈ q.asIdeal := by
          have := q.asIdeal.add_mem hsub_q hs_in
          simpa using this
        exact (hmax q).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_in isUnit_one)
      refine ⟨⟨s, hs_not⟩, ?_⟩
      apply ePiQuot.injective
      rw [map_zero]
      ext q'
      change Ideal.Quotient.mk (q'.asIdeal ^ N) (s * x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      by_cases hqq' : q' = q
      · subst hqq'
        exact Ideal.mul_mem_left _ s hx
      · have hs0 : Ideal.Quotient.mk (q'.asIdeal ^ N) s = 0 := by
          have h1 : ePiQuot s q' = f q' := congr_fun (ePiQuot.apply_symm_apply f) q'
          change Ideal.Quotient.mk (q'.asIdeal ^ N) s = if q' = q then 1 else 0 at h1
          simpa [hqq'] using h1
        exact Ideal.mul_mem_right x _ (Ideal.Quotient.eq_zero_iff_mem.mp hs0)
  let eLoc : ∀ q : PrimeSpectrum B, (B ⧸ (q.asIdeal ^ N)) ≃+* Localization.AtPrime q.asIdeal :=
    fun q =>
      (Ideal.quotEquivOfEq (hker_eq q).symm).trans
        (RingHom.quotientKerEquivOfSurjective
          (IsArtinianRing.localization_surjective q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal)))
  let eFull : B ≃+* (∀ q : PrimeSpectrum B, Localization.AtPrime q.asIdeal) :=
    ePiQuot.trans (RingEquiv.piCongrRight eLoc)
  refine
    { toFun := eFull
      invFun := eFull.symm
      left_inv := eFull.left_inv
      right_inv := eFull.right_inv
      map_add' := map_add eFull
      map_smul' := fun a x => by
        simp only [RingHom.id_apply]
        ext q
        change eLoc q (Ideal.Quotient.mk (q.asIdeal ^ N) (a • x)) =
          a • eLoc q (Ideal.Quotient.mk (q.asIdeal ^ N) x)
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
        congr 1 }

/-! ### Step 4: Length scaling formula `length_A U = length_U U * length_A (ResidueField U)` -/

private lemma simpleModule_equiv_residueField {U M : Type*} [CommRing U] [IsLocalRing U]
    [AddCommGroup M] [Module U M] [IsSimpleModule U M] :
    Nonempty (M ≃ₗ[U] IsLocalRing.ResidueField U) := by
  have : Nontrivial M := IsSimpleModule.nontrivial U M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let f : U →ₗ[U] M := LinearMap.toSpanSingleton U M m
  have hf_surj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f) with hbot | htop
    · exfalso
      have hmem : m ∈ LinearMap.range f := ⟨1, by simp [f]⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hm hmem
    · exact htop
  have hker_max : Ideal.IsMaximal (LinearMap.ker f) := by
    have hquot : IsSimpleModule U (U ⧸ LinearMap.ker f) :=
      (f.quotKerEquivOfSurjective hf_surj).isSimpleModule_iff.mpr inferInstance
    exact Ideal.isMaximal_def.mpr (isSimpleModule_iff_isCoatom.mp hquot)
  have hker_eq : LinearMap.ker f = IsLocalRing.maximalIdeal U :=
    IsLocalRing.eq_maximalIdeal hker_max
  exact ⟨(f.quotKerEquivOfSurjective hf_surj).symm.trans (Submodule.quotEquivOfEq _ _ hker_eq)⟩

private lemma length_restrictScalars_eq_mul {A U : Type*} [CommRing A] [CommRing U]
    [Algebra A U] [IsLocalRing U] :
    ∀ (n : ℕ) {M : Type*} [AddCommGroup M] [Module U M] [Module A M] [IsScalarTower A U M],
      Module.length U M = (n : ℕ∞) →
      Module.length A M = (n : ℕ∞) * Module.length A (IsLocalRing.ResidueField U)
  | 0, M, _, _, _, _, hlen => by
    have hsub : Subsingleton M := by
      have h0 : Module.length U M = 0 := by simpa using hlen
      rw [Module.length_eq_zero_iff] at h0
      exact h0
    rw [Module.length_eq_zero_iff.mpr hsub]
    simp
  | n + 1, M, _, _, _, _, hlen => by
    have hne_top : Module.length U M ≠ ⊤ := by rw [hlen]; exact ENat.natCast_ne_top _
    have hfl : IsFiniteLength U M := Module.length_ne_top_iff.mp hne_top
    have : IsNoetherian U M := isFiniteLength_iff_isNoetherian_isArtinian.mp hfl |>.1
    have hnt : Nontrivial M := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have h0 : Module.length U M = 0 := Module.length_eq_zero_iff.mpr hsub
      rw [h0] at hlen
      norm_cast at hlen
    have hbot_lt_top : (⊥ : Submodule U M) < ⊤ := by
      rw [bot_lt_iff_ne_bot]
      intro htop
      obtain ⟨x, y, hxy⟩ := hnt
      have hx : x ∈ (⊥ : Submodule U M) := htop ▸ Submodule.mem_top
      have hy : y ∈ (⊥ : Submodule U M) := htop ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at hx hy
      exact hxy (hx.trans hy.symm)
    have hwf : WellFounded ((· > ·) : Submodule U M → Submodule U M → Prop) := wellFounded_gt
    obtain ⟨N, hN_lt, hN_max⟩ := hwf.has_min {N : Submodule U M | N < ⊤} ⟨⊥, hbot_lt_top⟩
    have hcoatom : IsCoatom N := ⟨hN_lt.ne, fun P hNP => by
      by_contra hP
      exact hN_max P (lt_top_iff_ne_top.mpr hP) hNP⟩
    have hsimp : IsSimpleModule U (M ⧸ N) := isSimpleModule_iff_isCoatom.mpr hcoatom
    obtain ⟨eU⟩ := simpleModule_equiv_residueField (U := U) (M := M ⧸ N)
    let eA : (M ⧸ N) ≃ₗ[A] IsLocalRing.ResidueField U := eU.restrictScalars A
    have hlen_U_add : Module.length U M = Module.length U N + Module.length U (M ⧸ N) :=
      Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N)
    have hlen_U_quot : Module.length U (M ⧸ N) = 1 := Module.length_eq_one U (M ⧸ N)
    have hlen_U_N : Module.length U N = (n : ℕ∞) := by
      rw [hlen_U_quot, hlen] at hlen_U_add
      have hcast : ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := Nat.cast_succ n
      rw [hcast] at hlen_U_add
      exact (WithTop.add_right_cancel (by simp : (1 : ℕ∞) ≠ ⊤) hlen_U_add).symm
    have hlen_A_add : Module.length A M = Module.length A N + Module.length A (M ⧸ N) := by
      let iA : N →ₗ[A] M := N.subtype.restrictScalars A
      let qA : M →ₗ[A] (M ⧸ N) := N.mkQ.restrictScalars A
      refine Module.length_eq_add_of_exact iA qA N.injective_subtype N.mkQ_surjective ?_
      rw [LinearMap.exact_iff]
      ext x
      exact LinearMap.exact_iff.mp (LinearMap.exact_subtype_mkQ N) |> fun h => by
        change x ∈ LinearMap.ker N.mkQ ↔ x ∈ LinearMap.range N.subtype
        rw [h]
    have hlen_A_N := length_restrictScalars_eq_mul (A := A) (U := U) n hlen_U_N
    have hlen_A_quot : Module.length A (M ⧸ N) = Module.length A (IsLocalRing.ResidueField U) :=
      eA.length_eq
    rw [hlen_A_add, hlen_A_N, hlen_A_quot]
    push_cast
    rw [add_mul, one_mul]

private lemma length_restrictScalars_artinian {A U : Type*} [CommRing A] [CommRing U]
    [Algebra A U] [IsLocalRing U] [IsArtinianRing U] :
    Module.length A U = Module.length U U * residueDegree A U := by
  have hne_top : Module.length U U ≠ ⊤ := Module.length_ne_top
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne_top
  rw [← hn]
  exact length_restrictScalars_eq_mul n hn.symm

private lemma length_artinian_eq_sum_localization {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [IsArtinianRing B] :
    Module.length A B =
      ∑ᶠ q : PrimeSpectrum B,
        let U := Localization.AtPrime q.asIdeal
        Module.length U U * residueDegree A U := by
  let _ : Fintype (PrimeSpectrum B) := Fintype.ofFinite (PrimeSpectrum B)
  let eB_pi : B ≃ₗ[A] (∀ q : PrimeSpectrum B, Localization.AtPrime q.asIdeal) :=
    artinianEquivPiLocalization
  rw [eB_pi.length_eq, Module.length_pi_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  exact length_restrictScalars_artinian

/-! ### Step 5: Main theorem assembly -/

private lemma main_proof
    (R S T : Type*) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [FiniteDimensional (FractionRing R) ((FractionRing R) ⊗[R] S)]
    [CommRing T] [IsNoetherianRing T] [Algebra R T] [Module.Flat R T]
    (p : PrimeSpectrum T) (hp : p.asIdeal ∈ minimalPrimes T) :
    let A := Localization.AtPrime p.asIdeal
    let B := A ⊗[R] S
    (∃ e : FractionRing R →ₐ[R] A,
      letI := e.toRingHom.toAlgebra
      Nonempty (A ⊗[T] (T ⊗[R] S) ≃ₐ[A] A ⊗[FractionRing R] ((FractionRing R) ⊗[R] S))) ∧
    (Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] S) : ℕ∞) * Module.length A A =
      ∑ᶠ q : PrimeSpectrum B,
        let U := Localization.AtPrime q.asIdeal
        Module.length U U * residueDegree A U := by
  intro A B
  let K := FractionRing R
  let e : K →ₐ[R] A := liftFractionRing p hp
  let : Algebra K A := e.toRingHom.toAlgebra
  have : IsScalarTower R K A := IsScalarTower.of_algebraMap_eq (fun r => by
    change algebraMap R A r = e (algebraMap R K r)
    exact (e.commutes r).symm)
  have e1 : A ⊗[T] (T ⊗[R] S) ≃ₐ[A] A ⊗[R] S :=
    Algebra.TensorProduct.cancelBaseChange R T A A S
  have e2 : A ⊗[K] (K ⊗[R] S) ≃ₐ[A] A ⊗[R] S :=
    Algebra.TensorProduct.cancelBaseChange R K A A S
  refine ⟨⟨e, ⟨e1.trans e2.symm⟩⟩, ?_⟩
  -- Part 2: Compare `Module.length A B` in two ways
  have hArtA : IsArtinianRing A := localization_at_minimalPrime_isArtinianRing p hp
  -- First way: `B ≃ₗ[A] (Fin d → A)` where `d = finrank K (K ⊗[R] S)`
  let d : ℕ := Module.finrank K (K ⊗[R] S)
  let bK : Module.Basis (Fin d) K (K ⊗[R] S) := Module.finBasis K (K ⊗[R] S)
  let bA : Module.Basis (Fin d) A (A ⊗[K] (K ⊗[R] S)) := bK.baseChange A
  let eB_free : B ≃ₗ[A] (Fin d → A) := e2.symm.toLinearEquiv.trans bA.equivFun
  have hlen_LHS : Module.length A B = (d : ℕ∞) * Module.length A A := by
    rw [eB_free.length_eq, Module.length_pi_of_fintype]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  -- Second way: `B` is an Artinian ring
  have hArtB_mod : IsArtinian A B := isArtinian_of_linearEquiv eB_free.symm
  have hArtB : IsArtinianRing B := isArtinian_of_tower A hArtB_mod
  rw [← hlen_LHS]
  exact length_artinian_eq_sum_localization (A := A) (B := B)

end OMA_mo_75529

theorem OMA.solution : type_of% @OMA.S_mo_75529.main :=
  OMA_mo_75529.main_proof

