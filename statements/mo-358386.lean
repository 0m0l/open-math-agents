import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.ProductFormula

/-!
# Self-dual Hecke characters and their local components

Source: https://mathoverflow.net/questions/358386

The MathOverflow post asks whether, for an imaginary quadratic number field `K`,
a global Hecke character `χ : 𝔸_Kˣ / Kˣ → ℂˣ` satisfying the author's global
self-duality condition `χ(x · x̄) = |x|_{𝔸_K}` must have every local component
`χ_v` locally self-dual, meaning `χ_v|_{ℚ_pˣ}` is the quadratic character of
`ℚ_pˣ` associated to the quadratic extension `K_v / ℚ_p`.

This is false. For every imaginary quadratic field `K`, every non-split prime
`p` (`e * f = 2`, ramified or inert) with unique place `v ∣ p`, and every
character `χ : 𝔸_Kˣ → ℂˣ` satisfying `χ(x · x̄) = |x|_{𝔸_K}`, evaluating at
the local idèle `x = ι_v(p)` yields `χ_v(p)² = χ(ι_v(p) · ι_v(p)̄) = |p|_v = p⁻² ≠ 1`,
so `χ_v|_{ℚ_pˣ}` can never be `{±1}`-valued (nor unitary). Moreover, for
`K = ℚ(i) = CyclotomicField 4 ℚ`, the continuous Hecke character
`χ(x) = |x|_{𝔸_K}^{1/2}` gives an explicit global self-dual witness whose
local component at the ramified prime `p = 2` satisfies `χ_v(2) = 1/2`.
-/

namespace OMA.S_mo_358386

open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing

noncomputable section

/-- Complex conjugation on a CM number field `K` as a ring automorphism. -/
def conjRingEquiv (K : Type*) [Field K] [NumberField K] [IsCMField K] : K ≃+* K :=
  (IsCMField.complexConj K).toRingEquiv

/-- Complex conjugation on the ring of integers `𝓞 K`. -/
def conjIntEquiv (K : Type*) [Field K] [NumberField K] [IsCMField K] : 𝓞 K ≃+* 𝓞 K :=
  NumberField.RingOfIntegers.mapRingEquiv (conjRingEquiv K)

/-- The permutation on finite places `HeightOneSpectrum (𝓞 K)` induced by complex conjugation. -/
def conjHeightOne (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 K) :=
  HeightOneSpectrum.equivOfRingEquiv (conjIntEquiv K)

/-- Complex conjugation on the completion at an infinite place `w`. -/
def infPlaceConj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (w : InfinitePlace K) : w.Completion →+* w.Completion :=
  let f : WithAbs w.1 →+* WithAbs w.1 :=
    WithAbs.map w.1 w.1 (conjRingEquiv K).toRingHom
  have hiso : Isometry f := AddMonoidHomClass.isometry_of_norm f fun x => by
    simp only [f, WithAbs.norm_eq_apply_ofAbs, WithAbs.map_apply, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, conjRingEquiv, RingEquiv.coe_mk]
    exact IsCMField.infinitePlace_complexConj K w x.ofAbs
  (InfinitePlace.Completion.equiv w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom f hiso.continuous).comp
      (InfinitePlace.Completion.equiv w).toRingHom)

/-- Complex conjugation on the infinite adele ring `K∞`. -/
def infAdeleConj (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    InfiniteAdeleRing K →+* InfiniteAdeleRing K :=
  RingHom.pi fun w => (infPlaceConj K w).comp (Pi.evalRingHom _ w)

/-- Conjugation ring map on `WithVal` between conjugate finite places. -/
def withValConj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    WithVal ((conjHeightOne K v).valuation K) →+* WithVal (v.valuation K) :=
  WithVal.map ((conjHeightOne K v).valuation K) (v.valuation K) (conjRingEquiv K).toRingHom

/-- Complex conjugation between completions at conjugate finite places. -/
def adicConj (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (conjHeightOne K v).adicCompletion K →+* v.adicCompletion K :=
  (HeightOneSpectrum.adicCompletion.equiv K v).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom (withValConj K v) (by
      have valuation_conjHeightOne : ∀ x : K,
          (conjHeightOne K v).valuation K x = v.valuation K (conjRingEquiv K x) := by
        intro x
        have hint : ∀ r : 𝓞 K,
            (conjHeightOne K v).intValuation r = v.intValuation (conjIntEquiv K r) := by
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
                have hsymm : (conjIntEquiv K).symm = conjIntEquiv K := by
                  ext z
                  dsimp only [conjIntEquiv]
                  rw [NumberField.RingOfIntegers.mapRingEquiv_symm_apply,
                    NumberField.RingOfIntegers.mapRingEquiv_apply]
                  change (IsCMField.complexConj K).symm (z : K) = IsCMField.complexConj K (z : K)
                  rw [AlgEquiv.symm_apply_eq]
                  exact (IsCMField.complexConj_apply_apply K (z : K)).symm
                rw [hsymm]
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
        (valuation_conjHeightOne y.ofVal).symm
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
      rwa [hval_eq, ← hr'_eq, ← hs'_eq])).comp
      (HeightOneSpectrum.adicCompletion.equiv K (conjHeightOne K v)).toRingHom)

/-- Complex conjugation on the finite adele ring `𝔸ᶠ[K]`. -/
def finAdeleConj (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    𝔸ᶠ[K] →+* 𝔸ᶠ[K] :=
  RestrictedProduct.mapAlongRingHom _ _
    (conjHeightOne K) (conjHeightOne K).injective.tendsto_cofinite
    (adicConj K) (Filter.Eventually.of_forall fun v => by
      have valuation_conjHeightOne : ∀ x : K,
          (conjHeightOne K v).valuation K x = v.valuation K (conjRingEquiv K x) := by
        intro x
        have hint : ∀ r : 𝓞 K,
            (conjHeightOne K v).intValuation r = v.intValuation (conjIntEquiv K r) := by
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
                have hsymm : (conjIntEquiv K).symm = conjIntEquiv K := by
                  ext z
                  dsimp only [conjIntEquiv]
                  rw [NumberField.RingOfIntegers.mapRingEquiv_symm_apply,
                    NumberField.RingOfIntegers.mapRingEquiv_apply]
                  change (IsCMField.complexConj K).symm (z : K) = IsCMField.complexConj K (z : K)
                  rw [AlgEquiv.symm_apply_eq]
                  exact (IsCMField.complexConj_apply_apply K (z : K)).symm
                rw [hsymm]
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
      have continuous_withValConj : Continuous (withValConj K v) := by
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
          (valuation_conjHeightOne y.ofVal).symm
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
      have adicConj_continuous : Continuous (adicConj K v) :=
        (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K v).comp <|
          UniformSpace.Completion.continuous_map.comp
            (HeightOneSpectrum.adicCompletion.continuous_toCompletion K (conjHeightOne K v))
      let v' := conjHeightOne K v
      let U : Set (v'.adicCompletion K) := v'.adicCompletionIntegers K
      let S : Set (v'.adicCompletion K) :=
        (adicConj K v) ⁻¹' (v.adicCompletionIntegers K : Set (v.adicCompletion K))
      have hU : IsOpen U := Valued.isOpen_valuationSubring (v'.adicCompletion K)
      have hS : IsClosed S :=
        (Valued.isClosed_valuationSubring (v.adicCompletion K)).preimage adicConj_continuous
      intro x hx
      change x ∈ S
      rw [← hS.closure_eq, mem_closure_iff]
      intro V hV hxV
      have hUV : (U ∩ V).Nonempty := ⟨x, hx, hxV⟩
      have hdense : DenseRange ((HeightOneSpectrum.adicCompletion.ofCompletion (K := K) (v := v')) ∘
          ((↑) : WithVal (v'.valuation K) → (v'.valuation K).Completion)) :=
        (HeightOneSpectrum.adicCompletion.ofCompletion_surjective K v').denseRange.comp
          UniformSpace.Completion.denseRange_coe
          (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K v')
      obtain ⟨a, haU, haV⟩ := hdense.exists_mem_open (hU.inter hV) hUV
      refine ⟨_, haV, ?_⟩
      change Valued.v (adicConj K v ((a.ofVal : K) : v'.adicCompletion K)) ≤ 1
      have hadic : adicConj K v ((a.ofVal : K) : v'.adicCompletion K) =
          ((conjRingEquiv K a.ofVal : K) : v.adicCompletion K) := by
        apply HeightOneSpectrum.adicCompletion.ext
        change UniformSpace.Completion.map (withValConj K v) (a : (v'.valuation K).Completion) =
          (WithVal.toVal (v.valuation K) (conjRingEquiv K a.ofVal) : (v.valuation K).Completion)
        rw [UniformSpace.Completion.map_coe
          (uniformContinuous_addMonoidHom_of_continuous continuous_withValConj)]
        rfl
      rw [hadic, HeightOneSpectrum.adicCompletion.valued_coe (K := K) (v := v) (conjRingEquiv K a.ofVal),
        ← valuation_conjHeightOne]
      change Valued.v ((a.ofVal : K) : v'.adicCompletion K) ≤ 1 at haU
      rwa [HeightOneSpectrum.adicCompletion.valued_coe (K := K) (v := v') a.ofVal] at haU)

/-- Complex conjugation on the full adele ring `𝔸[K]`. -/
def adeleConj (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    𝔸[K] →+* 𝔸[K] :=
  RingHom.prod
    ((infAdeleConj K).comp (RingHom.fst (InfiniteAdeleRing K) 𝔸ᶠ[K]))
    ((finAdeleConj K).comp (RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]))

/-- Complex conjugation on the idele group `𝔸[K]ˣ`. -/
def ideleConj (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    𝔸[K]ˣ →* 𝔸[K]ˣ :=
  Units.map (adeleConj K)

/-- Projection of the adele ring onto the finite adeles as a ring homomorphism. -/
def adeleSnd (K : Type*) [Field K] [NumberField K] : 𝔸[K] →+* 𝔸ᶠ[K] :=
  RingHom.snd (InfiniteAdeleRing K) 𝔸ᶠ[K]

/-- Projection of the adele ring onto the infinite adeles as a ring homomorphism. -/
def adeleFst (K : Type*) [Field K] [NumberField K] : 𝔸[K] →+* InfiniteAdeleRing K :=
  RingHom.fst (InfiniteAdeleRing K) 𝔸ᶠ[K]

/-- The idele norm `|x|_{𝔸_K} = ‖x_∞‖ · ∏'_v ‖x_v‖_v` on `𝔸[K]ˣ`. -/
def ideleNorm (K : Type*) [Field K] [NumberField K] : 𝔸[K]ˣ →* ℝ where
  toFun x := ‖adeleFst K x.1‖ *
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(adeleSnd K x.1 v : v.adicCompletion K)‖
  map_one' := by
    have hinf : ‖adeleFst K (1 : 𝔸[K]ˣ).1‖ = 1 := by
      rw [Units.val_one, map_one, InfiniteAdeleRing.norm_def]
      refine Finset.prod_eq_one fun w _ => ?_
      change ‖(1 : w.Completion)‖ ^ w.mult = 1
      simp
    have hfin : ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ‖(adeleSnd K (1 : 𝔸[K]ˣ).1 v : v.adicCompletion K)‖ = 1 := by
      refine finprod_eq_one_of_forall_eq_one fun v => ?_
      change ‖(1 : v.adicCompletion K)‖ = 1
      simp
    rw [hinf, hfin, mul_one]
  map_mul' x y := by
    have finitePart_mulSupport_finite : ∀ z : 𝔸[K]ˣ,
        (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) =>
          ‖(adeleSnd K z.1 v : v.adicCompletion K)‖).Finite := by
      intro z
      let zu : 𝔸ᶠ[K]ˣ := Units.map (adeleSnd K) z
      have hfin := FiniteAdeleRing.unitsEquiv_finite_valued_eq_one zu
      rw [Filter.eventually_cofinite] at hfin
      refine hfin.subset ?_
      intro v hv
      simp only [Function.mem_mulSupport, Set.mem_ofPred_eq] at hv ⊢
      intro h1
      change Valued.v (zu.1 v) = 1 at h1
      apply hv
      rw [NumberField.FinitePlace.norm_def]
      change (WithZeroMulInt.toNNReal _ (Valued.v (zu.1 v)) : ℝ) = 1
      rw [h1, map_one, NNReal.coe_one]
    have hinf : ‖adeleFst K (x * y).1‖ = ‖adeleFst K x.1‖ * ‖adeleFst K y.1‖ := by
      rw [Units.val_mul, map_mul]
      simp only [InfiniteAdeleRing.norm_def]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      change ‖adeleFst K x.1 w * adeleFst K y.1 w‖ ^ w.mult =
        ‖adeleFst K x.1 w‖ ^ w.mult * ‖adeleFst K y.1 w‖ ^ w.mult
      rw [norm_mul, mul_pow]
    have hfin : (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ‖(adeleSnd K (x * y).1 v : v.adicCompletion K)‖) =
        (∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(adeleSnd K x.1 v : v.adicCompletion K)‖) *
        (∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(adeleSnd K y.1 v : v.adicCompletion K)‖) := by
      rw [← finprod_mul_distrib (finitePart_mulSupport_finite x)
        (finitePart_mulSupport_finite y)]
      refine finprod_congr fun v => ?_
      change ‖(adeleSnd K x.1 * adeleSnd K y.1) v‖ =
        ‖adeleSnd K x.1 v‖ * ‖adeleSnd K y.1 v‖
      exact norm_mul _ _
    rw [hinf, hfin]
    ring

/-- The diagonal embedding of principal ideles `Kˣ →* 𝔸[K]ˣ`. -/
def principalIdele (K : Type*) [Field K] [NumberField K] : Kˣ →* 𝔸[K]ˣ :=
  Units.map (algebraMap K 𝔸[K])

/-- The global self-duality condition from the MathOverflow post: `χ(x · x̄) = |x|_{𝔸_K}`. -/
def IsGloballySelfDual (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (χ : 𝔸[K]ˣ →* ℂˣ) : Prop :=
  ∀ x : 𝔸[K]ˣ, ((χ (x * ideleConj K x) : ℂˣ) : ℂ) = (ideleNorm K x : ℂ)

open scoped Classical in
/-- Inclusion of `K_vˣ` into `𝔸ᶠ[K]ˣ` at a finite place `v` (trivial elsewhere). -/
def localFinIdele (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* 𝔸ᶠ[K]ˣ where
  toFun u :=
    { val := ⟨fun w => if h : w = v then h ▸ u.1 else 1, by
        rw [Filter.eventually_cofinite]
        refine (Set.finite_singleton v).subset ?_
        intro w hw
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hw ⊢
        by_contra hne
        apply hw
        rw [dif_neg hne]
        exact OneMemClass.one_mem _⟩
      inv := ⟨fun w => if h : w = v then h ▸ u⁻¹.1 else 1, by
        rw [Filter.eventually_cofinite]
        refine (Set.finite_singleton v).subset ?_
        intro w hw
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hw ⊢
        by_contra hne
        apply hw
        rw [dif_neg hne]
        exact OneMemClass.one_mem _⟩
      val_inv := by
        refine Subtype.ext (funext fun w => ?_)
        change (if h : w = v then h ▸ u.1 else 1) * (if h : w = v then h ▸ u⁻¹.1 else 1) = 1
        by_cases h : w = v
        · subst h; simp
        · simp [h]
      inv_val := by
        refine Subtype.ext (funext fun w => ?_)
        change (if h : w = v then h ▸ u⁻¹.1 else 1) * (if h : w = v then h ▸ u.1 else 1) = 1
        by_cases h : w = v
        · subst h; simp
        · simp [h] }
  map_one' := by
    apply Units.ext
    refine Subtype.ext (funext fun w => ?_)
    change (if h : w = v then h ▸ (1 : v.adicCompletion K) else 1) = 1
    by_cases h : w = v
    · subst h; simp
    · simp [h]
  map_mul' u₁ u₂ := by
    apply Units.ext
    refine Subtype.ext (funext fun w => ?_)
    change (if h : w = v then h ▸ (u₁.1 * u₂.1) else 1) =
      (if h : w = v then h ▸ u₁.1 else 1) * (if h : w = v then h ▸ u₂.1 else 1)
    by_cases h : w = v
    · subst h; simp
    · simp [h]

/-- Inclusion of `K_vˣ` into `𝔸[K]ˣ` at a finite place `v`. -/
def localIdele (K : Type*) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* 𝔸[K]ˣ :=
  (MulEquiv.prodUnits (M := InfiniteAdeleRing K) (N := 𝔸ᶠ[K])).symm.toMonoidHom.comp
    (MonoidHom.prod (1 : (v.adicCompletion K)ˣ →* (InfiniteAdeleRing K)ˣ) (localFinIdele K v))

/-- The local component `χ_v : K_vˣ →* ℂˣ` of a global character `χ` at a finite place `v`. -/
def localComp (K : Type*) [Field K] [NumberField K] (χ : 𝔸[K]ˣ →* ℂˣ)
    (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ →* ℂˣ :=
  χ.comp (localIdele K v)

/-- The prime ideal `(p)` in `ℤ`. -/
def pIdeal (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

/-- The height-1 prime of `ℤ` corresponding to a rational prime `p`. -/
def pSpec (p : ℕ) [hp : Fact p.Prime] : HeightOneSpectrum ℤ where
  asIdeal := pIdeal p
  isPrime := (Int.ideal_span_isMaximal_of_prime p).isPrime
  ne_bot := by
    simp [pIdeal, hp.out.ne_zero]

/-- Continuous ring embedding `ℚ_p →+* K_v` when `v` lies over `p`. -/
def localRingHom {K : Type*} [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [hv : v.asIdeal.LiesOver (pIdeal p)] :
    (pSpec p).adicCompletion ℚ →+* v.adicCompletion K :=
  let f : WithVal ((pSpec p).valuation ℚ) →+* WithVal (v.valuation K) :=
    WithVal.map ((pSpec p).valuation ℚ) (v.valuation K) (algebraMap ℚ K)
  have hcont : Continuous f := by
    have valuation_rat_le_one_imp : ∀ {q : ℚ}, (pSpec p).valuation ℚ q ≤ 1 →
        v.valuation K (algebraMap ℚ K q) ≤ (pSpec p).valuation ℚ q := by
      intro q hq
      by_cases hq0 : q = 0
      · subst hq0; simp
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
      have hint_lt_iff : ∀ z : ℤ, (pSpec p).intValuation z < 1 ↔ (p : ℤ) ∣ z := by
        intro z
        rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd, Ideal.dvd_iff_le,
          Ideal.span_singleton_le_iff_mem]
        exact Ideal.mem_span_singleton
      have hp_not_dvd_den : ¬ (p : ℤ) ∣ (q.den : ℤ) := by
        intro hpd
        have hpn : ¬ (p : ℤ) ∣ q.num := by
          intro hpn
          have hdvd_nat : p ∣ q.den := Int.natCast_dvd_natCast.mp hpd
          have hdn_nat : p ∣ q.num.natAbs := Int.natCast_dvd.mp hpn
          have hdvd1 : p ∣ 1 := by simpa [q.reduced] using Nat.dvd_gcd hdn_nat hdvd_nat
          exact hp.out.not_dvd_one hdvd1
        have hval_num : (pSpec p).intValuation q.num = 1 :=
          le_antisymm (HeightOneSpectrum.intValuation_le_one _ _)
            (not_lt.mp <| (hint_lt_iff _).not.mpr hpn)
        have hval_den : (pSpec p).intValuation (q.den : ℤ) < 1 :=
          (hint_lt_iff _).mpr hpd
        have hval_den_pos : 0 < (pSpec p).intValuation (q.den : ℤ) :=
          HeightOneSpectrum.intValuation_zero_lt _ ⟨(q.den : ℤ),
            mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr q.den_nz)⟩
        have hq_eq : q = algebraMap ℤ ℚ q.num / algebraMap ℤ ℚ (q.den : ℤ) := by
          simpa using (Rat.num_div_den q).symm
        have hgt : 1 < (pSpec p).valuation ℚ q := by
          rw [hq_eq, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
            HeightOneSpectrum.valuation_of_algebraMap, hval_num, one_div,
            one_lt_inv₀ hval_den_pos]
          exact hval_den
        exact not_lt_of_ge hq hgt
      have hden_not_mem : algebraMap ℤ (𝓞 K) (q.den : ℤ) ∉ v.asIdeal := by
        intro hmem
        have hmem0 : (q.den : ℤ) ∈ pIdeal p := by
          rw [hv.over]
          exact Ideal.mem_comap.mpr hmem
        exact hp_not_dvd_den (Ideal.mem_span_singleton.mp hmem0)
      have hden_val_K : v.intValuation (algebraMap ℤ (𝓞 K) (q.den : ℤ)) = 1 := by
        refine le_antisymm (HeightOneSpectrum.intValuation_le_one _ _) (not_lt.mp ?_)
        rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd, Ideal.dvd_iff_le,
          Ideal.span_singleton_le_iff_mem]
        exact hden_not_mem
      have hden_val_Q : (pSpec p).intValuation (q.den : ℤ) = 1 :=
        le_antisymm (HeightOneSpectrum.intValuation_le_one _ _)
          (not_lt.mp <| (hint_lt_iff _).not.mpr hp_not_dvd_den)
      set n_num : ℤ := q.num
      set n_den : ℤ := (q.den : ℤ)
      have hq_eq : q = algebraMap ℤ ℚ n_num / algebraMap ℤ ℚ n_den := by
        simpa [n_num, n_den] using (Rat.num_div_den q).symm
      rw [hq_eq, map_div₀, map_div₀, map_div₀]
      rw [← IsScalarTower.algebraMap_apply ℤ ℚ K, ← IsScalarTower.algebraMap_apply ℤ ℚ K,
        IsScalarTower.algebraMap_apply ℤ (𝓞 K) K, IsScalarTower.algebraMap_apply ℤ (𝓞 K) K,
        HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
        hden_val_K, hden_val_Q, div_one, div_one]
      have hnum_ne : n_num ≠ 0 := Rat.num_ne_zero.mpr hq0
      have hfm : FiniteMultiplicity (p : ℤ) n_num := FiniteMultiplicity.of_prime_left hp_int hnum_ne
      obtain ⟨c, hc_eq, hpc⟩ := hfm.exists_eq_pow_mul_and_not_dvd
      have hc_val_Q : (pSpec p).intValuation c = 1 :=
        le_antisymm (HeightOneSpectrum.intValuation_le_one _ _)
          (not_lt.mp <| (hint_lt_iff _).not.mpr hpc)
      have hp_mem_K : algebraMap ℤ (𝓞 K) (p : ℤ) ∈ v.asIdeal := by
        have hp_mem0 : (p : ℤ) ∈ pIdeal p := Ideal.subset_span (Set.mem_singleton _)
        rw [hv.over] at hp_mem0
        exact Ideal.mem_comap.mp hp_mem0
      have hp_val_K_lt : v.intValuation (algebraMap ℤ (𝓞 K) (p : ℤ)) < 1 := by
        rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd, Ideal.dvd_iff_le,
          Ideal.span_singleton_le_iff_mem]
        exact hp_mem_K
      have hp_val_K_le : v.intValuation (algebraMap ℤ (𝓞 K) (p : ℤ)) ≤ WithZero.exp (-1 : ℤ) := by
        have : NeZero p := ⟨hp.out.ne_zero⟩
        have hp_ne_K : algebraMap ℤ (𝓞 K) (p : ℤ) ≠ 0 := by
          rw [map_natCast]
          exact NeZero.natCast_ne p (𝓞 K)
        rw [v.intValuation_if_neg hp_ne_K] at hp_val_K_lt ⊢
        change WithZero.exp _ ≤ WithZero.exp (-1 : ℤ)
        rw [WithZero.exp_le_exp]
        change WithZero.exp _ < WithZero.exp (0 : ℤ) at hp_val_K_lt
        rw [WithZero.exp_lt_exp] at hp_val_K_lt
        omega
      have hp_val_Q : (pSpec p).intValuation (p : ℤ) = WithZero.exp (-1 : ℤ) := by
        rw [(pSpec p).intValuation_eq_exp_neg_multiplicity (Int.natCast_ne_zero.mpr hp.out.ne_zero)]
        have hmul : multiplicity (pSpec p).asIdeal (Ideal.span {(p : ℤ)}) = 1 := by
          change multiplicity (pIdeal p) (pIdeal p) = 1
          exact multiplicity_self
        rw [hmul]; rfl
      conv_lhs => rw [hc_eq, map_mul, map_pow, map_mul, map_pow]
      conv_rhs => rw [hc_eq, map_mul, map_pow]
      rw [hc_val_Q, mul_one, hp_val_Q]
      calc v.intValuation (algebraMap ℤ (𝓞 K) (p : ℤ)) ^ multiplicity (p : ℤ) n_num *
            v.intValuation (algebraMap ℤ (𝓞 K) c)
          ≤ v.intValuation (algebraMap ℤ (𝓞 K) (p : ℤ)) ^ multiplicity (p : ℤ) n_num * 1 := by
            gcongr
            exact HeightOneSpectrum.intValuation_le_one _ _
        _ = v.intValuation (algebraMap ℤ (𝓞 K) (p : ℤ)) ^ multiplicity (p : ℤ) n_num := mul_one _
        _ ≤ (WithZero.exp (-1 : ℤ)) ^ multiplicity (p : ℤ) n_num := pow_le_pow_left' hp_val_K_le _
    refine continuous_of_continuousAt_zero f ?_
    rw [ContinuousAt, map_zero,
      (Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)]
    intro γ _
    set c : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
    have hc_pos : (0 : WithZero (Multiplicative ℤ)) < c :=
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.lt_iff_lt.mpr
        (WithZero.pos_iff_ne_zero.mpr (Units.ne_zero γ))
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hc_pos.ne'
    let n : ℕ := (1 - Multiplicative.toAdd m).toNat + 1
    let u : WithVal ((pSpec p).valuation ℚ) :=
      WithVal.toVal ((pSpec p).valuation ℚ) ((p : ℚ) ^ n)
    have hp_val : (pSpec p).valuation ℚ (p : ℚ) = WithZero.exp (-1 : ℤ) := by
      change (pSpec p).valuation ℚ (algebraMap ℤ ℚ (p : ℤ)) = _
      rw [HeightOneSpectrum.valuation_of_algebraMap,
        (pSpec p).intValuation_eq_exp_neg_multiplicity (Int.natCast_ne_zero.mpr hp.out.ne_zero)]
      have hmul : multiplicity (pSpec p).asIdeal (Ideal.span {(p : ℤ)}) = 1 := by
        change multiplicity (pIdeal p) (pIdeal p) = 1
        exact multiplicity_self
      rw [hmul]; rfl
    have hu_val : Valued.v u = WithZero.exp (-(n : ℤ)) := by
      change (pSpec p).valuation ℚ ((p : ℚ) ^ n) = _
      rw [map_pow, hp_val, ← WithZero.exp_nsmul, smul_neg, nsmul_one]
    have hu0 : Valued.v.restrict u ≠ 0 := by
      refine (Valuation.restrict_pos_iff Valued.v u).mpr ?_ |>.ne'
      rw [hu_val]
      exact WithZero.zero_lt_coe _
    refine ⟨Units.mk0 (Valued.v.restrict u) hu0, trivial, ?_⟩
    intro x hx
    simp only [Set.mem_ofPred_eq, Units.val_mk0] at hx ⊢
    rw [Valuation.restrict_lt_iff_lt_embedding,
      Valuation.embedding_restrict, hu_val] at hx
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have hx_le1 : (pSpec p).valuation ℚ x.ofVal ≤ 1 := by
      refine le_trans hx.le ?_
      change WithZero.exp (-(n : ℤ)) ≤ WithZero.exp (0 : ℤ)
      rw [WithZero.exp_le_exp]
      omega
    have hlt_exp : WithZero.exp (-(n : ℤ)) < c := by
      rw [← hm]
      change WithZero.exp (-(n : ℤ)) < WithZero.exp (Multiplicative.toAdd m)
      rw [WithZero.exp_lt_exp]
      omega
    change v.valuation K (algebraMap ℚ K x.ofVal) < c
    exact lt_trans ((valuation_rat_le_one_imp hx_le1).trans_lt hx) hlt_exp
  (HeightOneSpectrum.adicCompletion.equiv K v).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom f hcont).comp
      (HeightOneSpectrum.adicCompletion.equiv ℚ (pSpec p)).toRingHom)

/-- Embedding of `ℚ_pˣ` into `K_vˣ` when `v` lies over `p`. -/
def localUnitsMap {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (pIdeal p)] :
    ((pSpec p).adicCompletion ℚ)ˣ →* (v.adicCompletion K)ˣ :=
  Units.map (localRingHom p v)

/-- The prime `p` viewed as a unit in `ℚ_pˣ`. -/
def ratLocalUnit (p : ℕ) [hp : Fact p.Prime] : ((pSpec p).adicCompletion ℚ)ˣ :=
  Units.mk0 ((p : ℕ) : (pSpec p).adicCompletion ℚ) (by
    intro h0
    let p_emb : (pSpec p).adicCompletion ℚ :=
      HeightOneSpectrum.adicCompletion.ofCompletion
        ((WithVal.toVal ((pSpec p).valuation ℚ) (p : ℚ) : WithVal ((pSpec p).valuation ℚ)) :
          ((pSpec p).valuation ℚ).Completion)
    have hcoe : ((p : ℕ) : (pSpec p).adicCompletion ℚ) = p_emb := by
      apply HeightOneSpectrum.adicCompletion.ext
      change (p : ((pSpec p).valuation ℚ).Completion) =
        UniformSpace.Completion.coeRingHom (WithVal.toVal ((pSpec p).valuation ℚ) (p : ℚ))
      rw [WithVal.toVal_natCast, ← map_natCast UniformSpace.Completion.coeRingHom p]
    rw [hcoe] at h0
    have hval := congrArg (Valued.v : (pSpec p).adicCompletion ℚ → WithZero (Multiplicative ℤ)) h0
    have hval_p : Valued.v p_emb = (pSpec p).valuation ℚ (p : ℚ) := by
      exact HeightOneSpectrum.adicCompletion.valued_coe (K := ℚ) (v := pSpec p) (p : ℚ)
    rw [hval_p, map_zero] at hval
    change (pSpec p).valuation ℚ (algebraMap ℤ ℚ (p : ℤ)) = 0 at hval
    rw [HeightOneSpectrum.valuation_of_algebraMap] at hval
    exact HeightOneSpectrum.intValuation_ne_zero _ _ (Int.natCast_ne_zero.mpr hp.out.ne_zero) hval)

/-- A local character `ω : K_vˣ →* ℂˣ` satisfies the quadratic-character condition on `ℚ_pˣ`
if its restriction to `ℚ_pˣ` takes values in `{±1}` (a necessary condition for being the
quadratic character of `ℚ_pˣ` associated to the quadratic extension `K_v / ℚ_p`). -/
def RestrictsToQuadraticChar {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (pIdeal p)]
    (ω : (v.adicCompletion K)ˣ →* ℂˣ) : Prop :=
  ∃ η : ((pSpec p).adicCompletion ℚ)ˣ →* ℂˣ,
    (∀ x, (η x : ℂ) = 1 ∨ (η x : ℂ) = -1) ∧
    ∀ x, ω (localUnitsMap p v x) = η x

/-- Disproof of the question in MathOverflow 358386:
1. Over `G = ℚ(i) = CyclotomicField 4 ℚ`, there exists a continuous Hecke character `χ`
   satisfying the global self-duality condition `χ(x · x̄) = |x|_{𝔸_G}` whose local component
   at the unique ramified prime `v ∣ 2` evaluates to `1/2` at `2` and fails to restrict to a
   `{±1}`-valued character on `ℚ_2ˣ`.
2. In fact, for every imaginary quadratic field `K`, every non-split prime `p` (`e * f = 2`)
   with place `v ∣ p`, and every globally self-dual character `χ`, `χ_v(p)² = p⁻² ≠ 1`, so
   no such local component can ever restrict to a quadratic character on `ℚ_pˣ`. -/
theorem main :
    (letI : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
       @CyclotomicField.isCyclotomicExtension 4 _ ℚ _ ⟨by norm_num⟩
     letI : IsCMField (CyclotomicField 4 ℚ) :=
       IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) ⟨4, Set.mem_singleton 4, by norm_num⟩
     ∃ (v : HeightOneSpectrum (𝓞 (CyclotomicField 4 ℚ))) (_ : v.asIdeal.LiesOver (pIdeal 2))
       (χ : 𝔸[CyclotomicField 4 ℚ]ˣ →* ℂˣ),
       Continuous χ ∧
       (∀ a : (CyclotomicField 4 ℚ)ˣ, χ (principalIdele (CyclotomicField 4 ℚ) a) = 1) ∧
       IsGloballySelfDual (CyclotomicField 4 ℚ) χ ∧
       ((localComp (CyclotomicField 4 ℚ) χ v (localUnitsMap 2 v (ratLocalUnit 2)) : ℂˣ) : ℂ) =
         (1 / 2 : ℂ) ∧
       ¬ RestrictsToQuadraticChar 2 v (localComp (CyclotomicField 4 ℚ) χ v)) ∧
    (∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
      Module.finrank ℚ K = 2 →
      ∀ (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (pIdeal p)],
        v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 2 →
        ∀ (χ : 𝔸[K]ˣ →* ℂˣ), IsGloballySelfDual K χ →
          ((localComp K χ v (localUnitsMap p v (ratLocalUnit p)) : ℂˣ) : ℂ) ^ 2 =
            (p : ℂ) ^ (-2 : ℤ) ∧
          ¬ RestrictsToQuadraticChar p v (localComp K χ v)) := by
  sorry

end

end OMA.S_mo_358386
