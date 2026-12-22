import OMAStatements.S_mo_65867
import Mathlib

namespace OMA.S_mo_65867

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

abbrev K := OnePoint ℕ
abbrev L := OnePoint (WithDiscreteTopology (Set ℕ))

noncomputable local instance : MeasurableSpace K := borel K
local instance : BorelSpace K := ⟨rfl⟩
noncomputable local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

lemma example_not_metrizable : ¬ TopologicalSpace.MetrizableSpace X := by
  intro h
  letI : TopologicalSpace.MetrizableSpace X := h
  let j : L → X := fun x ↦ (OnePoint.infty, x)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have hj' : Function.Injective j := fun _ _ hxy ↦ congrArg Prod.snd hxy
  letI : FirstCountableTopology L := (hj.isClosedEmbedding hj').isEmbedding.firstCountableTopology
  let D := WithDiscreteTopology (Set ℕ)
  have ht : Tendsto ((↑) : D → L) cofinite (𝓝 OnePoint.infty) := by
    simpa only [coclosedCompact_eq_cocompact, cocompact_eq_cofinite] using
      (OnePoint.tendsto_coe_infty (X := D))
  have hc := ht.countable_compl_preimage_ker
  have hu : (((↑) : D → L) ⁻¹' (𝓝 (OnePoint.infty : L)).ker)ᶜ = univ := by
    rw [ker_nhds]
    ext x
    simp [OnePoint.coe_ne_infty]
  rw [hu] at hc
  haveI : Countable D := countable_univ_iff.mp hc
  obtain ⟨f, hf⟩ := exists_injective_nat D
  exact Function.cantor_injective (f ∘ (WithTopology.equiv (Set ℕ) ⊥).symm)
    (hf.comp (WithTopology.equiv (Set ℕ) ⊥).symm.injective)

def slice (k : K) : X := (k, OnePoint.infty)

lemma slice_closedEmbedding : IsClosedEmbedding slice :=
  (continuous_id.prodMk continuous_const).isClosedEmbedding
    (fun _ _ h ↦ congrArg Prod.fst h)

noncomputable def value : C(K, ℝ) :=
  OnePoint.continuousMapMkNat (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) 0
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

@[simp] lemma value_infty : value OnePoint.infty = 0 := rfl

@[simp] lemma value_nat (n : ℕ) : value (n : K) = ((n : ℝ) + 2)⁻¹ := rfl

noncomputable def weight (k : K) : ℝ≥0 := Real.toNNReal (value k ^ 2)

lemma weight_continuous : Continuous weight :=
  continuous_real_toNNReal.comp (value.continuous.pow 2)

@[simp] lemma weight_infty : weight OnePoint.infty = 0 := by simp [weight]

lemma weight_cast (k : K) : (weight k : ℝ) = value k ^ 2 :=
  Real.coe_toNNReal _ (sq_nonneg _)

lemma weight_le_one (k : K) : weight k ≤ 1 := by
  induction k using OnePoint.rec with
  | infty => simp
  | coe n =>
    have hden : 1 ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
    have hnonneg : 0 ≤ ((n : ℝ) + 2)⁻¹ := by positivity
    have hsq : ((n : ℝ) + 2)⁻¹ ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hnonneg hle 2
    exact_mod_cast (show (weight (n : K) : ℝ) ≤ (1 : ℝ) by
      simpa [weight_cast] using hsq)

lemma weight_nat_pos (n : ℕ) : 0 < weight (n : K) := by
  have h : (0 : ℝ) < (weight (n : K) : ℝ) := by
    rw [weight_cast, value_nat]
    positivity
  exact_mod_cast h

lemma weight_sum (k : K) : 1 - weight k + weight k = 1 :=
  tsub_add_cancel_of_le (weight_le_one k)

noncomputable def diracF {Y : Type*} [MeasurableSpace Y] (y : Y) : FiniteMeasure Y :=
  (diracProba y).toFiniteMeasure

@[simp] lemma diracF_measure {Y : Type*} [MeasurableSpace Y] (y : Y) :
    (diracF y : Measure Y) = Measure.dirac y := rfl

lemma continuous_diracF {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] : Continuous (diracF : Y → FiniteMeasure Y) :=
  ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_diracProba

noncomputable def blend (k : K) : FiniteMeasure K :=
  (1 - weight k) • diracF OnePoint.infty + weight k • diracF k

noncomputable def mixKernel : Kernel K K :=
  ⟨fun k ↦ (blend k : Measure K), measurable_of_countable _⟩

lemma blend_mass (k : K) : (blend k).mass = 1 := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass]
  simp only [blend, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, diracF_measure,
    Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _)]
  change ((1 - weight k : ℝ≥0) : ℝ≥0∞) * 1 + (weight k : ℝ≥0∞) * 1 = (↑(1 : ℝ≥0) : ℝ≥0∞)
  rw [mul_one, mul_one, ← ENNReal.coe_add, weight_sum]

instance : IsMarkovKernel mixKernel := by
  constructor
  intro k
  constructor
  change (blend k : Measure K) univ = 1
  rw [← FiniteMeasure.ennreal_mass, blend_mass]
  simp

noncomputable def mixLinear : FiniteMeasure K →ₗ[ℝ≥0] FiniteMeasure K where
  toFun μ := ⟨mixKernel ∘ₘ (μ : Measure K), inferInstance⟩
  map_add' μ ν := FiniteMeasure.toMeasure_injective (Measure.comp_add (κ := mixKernel))
  map_smul' a μ := FiniteMeasure.toMeasure_injective (Measure.comp_smul (κ := mixKernel) (a : ℝ≥0∞))

lemma mixLinear_univ (μ : FiniteMeasure K) :
    (mixLinear μ : Measure K) univ = (μ : Measure K) univ := by
  change ((μ : Measure K).bind mixKernel) univ = _
  rw [Measure.bind_apply MeasurableSet.univ mixKernel.aemeasurable]
  simp

lemma mixLinear_dirac (k : K) : mixLinear (diracF k) = blend k :=
  FiniteMeasure.toMeasure_injective (Measure.dirac_bind mixKernel.measurable k)

lemma mixLinear_atom (μ : FiniteMeasure K) (n : ℕ) :
    (mixLinear μ : Measure K) {(n : K)} =
      (weight (n : K) : ℝ≥0∞) * (μ : Measure K) {(n : K)} := by
  change ((μ : Measure K).bind mixKernel) _ = _
  rw [Measure.bind_apply (measurableSet_singleton _) mixKernel.aemeasurable]
  have h : (fun k ↦ mixKernel k {(n : K)}) =
      ({(n : K)} : Set K).indicator (fun _ ↦ (weight (n : K) : ℝ≥0∞)) := by
    funext k
    change (blend k : Measure K) {(n : K)} = _
    simp only [blend, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, diracF,
      Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    by_cases hk : k = (n : K)
    · subst k
      simp [Measure.dirac_apply, (OnePoint.coe_ne_infty n).symm]
    · simp [Measure.dirac_apply, hk, (OnePoint.coe_ne_infty n).symm]
  rw [h, lintegral_indicator_const (measurableSet_singleton _)]

lemma mixLinear_injective : Function.Injective mixLinear := by
  intro μ ν h
  have hatom (n : ℕ) : (μ : Measure K) {(n : K)} = (ν : Measure K) {(n : K)} := by
    have hn := congrArg (fun τ : FiniteMeasure K ↦ (τ : Measure K) {(n : K)}) h
    simp only [mixLinear_atom] at hn
    exact (ENNReal.mul_right_inj (by exact_mod_cast (weight_nat_pos n).ne') (by simp)).mp hn
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext_of_singleton
  intro k
  induction k using OnePoint.rec with
  | coe n => exact hatom n
  | infty =>
    have htotal : (μ : Measure K) univ = (ν : Measure K) univ := by
      simpa only [mixLinear_univ] using
        congrArg (fun τ : FiniteMeasure K ↦ (τ : Measure K) univ) h
    have hc : ({OnePoint.infty} : Set K)ᶜ = ⋃ n : ℕ, {(n : K)} := by
      ext k
      induction k using OnePoint.rec <;> simp [OnePoint.coe_ne_infty]
    have hcompl : (μ : Measure K) ({OnePoint.infty}ᶜ) =
        (ν : Measure K) ({OnePoint.infty}ᶜ) := by
      rw [hc]
      have hd : Pairwise (fun i j : ℕ ↦ Disjoint ({(i : K)} : Set K) {(j : K)}) := by
        intro i j hij
        exact disjoint_singleton.2 (fun h ↦ hij (OnePoint.coe_injective h))
      rw [measure_iUnion hd (fun _ ↦ measurableSet_singleton _),
        measure_iUnion hd (fun _ ↦ measurableSet_singleton _)]
      simp only [hatom]
    rw [← compl_compl ({OnePoint.infty} : Set K),
      measure_compl (measurableSet_singleton _).compl (measure_ne_top _ _),
      measure_compl (measurableSet_singleton _).compl (measure_ne_top _ _), htotal, hcompl]

lemma mixLinear_continuous : Continuous mixLinear := by
  apply FiniteMeasure.continuous_iff_forall_continuousMap_continuous_lintegral.mpr
  intro f
  let u : C(K, ℝ≥0) := ⟨fun k ↦ (1 - weight k) * f OnePoint.infty + weight k * f k, by
    have hw := weight_continuous
    fun_prop⟩
  have heval (k : K) : (∫⁻ y, (f y : ℝ≥0∞) ∂mixKernel k) = (u k : ℝ≥0∞) := by
    change (∫⁻ y, (f y : ℝ≥0∞) ∂(blend k : Measure K)) = _
    simp only [blend, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul,
      lintegral_add_measure, lintegral_smul_measure, diracF_measure]
    have hf : Measurable (fun y ↦ (f y : ℝ≥0∞)) := by fun_prop
    simp only [lintegral_dirac' _ hf, u, ContinuousMap.coe_mk, ENNReal.coe_add,
      ENNReal.coe_mul]
    rfl
  have htest (μ : FiniteMeasure K) :
      (∫⁻ x, (f x : ℝ≥0∞) ∂(mixLinear μ : Measure K)) =
        ∫⁻ x, (u x : ℝ≥0∞) ∂(μ : Measure K) := by
    change (∫⁻ x, (f x : ℝ≥0∞) ∂((μ : Measure K).bind mixKernel)) = _
    rw [Measure.lintegral_bind mixKernel.aemeasurable (by fun_prop)]
    simp only [heval]
  simp_rw [htest]
  exact FiniteMeasure.continuous_lintegral_continuousMap u

noncomputable def bLinear : FiniteMeasure K →ₗ[ℝ≥0] FiniteMeasure X :=
  (FiniteMeasure.mapHom slice_closedEmbedding.continuous.measurable).comp mixLinear

noncomputable def b (μ : ProbabilityMeasure K) : FiniteMeasure X :=
  bLinear μ.toFiniteMeasure

lemma push_embedding : IsEmbedding (fun μ : FiniteMeasure K ↦ μ.map slice) :=
  FiniteMeasure.Topology.IsClosedEmbedding.isEmbedding_map_finiteMeasure slice
    slice_closedEmbedding

lemma bLinear_injective : Function.Injective bLinear :=
  push_embedding.injective.comp mixLinear_injective

lemma b_embedding : IsEmbedding b := by
  have hcont : Continuous (fun μ : ProbabilityMeasure K ↦ mixLinear μ.toFiniteMeasure) :=
    mixLinear_continuous.comp ProbabilityMeasure.toFiniteMeasure_continuous
  have hinj : Function.Injective (fun μ : ProbabilityMeasure K ↦ mixLinear μ.toFiniteMeasure) :=
    mixLinear_injective.comp (ProbabilityMeasure.toFiniteMeasure_isEmbedding K).injective
  exact push_embedding.comp (hcont.isClosedEmbedding hinj).isEmbedding

lemma b_measure_apply (μ : ProbabilityMeasure K) {A : Set X} (hA : MeasurableSet A) :
    (b μ : Measure X) A = ∫⁻ k, mixKernel k (slice ⁻¹' A) ∂(μ : Measure K) := by
  change ((μ : Measure K).bind mixKernel).map slice A = _
  rw [Measure.map_apply slice_closedEmbedding.continuous.measurable hA,
    Measure.bind_apply (slice_closedEmbedding.continuous.measurable hA) mixKernel.aemeasurable]

lemma b_probability (μ : ProbabilityMeasure K) : IsProbabilityMeasure (b μ : Measure X) := by
  constructor
  change (mixLinear μ.toFiniteMeasure : Measure K).map slice univ = 1
  rw [Measure.map_apply slice_closedEmbedding.continuous.measurable MeasurableSet.univ,
    preimage_univ, mixLinear_univ]
  exact measure_univ (μ := (μ : Measure K))

lemma b_regular (μ : ProbabilityMeasure K) : (b μ : Measure X).Regular := by
  change ((mixLinear μ.toFiniteMeasure : Measure K).map slice).Regular
  haveI := Measure.InnerRegular.map_of_continuous
    (μ := (mixLinear μ.toFiniteMeasure : Measure K)) slice_closedEmbedding.continuous
  infer_instance

lemma push_dirac (k : K) : (diracF k).map slice = diracF (slice k) := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_map, diracF_measure, diracF_measure,
    Measure.map_dirac' slice_closedEmbedding.continuous.measurable]

lemma b_dirac (k : K) :
    b (diracProba k) =
      (1 - weight k) • diracF (slice OnePoint.infty) + weight k • diracF (slice k) := by
  change FiniteMeasure.map (mixLinear (diracF k)) slice = _
  rw [mixLinear_dirac, blend, FiniteMeasure.map_add slice_closedEmbedding.continuous.measurable,
    FiniteMeasure.map_smul, FiniteMeasure.map_smul, push_dirac, push_dirac]

lemma b_dirac_measure (k : K) :
    (b (diracProba k) : Measure X) = (mixKernel k).map slice := by
  change (mixLinear (diracF k) : Measure K).map slice = _
  rw [mixLinear_dirac]
  rfl

lemma combination_mass {Y : Type*} [MeasurableSpace Y] (a c : ℝ≥0) (μ ν : FiniteMeasure Y) :
    (a • μ + c • ν).mass = a * μ.mass + c * ν.mass := by
  simp only [FiniteMeasure.mass, FiniteMeasure.coeFn_add, Pi.add_apply,
    FiniteMeasure.smul_apply, smul_eq_mul]

abbrev base : Set (FiniteMeasure K) := {μ | μ.mass = 1}

lemma base_range : base = range (ProbabilityMeasure.toFiniteMeasure : ProbabilityMeasure K → _) := by
  ext μ
  exact ⟨fun h ↦ ⟨⟨μ, ⟨by rw [← FiniteMeasure.ennreal_mass, h]; simp⟩⟩,
      FiniteMeasure.toMeasure_injective rfl⟩,
    fun ⟨ν, h⟩ ↦ h ▸ ν.mass_toFiniteMeasure⟩

lemma base_convex : Convex ℝ≥0 base := by
  intro μ hμ ν hν a c _ _ hac
  change μ.mass = 1 at hμ
  change ν.mass = 1 at hν
  change (a • μ + c • ν).mass = 1
  rwa [combination_mass, hμ, hν, mul_one, mul_one]

lemma singleton_le_of_mem_base {μ : FiniteMeasure K} (hμ : μ ∈ base) (k : K) :
    μ {k} ≤ 1 :=
  (μ.apply_mono (subset_univ _)).trans_eq hμ

lemma dirac_of_base_singleton {μ : FiniteMeasure K} (hμ : μ ∈ base) {k : K}
    (hk : μ {k} = 1) : μ = diracF k := by
  have htop : (μ : Measure K) univ = 1 := by
    rw [← FiniteMeasure.ennreal_mass, show μ.mass = 1 from hμ]
    simp
  have hk' : (μ : Measure K) {k} = 1 := by
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hk]
    simp
  have hcompl : (μ : Measure K) {k}ᶜ = 0 := by
    rw [measure_compl (measurableSet_singleton _) (by simp), htop, hk', tsub_self]
  have hrestr : (μ : Measure K).restrict {k}ᶜ = 0 :=
    Measure.restrict_eq_zero.mpr hcompl
  apply FiniteMeasure.toMeasure_injective
  conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := (μ : Measure K))
    (measurableSet_singleton k)]
  simp [hrestr, Measure.restrict_singleton, hk']

lemma base_extremes : base.extremePoints ℝ≥0 = range (diracF : K → FiniteMeasure K) := by
  ext μ
  rw [mem_extremePoints_iff_left]
  constructor
  · rintro ⟨hμ, hxt⟩
    have hpos : ∃ k : K, 0 < μ {k} := by
      by_contra! hn
      have hz : (μ : Measure K) = 0 := by
        apply Measure.ext_of_singleton
        intro k
        rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, le_zero_iff.mp (hn k)]
        simp
      have hm : μ.mass = 0 :=
        (FiniteMeasure.mass_zero_iff μ).mpr (FiniteMeasure.toMeasure_injective hz)
      have hμ' : μ.mass = 1 := hμ
      rw [hm] at hμ'
      exact zero_ne_one hμ'
    obtain ⟨k, hk⟩ := hpos
    by_cases hfull : μ {k} = 1
    · exact ⟨k, (dirac_of_base_singleton hμ hfull).symm⟩
    let a := μ {k}
    let c := μ {k}ᶜ
    let τ := μ.restrict {k}ᶜ
    let ν := τ.normalize.toFiniteMeasure
    have hsplit : μ.restrict {k} + τ = μ :=
      FiniteMeasure.toMeasure_injective
        (Measure.restrict_add_restrict_compl (measurableSet_singleton k))
    have hac : a + c = 1 := by
      have hm := congrArg FiniteMeasure.mass hsplit
      have hmass : (μ.restrict {k} + μ.restrict {k}ᶜ).mass =
          (μ.restrict {k}).mass + (μ.restrict {k}ᶜ).mass := by
        simp only [FiniteMeasure.mass, FiniteMeasure.coeFn_add, Pi.add_apply]
      rw [show μ.restrict {k} + τ = μ.restrict {k} + μ.restrict {k}ᶜ from rfl,
        hmass, FiniteMeasure.restrict_mass, FiniteMeasure.restrict_mass,
        show μ.mass = 1 from hμ] at hm
      exact hm
    have hc : 0 < c := by
      by_contra! hc
      have : c = 0 := le_zero_iff.mp hc
      exact hfull (by simpa [this, a] using hac)
    have hleft : μ.restrict {k} = a • diracF k :=
      FiniteMeasure.toMeasure_injective (by
        change (μ : Measure K).restrict {k} = (a : ℝ≥0∞) • Measure.dirac k
        rw [Measure.restrict_singleton, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure])
    have hright : τ = c • ν := by
      have hm : τ.mass = c := FiniteMeasure.restrict_mass μ _
      simpa only [hm] using τ.self_eq_mass_smul_normalize
    have hd : diracF k ∈ base := (diracProba k).mass_toFiniteMeasure
    have hn : ν ∈ base := τ.normalize.mass_toFiniteMeasure
    refine ⟨k, hxt _ hd _ hn ⟨a, c, hk, hc, hac, ?_⟩⟩
    rwa [← hleft, ← hright]
  · rintro ⟨k, rfl⟩
    refine ⟨(diracProba k).mass_toFiniteMeasure, ?_⟩
    rintro μ hμ ν hν ⟨a, c, ha, _, hac, hblend⟩
    apply dirac_of_base_singleton hμ (k := k)
    have he := congrArg (fun τ : FiniteMeasure K ↦ τ {k}) hblend
    have hd : diracF k {k} = 1 := by
      apply ENNReal.coe_injective
      rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, diracF_measure,
        Measure.dirac_apply_of_mem (mem_singleton k), ENNReal.coe_one]
    have he' : a * μ {k} + c * ν {k} = 1 := by
      simpa only [FiniteMeasure.coeFn_add, Pi.add_apply, FiniteMeasure.smul_apply, smul_eq_mul, hd]
        using he
    by_contra hne
    have hx := lt_of_le_of_ne (singleton_le_of_mem_base hμ k) hne
    have hy := singleton_le_of_mem_base hν k
    have hlt : a * μ {k} + c * ν {k} < a * 1 + c * 1 :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha) (mul_le_mul_of_nonneg_left hy (by positivity))
    rw [he', mul_one, mul_one, hac] at hlt
    exact (lt_irrefl _ hlt)

lemma extreme_image {U V : Type*} [AddCommMonoid U] [AddCommMonoid V]
    [Module ℝ≥0 U] [Module ℝ≥0 V] (T : U →ₗ[ℝ≥0] V) (hT : Function.Injective T)
    (s : Set U) : (T '' s).extremePoints ℝ≥0 = T '' (s.extremePoints ℝ≥0) := by
  ext v
  simp only [mem_extremePoints_iff_left, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, he⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rintro y hy z hz ⟨a, c, ha, hc, hac, rfl⟩
    apply hT
    exact he _ ⟨_, hy, rfl⟩ _ ⟨_, hz, rfl⟩
      ⟨a, c, ha, hc, hac, by simp only [map_add, map_smul]⟩
  · rintro ⟨x, ⟨hx, he⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ ⟨a, c, ha, hc, hac, hh⟩
    apply congrArg T
    exact he y hy z hz ⟨a, c, ha, hc, hac, hT (by simpa only [map_add, map_smul] using hh)⟩

abbrev exampleSimplex : Set (FiniteMeasure X) := range b

lemma exampleSimplex_image : exampleSimplex = bLinear '' base := by
  rw [base_range, ← range_comp]
  rfl

lemma exampleSimplex_convex : Convex ℝ≥0 exampleSimplex := by
  rw [exampleSimplex_image]
  exact base_convex.linear_image bLinear

abbrev exampleExtremes : Set (FiniteMeasure X) := exampleSimplex.extremePoints ℝ≥0

lemma exampleExtremes_range : exampleExtremes = range (fun k : K ↦ b (diracProba k)) := by
  change exampleSimplex.extremePoints ℝ≥0 = _
  rw [exampleSimplex_image, extreme_image bLinear bLinear_injective, base_extremes, ← range_comp]
  rfl

noncomputable def extremeHomeomorph : K ≃ₜ exampleExtremes :=
  (b_embedding.comp isEmbedding_diracProba).toHomeomorph.trans
    (Homeomorph.setCongr exampleExtremes_range.symm)

lemma extremeHomeomorph_apply (k : K) :
    (extremeHomeomorph k : FiniteMeasure X) = b (diracProba k) := rfl

lemma example_barycenter :
    letI : MeasurableSpace exampleExtremes := borel exampleExtremes
    letI : BorelSpace exampleExtremes := ⟨rfl⟩
    ∃ r : C(ProbabilityMeasure exampleExtremes, exampleSimplex), Function.Injective r ∧
      ∀ (ρ : ProbabilityMeasure exampleExtremes) (A : Set X), MeasurableSet A →
        ((r ρ).1 : Measure X) A =
          ∫⁻ ν : exampleExtremes, (ν.1 : Measure X) A ∂(ρ : Measure exampleExtremes) := by
  letI : MeasurableSpace exampleExtremes := borel exampleExtremes
  letI : BorelSpace exampleExtremes := ⟨rfl⟩
  let u := extremeHomeomorph
  let v (ρ : ProbabilityMeasure exampleExtremes) : ProbabilityMeasure K :=
    ρ.map u.symm.continuous.measurable.aemeasurable
  have hv : Continuous v := ProbabilityMeasure.continuous_map u.symm.continuous
  have hvi : Function.Injective v := by
    intro ρ η h
    apply ProbabilityMeasure.toMeasure_injective
    exact u.symm.toMeasurableEquiv.measurableEmbedding.map_injective
      (congrArg ProbabilityMeasure.toMeasure h)
  refine ⟨⟨fun ρ ↦ b_embedding.toHomeomorph (v ρ), b_embedding.toHomeomorph.continuous.comp hv⟩,
    b_embedding.toHomeomorph.injective.comp hvi, ?_⟩
  intro ρ A hA
  change (b (v ρ) : Measure X) A = _
  rw [b_measure_apply (v ρ) hA]
  change (∫⁻ k, mixKernel k (slice ⁻¹' A) ∂(Measure.map u.symm (ρ : Measure exampleExtremes))) = _
  have hm := slice_closedEmbedding.continuous.measurable hA
  rw [lintegral_map (mixKernel.measurable_coe hm) u.symm.continuous.measurable]
  apply lintegral_congr
  intro ν
  have hν : ν.1 = b (diracProba (u.symm ν)) := by
    rw [← extremeHomeomorph_apply]
    exact congrArg Subtype.val (u.apply_symm_apply ν).symm
  rw [hν, b_dirac_measure, Measure.map_apply slice_closedEmbedding.continuous.measurable hA]

noncomputable def exampleFunction (μ : FiniteMeasure X) : ℝ := by
  classical
  exact if h : μ ∈ exampleSimplex then
    ∫ k, value k ∂(b_embedding.toHomeomorph.symm ⟨μ, h⟩ : Measure K)
  else 0

lemma exampleFunction_b (μ : ProbabilityMeasure K) :
    exampleFunction (b μ) = ∫ k, value k ∂(μ : Measure K) := by
  rw [exampleFunction, dif_pos (mem_range_self μ), b_embedding.toHomeomorph_symm_apply]

lemma exampleFunction_dirac (k : K) : exampleFunction (b (diracProba k)) = value k := by
  rw [exampleFunction_b]
  exact integral_dirac _ _

lemma exampleFunction_continuousOn : ContinuousOn exampleFunction exampleSimplex := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h := (ProbabilityMeasure.continuous_integral_continuousMap value).comp
    b_embedding.toHomeomorph.symm.continuous
  convert h using 1
  ext μ
  simp only [Set.domRestrict_apply, exampleFunction, dif_pos μ.2, Function.comp_apply]

lemma exampleFunction_affine {x y : FiniteMeasure X} (hx : x ∈ exampleSimplex)
    (hy : y ∈ exampleSimplex) (a c : ℝ≥0) (hac : a + c = 1) :
    exampleFunction (a • x + c • y) = a • exampleFunction x + c • exampleFunction y := by
  obtain ⟨μ, rfl⟩ := hx
  obtain ⟨ν, rfl⟩ := hy
  have ht : a • μ.toFiniteMeasure + c • ν.toFiniteMeasure ∈ base :=
    base_convex (μ.mass_toFiniteMeasure) (ν.mass_toFiniteMeasure) (by positivity) (by positivity) hac
  rw [base_range] at ht
  obtain ⟨τ, hτ⟩ := ht
  have hb : b τ = a • b μ + c • b ν := by
    rw [b, hτ, map_add, map_smul, map_smul]
    rfl
  have hm : (τ : Measure K) = a • (μ : Measure K) + c • (ν : Measure K) := by
    change (τ.toFiniteMeasure : Measure K) = _
    rw [hτ, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul]
    rfl
  have hint (σ : ProbabilityMeasure K) : Integrable (fun k ↦ value k) (σ : Measure K) :=
    value.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hb, exampleFunction_b, exampleFunction_b, exampleFunction_b, hm,
    integral_add_measure (hint μ).smul_measure_nnreal (hint ν).smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]

abbrev regularProbabilities : Set (FiniteMeasure X) :=
  {μ | IsProbabilityMeasure (μ : Measure X) ∧ (μ : Measure X).Regular}

lemma exampleSimplex_subset : exampleSimplex ⊆ regularProbabilities := by
  rintro _ ⟨μ, rfl⟩
  exact ⟨b_probability μ, b_regular μ⟩

lemma slice_dirac_mem (k : K) : diracF (slice k) ∈ regularProbabilities := by
  change IsProbabilityMeasure (diracF (slice k) : Measure X) ∧
    (diracF (slice k) : Measure X).Regular
  constructor
  · rw [diracF_measure]
    infer_instance
  · rw [← push_dirac, FiniteMeasure.toMeasure_map]
    haveI := Measure.InnerRegular.map_of_continuous
      (μ := (diracF k : Measure K)) slice_closedEmbedding.continuous
    infer_instance

lemma no_extension : ¬ ∃ G : FiniteMeasure X → ℝ,
    ContinuousOn G regularProbabilities ∧ ConvexOn ℝ≥0 regularProbabilities G ∧
    ConcaveOn ℝ≥0 regularProbabilities G ∧ EqOn G exampleFunction exampleSimplex := by
  rintro ⟨G, hG, hcv, hcc, hagree⟩
  have hon (k : K) : G (b (diracProba k)) = value k :=
    (hagree (mem_range_self (diracProba k))).trans (exampleFunction_dirac k)
  have hinfty : G (diracF (slice OnePoint.infty)) = 0 := by
    simpa only [b_dirac, weight_infty, tsub_zero, one_smul, zero_smul, add_zero, value_infty]
      using hon OnePoint.infty
  have hG_nat (n : ℕ) : G (diracF (slice (n : K))) = (n : ℝ) + 2 := by
    let k : K := n
    have h := hon k
    have h₁ := hcv.2 (slice_dirac_mem OnePoint.infty) (slice_dirac_mem k)
      (show 0 ≤ 1 - weight k from zero_le) (show 0 ≤ weight k from zero_le) (weight_sum k)
    have h₂ := hcc.2 (slice_dirac_mem OnePoint.infty) (slice_dirac_mem k)
      (show 0 ≤ 1 - weight k from zero_le) (show 0 ≤ weight k from zero_le) (weight_sum k)
    have ha := le_antisymm h₁ h₂
    rw [← b_dirac, h, hinfty, smul_zero, zero_add] at ha
    change value k = (weight k : ℝ) * G (diracF (slice k)) at ha
    rw [weight_cast] at ha
    change (((n : ℝ) + 2)⁻¹ : ℝ) = ((n : ℝ) + 2)⁻¹ ^ 2 * G (diracF (slice k)) at ha
    have hp : 0 < (n : ℝ) + 2 := by positivity
    field_simp [hp.ne'] at ha
    linarith
  have hdir : Continuous (fun k : K ↦ diracF (slice k)) :=
    continuous_diracF.comp slice_closedEmbedding.continuous
  have hgcont : Continuous (fun k : K ↦ G (diracF (slice k))) :=
    by
      rw [← continuousOn_univ]
      exact hG.comp hdir.continuousOn (fun k _ ↦ slice_dirac_mem k)
  obtain ⟨M, hM⟩ := (isCompact_range hgcont).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hbound := hM (mem_range_self (n : K))
  rw [hG_nat] at hbound
  linarith

lemma exampleSimplex_compact : IsCompact exampleSimplex :=
  isCompact_range b_embedding.continuous

lemma exampleExtremes_compact : IsCompact exampleExtremes := by
  rw [exampleExtremes_range]
  exact isCompact_range (b_embedding.continuous.comp continuous_diracProba)

lemma exampleFunction_convexOn : ConvexOn ℝ≥0 exampleSimplex exampleFunction := by
  refine ⟨exampleSimplex_convex, ?_⟩
  intro x hx y hy a c _ _ hac
  exact (exampleFunction_affine hx hy a c hac).le

lemma exampleFunction_concaveOn : ConcaveOn ℝ≥0 exampleSimplex exampleFunction := by
  refine ⟨exampleSimplex_convex, ?_⟩
  intro x hx y hy a c _ _ hac
  exact (exampleFunction_affine hx hy a c hac).ge

end OMA.S_mo_65867

open OMA.S_mo_65867 in
theorem OMA.solution : type_of% @OMA.S_mo_65867.main := by
  exact ⟨inferInstance, inferInstance, example_not_metrizable, exampleSimplex, exampleFunction,
    exampleSimplex_subset, exampleSimplex_compact, exampleSimplex_convex,
    exampleExtremes_compact, example_barycenter, exampleFunction_continuousOn,
    exampleFunction_convexOn, exampleFunction_concaveOn, no_extension⟩
