import OMAStatements.S_mo_397016

open OMA.S_mo_397016

namespace OMA.P397016

variable {X : Type} [MetricSpace X] [CompactSpace X]

lemma exists_op (δ : ℝ) (hδ : 0 < δ) :
    ∃ U : BoundedContinuousFunction X ℝ →L[ℝ] BoundedContinuousFunction X ℝ,
      Module.Finite ℝ (LinearMap.range (U : BoundedContinuousFunction X ℝ →ₗ[ℝ]
        BoundedContinuousFunction X ℝ)) ∧
      (∀ g, ‖U g‖ ≤ ‖g‖) ∧
      ∀ (f : BoundedContinuousFunction X ℝ) (η : ℝ), 0 ≤ η →
        (∀ x y, dist x y < δ → |f x - f y| ≤ η) → ‖f - U f‖ ≤ η := by
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) hδ
  set s : Finset X := ht.toFinset with hs
  have hcov' : ∀ x : X, ∃ i ∈ s, dist x i < δ := by
    intro x
    have := hcov (Set.mem_univ x)
    simp only [Set.mem_iUnion, Metric.mem_ball] at this
    obtain ⟨i, hi, h⟩ := this
    exact ⟨i, by simpa [hs] using hi, h⟩
  let w : X → X → ℝ := fun i x => max 0 (δ - dist x i)
  have hw_cont : ∀ i, Continuous (w i) := fun i => by
    unfold w; fun_prop
  let S : X → ℝ := fun x => ∑ i ∈ s, w i x
  have hS_cont : Continuous S := continuous_finsetSum _ (fun i _ => hw_cont i)
  have hS_pos : ∀ x, 0 < S x := by
    intro x
    obtain ⟨i, hi, h⟩ := hcov' x
    refine Finset.sum_pos' (fun j _ => le_max_left _ _) ⟨i, hi, ?_⟩
    have : 0 < δ - dist x i := by linarith
    exact lt_max_of_lt_right this
  have hφ_cont : ∀ i, Continuous (fun x => w i x / S x) := fun i =>
    (hw_cont i).div hS_cont (fun x => (hS_pos x).ne')
  let φ : X → BoundedContinuousFunction X ℝ := fun i =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => w i x / S x, hφ_cont i⟩
  have hφ_apply : ∀ i x, φ i x = w i x / S x := fun i x => rfl
  have hφ_nonneg : ∀ i x, 0 ≤ φ i x := fun i x => by
    rw [hφ_apply]; exact div_nonneg (le_max_left _ _) (hS_pos x).le
  have hφ_sum : ∀ x, ∑ i ∈ s, φ i x = 1 := fun x => by
    simp only [hφ_apply]
    rw [← Finset.sum_div]
    exact div_self (hS_pos x).ne'
  have hφ_supp : ∀ i x, φ i x ≠ 0 → dist x i < δ := by
    intro i x h
    by_contra hlt
    push Not at hlt
    apply h
    rw [hφ_apply]
    have : w i x = 0 := by
      show max 0 (δ - dist x i) = 0
      exact max_eq_left (by linarith)
    rw [this, zero_div]
  let U : BoundedContinuousFunction X ℝ →L[ℝ] BoundedContinuousFunction X ℝ :=
    ∑ i ∈ s, (BoundedContinuousFunction.evalCLM ℝ i).smulRight (φ i)
  have hU_apply : ∀ g x, U g x = ∑ i ∈ s, g i * φ i x := by
    intro g x
    have : U g = ∑ i ∈ s, g i • φ i := by
      simp [U]
    rw [this]
    simp
  refine ⟨U, ?_, ?_, ?_⟩
  · have hle : LinearMap.range (U : BoundedContinuousFunction X ℝ →ₗ[ℝ]
        BoundedContinuousFunction X ℝ) ≤ Submodule.span ℝ (φ '' (s : Set X)) := by
      rintro _ ⟨g, rfl⟩
      have : U g = ∑ i ∈ s, g i • φ i := by
        simp [U]
      show U g ∈ _
      rw [this]
      exact Submodule.sum_mem _ (fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
    have : Module.Finite ℝ (Submodule.span ℝ (φ '' (s : Set X))) :=
      Module.Finite.span_of_finite ℝ ((s.finite_toSet).image φ)
    exact Submodule.finiteDimensional_of_le hle
  · intro g
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 (fun x => ?_)
    rw [hU_apply, Real.norm_eq_abs]
    calc |∑ i ∈ s, g i * φ i x| ≤ ∑ i ∈ s, |g i * φ i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, ‖g‖ * φ i x := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hφ_nonneg i x)]
        exact mul_le_mul_of_nonneg_right (by simpa using g.norm_coe_le_norm i) (hφ_nonneg i x)
      _ = ‖g‖ := by rw [← Finset.mul_sum, hφ_sum, mul_one]
  · intro f η hη hf
    refine (BoundedContinuousFunction.norm_le hη).2 (fun x => ?_)
    have key : (f - U f) x = ∑ i ∈ s, φ i x * (f x - f i) := by
      rw [BoundedContinuousFunction.sub_apply, hU_apply]
      have : ∑ i ∈ s, φ i x * (f x - f i) = f x * ∑ i ∈ s, φ i x - ∑ i ∈ s, f i * φ i x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      rw [this, hφ_sum, mul_one]
    rw [key, Real.norm_eq_abs]
    calc |∑ i ∈ s, φ i x * (f x - f i)| ≤ ∑ i ∈ s, |φ i x * (f x - f i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, φ i x * η := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        by_cases h0 : φ i x = 0
        · simp [h0]
        · rw [abs_mul, abs_of_nonneg (hφ_nonneg i x)]
          exact mul_le_mul_of_nonneg_left (hf x i (hφ_supp i x h0)) (hφ_nonneg i x)
      _ = η := by rw [← Finset.sum_mul, hφ_sum, one_mul]

lemma common_delta (η : ℝ) (hη : 0 < η) (t : Set (BoundedContinuousFunction X ℝ)) (ht : t.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ t, ∀ x y : X, dist x y < δ → |g x - g y| ≤ η := by
  induction t, ht using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun g hg => absurd hg (Set.notMem_empty g)⟩
  | @insert a t' _ _ ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih
    have hu : UniformContinuous a := CompactSpace.uniformContinuous_of_continuous a.continuous
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.uniformContinuous_iff.1 hu η hη
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro g hg x y hxy
    rcases hg with rfl | hg
    · have := h₂ (lt_of_lt_of_le hxy (min_le_right _ _))
      rw [Real.dist_eq] at this
      exact this.le
    · exact h₁ g hg x y (lt_of_lt_of_le hxy (min_le_left _ _))

lemma approx (K : Set (BoundedContinuousFunction X ℝ)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : BoundedContinuousFunction X ℝ →L[ℝ] BoundedContinuousFunction X ℝ,
      Module.Finite ℝ (LinearMap.range (U : BoundedContinuousFunction X ℝ →ₗ[ℝ]
        BoundedContinuousFunction X ℝ)) ∧ ∀ f ∈ K, ‖f - U f‖ ≤ ε := by
  obtain ⟨t, htK, ht, hcov⟩ := finite_cover_balls_of_compact hK (show 0 < ε / 4 by positivity)
  obtain ⟨δ, hδ, hδt⟩ := common_delta (ε / 4) (by positivity) t ht
  obtain ⟨U, hfin, hnorm, hosc⟩ := exists_op (X := X) δ hδ
  refine ⟨U, hfin, fun f hf => ?_⟩
  have := hcov hf
  simp only [Set.mem_iUnion, Metric.mem_ball] at this
  obtain ⟨g, hg, hfg⟩ := this
  have h1 : ‖g - U g‖ ≤ ε / 4 := hosc g (ε / 4) (by positivity) (hδt g hg)
  have h2 : ‖U (g - f)‖ ≤ ‖g - f‖ := hnorm _
  have h3 : ‖f - g‖ < ε / 4 := by rwa [dist_eq_norm] at hfg
  have h4 : ‖g - f‖ = ‖f - g‖ := norm_sub_rev _ _
  have e : f - U f = (f - g) + (g - U g) + U (g - f) := by
    rw [map_sub]; abel
  calc ‖f - U f‖ = ‖(f - g) + (g - U g) + U (g - f)‖ := by rw [e]
    _ ≤ ‖f - g‖ + ‖g - U g‖ + ‖U (g - f)‖ := norm_add₃_le
    _ ≤ ε := by linarith

lemma ap_of_compact : HasAP (BoundedContinuousFunction X ℝ) := by
  intro K hK
  have h : ∀ n : ℕ, ∃ U : BoundedContinuousFunction X ℝ →L[ℝ] BoundedContinuousFunction X ℝ,
      Module.Finite ℝ (LinearMap.range (U : BoundedContinuousFunction X ℝ →ₗ[ℝ]
        BoundedContinuousFunction X ℝ)) ∧ ∀ f ∈ K, ‖f - U f‖ ≤ 1 / ((n : ℝ) + 1) :=
    fun n => approx K hK _ (by positivity)
  choose U hU1 hU2 using h
  refine ⟨U, hU1, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn f hf => ?_⟩
  refine (hU2 n f hf).trans ?_
  refine le_trans ?_ hN.le
  apply one_div_le_one_div_of_le (by positivity)
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end OMA.P397016

namespace OMA.PLp

open Filter Topology

lemma ap_of_contractions {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : ℕ → E →L[ℝ] E)
    (hfin : ∀ n, Module.Finite ℝ (LinearMap.range (U n : E →ₗ[ℝ] E)))
    (hnorm : ∀ n f, ‖U n f‖ ≤ ‖f‖) (D : Set E) (hD : Dense D)
    (hconv : ∀ g ∈ D, Tendsto (fun n => U n g) atTop (𝓝 g)) : HasAP E := by
  have hall : ∀ f, Tendsto (fun n => U n f) atTop (𝓝 f) := by
    intro f
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨g, hgD, hfg⟩ := hD.exists_dist_lt f (show 0 < ε / 3 by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hconv g hgD) (ε / 3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 : ‖U n (g - f)‖ ≤ ‖g - f‖ := hnorm n _
    rw [dist_eq_norm] at h1 hfg ⊢
    have e : U n f - f = (U n g - g) - U n (g - f) + (g - f) := by
      rw [map_sub]; abel
    calc ‖U n f - f‖ = ‖(U n g - g) - U n (g - f) + (g - f)‖ := by rw [e]
      _ ≤ ‖U n g - g‖ + ‖U n (g - f)‖ + ‖g - f‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
      _ < ε := by
        have : ‖g - f‖ = ‖f - g‖ := norm_sub_rev _ _
        linarith
  intro K hK
  refine ⟨U, hfin, fun ε hε => ?_⟩
  obtain ⟨t, htK, ht, hcov⟩ := finite_cover_balls_of_compact hK (show 0 < ε / 3 by positivity)
  have hev : ∀ᶠ n in atTop, ∀ g ∈ t, dist (U n g) g < ε / 3 := by
    rw [Filter.eventually_all_finite ht]
    intro g _
    exact (Metric.tendsto_nhds.1 (hall g)) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N, fun n hn f hf => ?_⟩
  have := hcov hf
  simp only [Set.mem_iUnion, Metric.mem_ball] at this
  obtain ⟨g, hg, hfg⟩ := this
  have h1 := hN n hn g hg
  have h2 : ‖U n (g - f)‖ ≤ ‖g - f‖ := hnorm n _
  rw [dist_eq_norm] at h1 hfg
  have e : f - U n f = (f - g) + (g - U n g) + U n (g - f) := by
    rw [map_sub]; abel
  calc ‖f - U n f‖ = ‖(f - g) + (g - U n g) + U n (g - f)‖ := by rw [e]
    _ ≤ ‖f - g‖ + ‖g - U n g‖ + ‖U n (g - f)‖ := norm_add₃_le
    _ ≤ ε := by
      have a1 : ‖g - f‖ = ‖f - g‖ := norm_sub_rev _ _
      have a2 : ‖g - U n g‖ = ‖U n g - g‖ := norm_sub_rev _ _
      linarith

end OMA.PLp

namespace OMA.PLp

open MeasureTheory ENNReal

lemma cell_jensen {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {f : α → ℝ} (hf : MemLp f p μ)
    (A : Set α) :
    ‖(∫ x in A, f x ∂μ) / (μ A).toReal‖ₑ ^ p.toReal * μ A ≤ ∫⁻ x in A, ‖f x‖ₑ ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp hp1
    simpa using this
  have hqpos : 0 < p.toReal := lt_of_lt_of_le one_pos hq1
  set m := μ A with hm
  have hmtop : m ≠ ⊤ := measure_ne_top μ A
  by_cases hm0 : m = 0
  · simp [hm0]
  set q := p.toReal with hq
  set a := ‖∫ x in A, f x ∂μ‖ₑ with ha
  have hfν : MemLp f p (μ.restrict A) := hf.restrict A
  have h1 : a ≤ eLpNorm f 1 (μ.restrict A) := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact enorm_integral_le_lintegral_enorm _
  have h2 : eLpNorm f 1 (μ.restrict A) ≤
      eLpNorm f p (μ.restrict A) * (μ.restrict A) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hfν.aestronglyMeasurable
  rw [Measure.restrict_apply_univ] at h2
  set J := eLpNorm f p (μ.restrict A) with hJ
  have hJq : J ^ q = ∫⁻ x in A, ‖f x‖ₑ ^ q ∂μ := by
    rw [hJ, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp, ← ENNReal.rpow_mul]
    have : 1 / q * q = 1 := by field_simp
    rw [this, ENNReal.rpow_one]
  have hcenorm : ‖(∫ x in A, f x ∂μ) / (μ A).toReal‖ₑ = a / m := by
    have hpos : 0 < (μ A).toReal := ENNReal.toReal_pos hm0 hmtop
    rw [div_eq_mul_inv, enorm_mul, enorm_inv hpos.ne', Real.enorm_eq_ofReal hpos.le,
      ENNReal.ofReal_toReal hmtop, ha, ← div_eq_mul_inv]
  rw [hcenorm, ← hJq]
  have h3 : a ≤ J * m ^ (1 - 1 / q) := by
    have := h1.trans h2
    simpa using this
  have h4 : a / m * m ^ (1 / q) ≤ J := by
    have hm1 : m ^ (1 - 1 / q) * m ^ (1 / q) = m := by
      rw [← ENNReal.rpow_add _ _ hm0 hmtop]; simp
    calc a / m * m ^ (1 / q) = a * m ^ (1 / q) / m := by
          simp only [div_eq_mul_inv]; ring
      _ ≤ J * m ^ (1 - 1 / q) * m ^ (1 / q) / m := by gcongr
      _ = J := by
          rw [mul_assoc, hm1]
          exact ENNReal.mul_div_cancel_right hm0 hmtop
  calc (a / m) ^ q * m = ((a / m) * m ^ (1 / q)) ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqpos.le, ← ENNReal.rpow_mul]
        have : 1 / q * q = 1 := by field_simp
        rw [this, ENNReal.rpow_one]
    _ ≤ J ^ q := ENNReal.rpow_le_rpow h4 hqpos.le

end OMA.PLp

namespace OMA.PLp

open MeasureTheory ENNReal

lemma exists_holder_conj (p : ℝ≥0∞) (hp1 : 1 ≤ p) :
    ∃ q : ℝ≥0∞, ENNReal.HolderConjugate p q ∧ 1 ≤ q := by
  refine ⟨(1 - p⁻¹)⁻¹, ?_, ?_⟩
  · rw [ENNReal.holderConjugate_iff, inv_inv]
    exact add_tsub_cancel_of_le (ENNReal.inv_le_one.2 hp1)
  · rw [ENNReal.one_le_inv]
    exact tsub_le_self

lemma exists_cellInt {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Set α} (hA : MeasurableSet A) :
    ∃ T : Lp ℝ p μ →L[ℝ] ℝ, ∀ f, T f = ∫ x in A, f x ∂μ := by
  obtain ⟨q, hq, hq1⟩ := exists_holder_conj p (Fact.out)
  have : Fact (1 ≤ q) := ⟨hq1⟩
  let g : Lp ℝ q μ := indicatorConstLp q hA (measure_ne_top μ A) (1 : ℝ)
  refine ⟨(ContinuousLinearMap.apply ℝ ℝ g).comp
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q), fun f => ?_⟩
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.apply_apply]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  have hg : (g : α → ℝ) =ᵐ[μ] A.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  rw [← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hx
  simp only [ContinuousLinearMap.mul_apply', hx]
  by_cases h : x ∈ A <;> simp [h]

lemma coeFn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (S : Finset ι) (h : ι → Lp ℝ p μ) :
    ⇑(∑ i ∈ S, h i) =ᵐ[μ] fun x => ∑ i ∈ S, h i x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx
    simpa using hx
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (h a) (∑ i ∈ S, h i), ih] with x h1 h2
    rw [h1]
    simp only [Pi.add_apply]
    rw [h2]
    rw [Finset.sum_insert ha]

end OMA.PLp

namespace OMA.PLp

open MeasureTheory ENNReal

lemma pointwise_enorm_rpow {α ι : Type*} (S : Finset ι) (cell : ι → Set α)
    (hd : (S : Set ι).PairwiseDisjoint cell) (c : ι → ℝ) {q : ℝ} (hq : 0 < q) (x : α) :
    ‖∑ i ∈ S, (cell i).indicator (fun _ => c i) x‖ₑ ^ q
      = ∑ i ∈ S, (cell i).indicator (fun _ => ‖c i‖ₑ ^ q) x := by
  classical
  by_cases h : ∃ j ∈ S, x ∈ cell j
  · obtain ⟨j, hj, hxj⟩ := h
    have hother : ∀ i ∈ S, i ≠ j → x ∉ cell i := by
      intro i hi hij hxi
      exact Set.disjoint_left.1 (hd hi hj hij) hxi |>.elim hxj
    have e1 : ∑ i ∈ S, (cell i).indicator (fun _ => c i) x = c j := by
      rw [Finset.sum_eq_single_of_mem j hj (fun i hi hij =>
        Set.indicator_of_notMem (hother i hi hij) _)]
      exact Set.indicator_of_mem hxj _
    have e2 : ∑ i ∈ S, (cell i).indicator (fun _ => ‖c i‖ₑ ^ q) x = ‖c j‖ₑ ^ q := by
      rw [Finset.sum_eq_single_of_mem j hj (fun i hi hij =>
        Set.indicator_of_notMem (hother i hi hij) _)]
      exact Set.indicator_of_mem hxj _
    rw [e1, e2]
  · push Not at h
    have : ∀ i ∈ S, x ∉ cell i := h
    have e1 : ∑ i ∈ S, (cell i).indicator (fun _ => c i) x = 0 :=
      Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem (this i hi) _)
    have e2 : ∑ i ∈ S, (cell i).indicator (fun _ => ‖c i‖ₑ ^ q) x = 0 :=
      Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem (this i hi) _)
    rw [e1, e2]
    simp [hq]

end OMA.PLp

namespace OMA.PLp

open MeasureTheory ENNReal

lemma eLpNorm_cells_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (S : Finset ι) (cell : ι → Set α)
    (hm : ∀ i, MeasurableSet (cell i)) (hd : (S : Set ι).PairwiseDisjoint cell)
    {f : α → ℝ} (hf : MemLp f p μ) :
    eLpNorm (fun x => ∑ i ∈ S, (cell i).indicator
        (fun _ => (∫ y in cell i, f y ∂μ) / (μ (cell i)).toReal) x) p μ ≤ eLpNorm f p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp hp1
    simpa using this
  have hqpos : 0 < p.toReal := lt_of_lt_of_le one_pos hq1
  set q := p.toReal with hq
  set c : ι → ℝ := fun i => (∫ y in cell i, f y ∂μ) / (μ (cell i)).toReal with hc
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ x, ‖∑ i ∈ S, (cell i).indicator (fun _ => c i) x‖ₑ ^ q ∂μ
      = ∫⁻ x, ∑ i ∈ S, (cell i).indicator (fun _ => ‖c i‖ₑ ^ q) x ∂μ := by
        refine lintegral_congr (fun x => ?_)
        exact pointwise_enorm_rpow S cell hd c hqpos x
    _ = ∑ i ∈ S, ‖c i‖ₑ ^ q * μ (cell i) := by
        rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hm i))]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact lintegral_indicator_const (hm i) _
    _ ≤ ∑ i ∈ S, ∫⁻ x in cell i, ‖f x‖ₑ ^ q ∂μ :=
        Finset.sum_le_sum (fun i _ => cell_jensen hp1 hp hf (cell i))
    _ = ∫⁻ x in ⋃ i ∈ S, cell i, ‖f x‖ₑ ^ q ∂μ :=
        (lintegral_biUnion_finset hd (fun i _ => hm i) _).symm
    _ ≤ ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := setLIntegral_le_lintegral _ _

end OMA.PLp

namespace OMA.PLp

open MeasureTheory ENNReal

lemma exists_avgOp {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (hp : p ≠ ⊤) (S : Finset ι) (cell : ι → Set α)
    (hm : ∀ i, MeasurableSet (cell i)) (hd : (S : Set ι).PairwiseDisjoint cell) :
    ∃ E : Lp ℝ p μ →L[ℝ] Lp ℝ p μ,
      Module.Finite ℝ (LinearMap.range (E : Lp ℝ p μ →ₗ[ℝ] Lp ℝ p μ)) ∧
      (∀ f, ‖E f‖ ≤ ‖f‖) ∧
      ∀ f : Lp ℝ p μ, ⇑(E f) =ᵐ[μ] fun x => ∑ i ∈ S, (cell i).indicator
        (fun _ => (∫ y in cell i, f y ∂μ) / (μ (cell i)).toReal) x := by
  choose T hT using fun i => exists_cellInt (μ := μ) p (hm i)
  let ind : ι → Lp ℝ p μ := fun i => indicatorConstLp p (hm i) (measure_ne_top μ _) (1 : ℝ)
  let E : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
    ∑ i ∈ S, (((μ (cell i)).toReal⁻¹) • T i).smulRight (ind i)
  have hE : ∀ f, E f = ∑ i ∈ S, ((∫ y in cell i, f y ∂μ) / (μ (cell i)).toReal) • ind i := by
    intro f
    simp only [E, sum_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, hT, smul_eq_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [div_eq_inv_mul]
  have hae : ∀ f : Lp ℝ p μ, ⇑(E f) =ᵐ[μ] fun x => ∑ i ∈ S, (cell i).indicator
        (fun _ => (∫ y in cell i, f y ∂μ) / (μ (cell i)).toReal) x := by
    intro f
    rw [hE f]
    have h1 := coeFn_finset_sum (μ := μ) (p := p) S
      (fun i => ((∫ y in cell i, f y ∂μ) / (μ (cell i)).toReal) • ind i)
    have h2 : ∀ᵐ x ∂μ, ∀ i ∈ S, (((∫ y in cell i, f y ∂μ) / (μ (cell i)).toReal) • ind i) x
        = (cell i).indicator
          (fun _ => (∫ y in cell i, f y ∂μ) / (μ (cell i)).toReal) x := by
      rw [Filter.eventually_all_finset]
      intro i _
      filter_upwards [Lp.coeFn_smul ((∫ y in cell i, f y ∂μ) / (μ (cell i)).toReal) (ind i),
        (indicatorConstLp_coeFn : ⇑(ind i) =ᵐ[μ] (cell i).indicator fun _ => (1 : ℝ))] with x hx1 hx2
      rw [hx1]
      have hx2' : (ind i) x = (cell i).indicator (fun _ => (1 : ℝ)) x := hx2
      simp only [Pi.smul_apply, hx2', smul_eq_mul]
      by_cases h : x ∈ cell i <;> simp [h]
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1]
    exact Finset.sum_congr rfl hx2
  refine ⟨E, ?_, ?_, hae⟩
  · have hle : LinearMap.range (E : Lp ℝ p μ →ₗ[ℝ] Lp ℝ p μ) ≤
        Submodule.span ℝ (ind '' (S : Set ι)) := by
      rintro _ ⟨f, rfl⟩
      show E f ∈ _
      rw [hE f]
      exact Submodule.sum_mem _ (fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
    have : Module.Finite ℝ (Submodule.span ℝ (ind '' (S : Set ι))) :=
      Module.Finite.span_of_finite ℝ ((S.finite_toSet).image ind)
    exact Submodule.finiteDimensional_of_le hle
  · intro f
    have hf := Lp.memLp f
    have h := eLpNorm_cells_le (μ := μ) (Fact.out : 1 ≤ p) hp S cell hm hd hf
    have hEf : eLpNorm (E f) p μ = eLpNorm (fun x => ∑ i ∈ S, (cell i).indicator
        (fun _ => (∫ y in cell i, f y ∂μ) / (μ (cell i)).toReal) x) p μ :=
      eLpNorm_congr_ae (hae f)
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
    rw [hEf]
    exact h

end OMA.PLp

namespace OMA.PLp

open MeasureTheory ENNReal

/-- dyadic labelling of points of `R^d` by the cell of side `2^{-n}` containing them -/
noncomputable def lab (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i => ⌊(2 : ℝ) ^ n * x i⌋

lemma lab_measurable (d n : ℕ) : Measurable (lab d n) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  exact Int.measurable_floor.comp
    (measurable_const.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.measurable)

lemma lab_finite (d n : ℕ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hb : Bornology.IsBounded Ω) :
    (lab d n '' Ω).Finite := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  set N : ℤ := ⌈(2 : ℝ) ^ n * R⌉ + 1 with hN
  refine (Set.finite_Icc (fun _ : Fin d => -N) (fun _ => N)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxi : ∀ i, |x i| ≤ R := fun i => by
    have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this
    exact this.trans (hR x hx)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  constructor
  · intro i
    show -N ≤ ⌊(2 : ℝ) ^ n * x i⌋
    rw [Int.le_floor]
    have h3 : -R ≤ x i := by have := hxi i; rw [abs_le] at this; linarith
    have h4 : (2 : ℝ) ^ n * R ≤ ⌈(2 : ℝ) ^ n * R⌉ := Int.le_ceil _
    push_cast [hN]
    nlinarith
  · intro i
    show ⌊(2 : ℝ) ^ n * x i⌋ ≤ N
    have h3 : x i ≤ R := by have := hxi i; rw [abs_le] at this; linarith
    have h4 : (2 : ℝ) ^ n * R ≤ ⌈(2 : ℝ) ^ n * R⌉ := Int.le_ceil _
    have h5 : ((⌊(2 : ℝ) ^ n * x i⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * x i := Int.floor_le _
    have : ((⌊(2 : ℝ) ^ n * x i⌋ : ℤ) : ℝ) ≤ N := by
      push_cast [hN]
      nlinarith
    exact_mod_cast this

lemma lab_dist (d n : ℕ) {x y : EuclideanSpace ℝ (Fin d)} (h : lab d n x = lab d n y) :
    dist x y ≤ d * (1 / (2 : ℝ) ^ n) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hi : ∀ i, (x i - y i) ^ 2 ≤ (1 / (2 : ℝ) ^ n) ^ 2 := by
    intro i
    have h1 : ⌊(2 : ℝ) ^ n * x i⌋ = ⌊(2 : ℝ) ^ n * y i⌋ := congrFun h i
    have h3 := Int.abs_sub_lt_one_of_floor_eq_floor h1
    rw [← mul_sub, abs_mul, abs_of_pos h2] at h3
    have h4 : |x i - y i| ≤ 1 / (2 : ℝ) ^ n := by
      rw [le_div_iff₀ h2]; nlinarith
    exact sq_le_sq' (by have := abs_le.1 h4; linarith [this.1]) (abs_le.1 h4).2
  rw [EuclideanSpace.dist_eq]
  simp only [Real.dist_eq, sq_abs]
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  calc ∑ i, (x i - y i) ^ 2 ≤ ∑ _i : Fin d, (1 / (2 : ℝ) ^ n) ^ 2 := Finset.sum_le_sum (fun i _ => hi i)
    _ = d * (1 / (2 : ℝ) ^ n) ^ 2 := by simp
    _ ≤ (d * (1 / (2 : ℝ) ^ n)) ^ 2 := by
      rw [mul_pow]
      have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · simp [h0]
        · have : (1 : ℝ) ≤ d := by exact_mod_cast h0
          nlinarith
      have hp : (0 : ℝ) ≤ (1 / (2 : ℝ) ^ n) ^ 2 := by positivity
      nlinarith

end OMA.PLp

namespace OMA.PLp

open MeasureTheory ENNReal

lemma avg_close {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [hp1 : Fact (1 ≤ p)] (S : Finset ι) (cell : ι → Set α)
    (hd : (S : Set ι).PairwiseDisjoint cell)
    (gL : Lp ℝ p μ) (g : α → ℝ) (hg : ⇑gL =ᵐ[μ] g) (E : Lp ℝ p μ →L[ℝ] Lp ℝ p μ)
    (hE : ⇑(E gL) =ᵐ[μ] fun x => ∑ i ∈ S, (cell i).indicator
        (fun _ => (∫ y in cell i, gL y ∂μ) / (μ (cell i)).toReal) x)
    (η : ℝ) (hη : 0 ≤ η) (hcov : ∀ᵐ x ∂μ, ∃ i ∈ S, x ∈ cell i)
    (hosc : ∀ i ∈ S, ∀ x ∈ cell i, ∀ y ∈ cell i, |g x - g y| ≤ η) :
    ‖E gL - gL‖ ≤ (μ Set.univ).toReal ^ p.toReal⁻¹ * η := by
  have hint : Integrable gL μ := (Lp.memLp gL).integrable Fact.out
  have hint' : Integrable g μ := hint.congr hg
  have hnull : ∀ᵐ x ∂μ, ∀ i ∈ S, x ∈ cell i → μ (cell i) ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro i _
    by_cases h0 : μ (cell i) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxi
      exact absurd hxi hx
    · exact Filter.Eventually.of_forall (fun _ _ => h0)
  have key : ∀ᵐ x ∂μ, ‖(E gL - gL) x‖ ≤ η := by
    filter_upwards [Lp.coeFn_sub (E gL) gL, hE, hg, hcov, hnull] with x hsub hEx hgx hcx hnx
    obtain ⟨i, hi, hxi⟩ := hcx
    have hm0 : μ (cell i) ≠ 0 := hnx i hi hxi
    have hmtop : μ (cell i) ≠ ⊤ := measure_ne_top μ _
    have hpos : 0 < (μ (cell i)).toReal := ENNReal.toReal_pos hm0 hmtop
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hEx, hgx]
    have hsum : ∑ j ∈ S, (cell j).indicator
        (fun _ => (∫ y in cell j, gL y ∂μ) / (μ (cell j)).toReal) x
        = (∫ y in cell i, gL y ∂μ) / (μ (cell i)).toReal := by
      rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => ?_)]
      · exact Set.indicator_of_mem hxi _
      · refine Set.indicator_of_notMem (fun hxj => ?_) _
        exact Set.disjoint_left.1 (hd hj hi hji) hxj hxi
    rw [hsum]
    have hI : ∫ y in cell i, gL y ∂μ = ∫ y in cell i, g y ∂μ :=
      integral_congr_ae (ae_restrict_of_ae hg)
    rw [hI]
    have h1 : ∫ y in cell i, (g y - g x) ∂μ = (∫ y in cell i, g y ∂μ) - (μ (cell i)).toReal * g x := by
      rw [integral_sub hint'.integrableOn (integrable_const _), setIntegral_const]
      simp [Measure.real]
    have h2 : ‖∫ y in cell i, (g y - g x) ∂μ‖ ≤ η * (μ (cell i)).toReal := by
      have := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := cell i) (f := fun y => g y - g x)
        (C := η) (measure_lt_top μ _) (fun y hy => by
          rw [Real.norm_eq_abs]; exact hosc i hi y hy x hxi)
      simpa [Measure.real] using this
    have h3 : (∫ y in cell i, g y ∂μ) / (μ (cell i)).toReal - g x
        = (∫ y in cell i, (g y - g x) ∂μ) / (μ (cell i)).toReal := by
      rw [h1]; field_simp
    rw [Real.norm_eq_abs, h3, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    simpa [Real.norm_eq_abs] using h2
  have h := eLpNorm_le_of_ae_bound (p := p) key
  rw [Lp.norm_def]
  have hf : eLpNorm (⇑(E gL - gL)) p μ ≤ μ Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal η := h
  have := ENNReal.toReal_mono (by
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by simp) (measure_ne_top μ _))
      ENNReal.ofReal_ne_top) hf
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hη] at this

end OMA.PLp

namespace OMA.PLp

open MeasureTheory ENNReal
open scoped ContDiff

theorem lp_ap (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    HasAP (Lp ℝ p (volume.restrict Ω)) := by
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω with hμ
  have hfin : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  let S : ℕ → Finset (Fin d → ℤ) := fun n => (lab_finite d n hb).toFinset
  let cell : ℕ → (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) := fun n k => lab d n ⁻¹' {k}
  have hcm : ∀ n k, MeasurableSet (cell n k) := fun n k =>
    lab_measurable d n (measurableSet_singleton k)
  have hcd : ∀ n, ((S n : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)).PairwiseDisjoint (cell n) := by
    intro n k _ k' _ hne
    exact (Set.disjoint_singleton.2 hne).preimage _
  have hex : ∀ n, ∃ E : Lp ℝ p μ →L[ℝ] Lp ℝ p μ,
      Module.Finite ℝ (LinearMap.range (E : Lp ℝ p μ →ₗ[ℝ] Lp ℝ p μ)) ∧
      (∀ f, ‖E f‖ ≤ ‖f‖) ∧
      ∀ f : Lp ℝ p μ, ⇑(E f) =ᵐ[μ] fun x => ∑ i ∈ S n, (cell n i).indicator
        (fun _ => (∫ y in cell n i, f y ∂μ) / (μ (cell n i)).toReal) x :=
    fun n => exists_avgOp hp (S n) (cell n) (hcm n) (hcd n)
  choose E hEfin hEnorm hEae using hex
  have hD := Lp.dense_hasCompactSupport_contDiff (μ := μ) (F := ℝ) hp
  refine ap_of_contractions E hEfin hEnorm _ hD ?_
  rintro gL ⟨g, hgL, hgc, hgd⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := (μ Set.univ).toReal ^ p.toReal⁻¹ with hC
  have hC0 : 0 ≤ C := by positivity
  set η : ℝ := ε / (2 * (C + 1)) with hη
  have hηpos : 0 < η := by positivity
  have hcont : Continuous g := hgd.continuous
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hcont) η hηpos
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (d + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have hsmall : (d : ℝ) * (1 / (2 : ℝ) ^ n) < δ := by
    have h1 : (1 / (2 : ℝ) ^ n) ≤ (1 / 2 : ℝ) ^ N := by
      rw [one_div, ← inv_pow, ← one_div]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h2 : (d : ℝ) * (1 / (2 : ℝ) ^ n) ≤ (d : ℝ) * (1 / 2 : ℝ) ^ N :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (1 / 2 : ℝ) ^ N < δ / (d + 1) := hN
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith [(by positivity : (0 : ℝ) ≤ d), (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ N)]
  have hcov : ∀ᵐ x ∂μ, ∃ k ∈ S n, x ∈ cell n k := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    refine ⟨lab d n x, ?_, rfl⟩
    exact (Set.Finite.mem_toFinset _).2 ⟨x, hx, rfl⟩
  have hosc : ∀ k ∈ S n, ∀ x ∈ cell n k, ∀ y ∈ cell n k, |g x - g y| ≤ η := by
    intro k _ x hx y hy
    have hxy : lab d n x = lab d n y := by
      have h1 : lab d n x = k := hx
      have h2 : lab d n y = k := hy
      rw [h1, h2]
    have hdist : dist x y < δ := lt_of_le_of_lt (lab_dist d n hxy) hsmall
    have := hδg hdist
    rw [Real.dist_eq] at this
    exact this.le
  have hclose := avg_close (μ := μ) (S n) (cell n) (hcd n) gL g hgL (E n) (hEae n gL)
    η hηpos.le hcov hosc
  rw [dist_eq_norm]
  refine lt_of_le_of_lt hclose ?_
  rw [hη]
  have : C * (ε / (2 * (C + 1))) = ε * (C / (2 * (C + 1))) := by ring
  rw [this]
  have h4 : C / (2 * (C + 1)) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  nlinarith

end OMA.PLp

theorem OMA.solution : type_of% @OMA.S_mo_397016.main := by
  intro d Ω hΩ hb
  refine ⟨?_, fun p _ hp => ?_⟩
  · have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 (hb.isCompact_closure)
    exact OMA.P397016.ap_of_compact
  · exact OMA.PLp.lp_ap d Ω hΩ hb p hp
