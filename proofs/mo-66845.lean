import OMAStatements.S_mo_66845
import Mathlib

namespace OMA.X_mo_66845
open OMA.S_mo_66845 MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable instance instMS : MeasurableSpace Circle := borel Circle
instance instBS : BorelSpace Circle := ⟨rfl⟩

lemma spin_abs (z : Circle) : |spin z| ≤ 1 := by
  unfold spin
  calc |(z : ℂ).re| ≤ ‖(z : ℂ)‖ := Complex.abs_re_le_norm _
    _ = 1 := Circle.norm_coe z

lemma weight_ge (z : Circle) : 1 / 2 ≤ weight z := by
  have := abs_le.1 (spin_abs z)
  unfold weight; linarith [this.1]

lemma weight_pos (z : Circle) : 0 < weight z := by
  linarith [weight_ge z]

lemma continuous_spin : Continuous spin := by
  unfold spin; fun_prop

lemma continuous_weight : Continuous weight := by
  unfold weight; exact continuous_const.add (continuous_spin.div_const _)

lemma log_lip_aux (a b : ℝ) (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) :
    Real.log a - Real.log b ≤ 2 * |a - b| := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  rw [← Real.log_div ha0.ne' hb0.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  have h2 : a / b - 1 = (a - b) / b := by field_simp
  have h3 : (a - b) / b ≤ |a - b| / b := by gcongr; exact le_abs_self _
  have h4 : |a - b| / b ≤ |a - b| / (1 / 2) := by gcongr
  have h5 : |a - b| / (1 / 2) = 2 * |a - b| := by ring
  linarith

lemma lip : letI : MetricSpace Config := PiCountable.metricSpace; LipschitzWith 2 potential := by
  let _ : MetricSpace Config := PiCountable.metricSpace
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := PiCountable.min_dist_le_dist_pi x y 0
  simp only [Encodable.encode_nat, pow_zero] at h
  have h1 : |Real.log (weight (x 0)) - Real.log (weight (y 0))| ≤
      2 * |weight (x 0) - weight (y 0)| := by
    rw [abs_le]
    constructor
    · have := log_lip_aux _ _ (weight_ge (y 0)) (weight_ge (x 0))
      rw [abs_sub_comm] at this; linarith
    · exact log_lip_aux _ _ (weight_ge (x 0)) (weight_ge (y 0))
  have h2 : 2 * |weight (x 0) - weight (y 0)| = |spin (x 0) - spin (y 0)| := by
    unfold weight
    rw [show 1 + spin (x 0) / 2 - (1 + spin (y 0) / 2) = (spin (x 0) - spin (y 0)) / 2 by ring,
      abs_div, abs_two]
    ring
  have h3 : |spin (x 0) - spin (y 0)| ≤ 2 := by
    have := abs_le.1 (spin_abs (x 0)); have := abs_le.1 (spin_abs (y 0))
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have h4 : |spin (x 0) - spin (y 0)| ≤ dist (x 0) (y 0) := by
    unfold spin
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (le_of_eq (by rw [← dist_eq_norm]; rfl))
  have h5 : |spin (x 0) - spin (y 0)| ≤ 2 * min 1 (dist (x 0) (y 0)) := by
    rcases le_total 1 (dist (x 0) (y 0)) with h' | h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith [dist_nonneg (x := x 0) (y := y 0)]
  rw [Real.dist_eq]
  show |Real.log (weight (x 0)) - Real.log (weight (y 0))| ≤ _
  have h6 : (2 : ℝ) * min 1 (dist (x 0) (y 0)) ≤ 2 * dist x y := by linarith
  calc _ ≤ 2 * dist x y := by linarith
    _ = _ := by norm_num

lemma measurable_exp : Measurable (Circle.exp : ℝ → Circle) := Circle.exp.continuous.measurable

instance uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  unfold uniform angles angleLength
  rw [Measure.smul_apply, Measure.map_apply measurable_exp MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

lemma integral_uniform (g : Circle → ℝ) (hg : Continuous g) :
    ∫ z, g z ∂uniform = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (Circle.exp θ) := by
  unfold uniform angles angleLength
  rw [integral_smul_measure, integral_map measurable_exp.aemeasurable hg.aestronglyMeasurable,
    intervalIntegral.integral_of_le (by positivity)]
  simp [ENNReal.toReal_inv, ENNReal.toReal_ofReal, Real.pi_pos.le]

lemma spin_exp (θ : ℝ) : spin (Circle.exp θ) = Real.cos θ := by
  unfold spin
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

lemma integral_spin : ∫ z, spin z ∂uniform = 0 := by
  rw [integral_uniform _ continuous_spin]
  simp [spin_exp]

lemma integral_weight : ∫ z, weight z ∂uniform = 1 := by
  rw [integral_uniform _ continuous_weight]
  have : ∀ θ : ℝ, weight (Circle.exp θ) = 1 + Real.cos θ / 2 := fun θ => by
    unfold weight; rw [spin_exp]
  simp only [this]
  rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_div, integral_cos]
  simp
  field_simp

lemma integral_weight_spin : ∫ z, weight z * spin z ∂uniform = 1 / 4 := by
  rw [integral_uniform (fun z => weight z * spin z) (continuous_weight.mul continuous_spin)]
  have : ∀ θ : ℝ, weight (Circle.exp θ) * spin (Circle.exp θ) =
      Real.cos θ + (1 / 2) * Real.cos θ ^ 2 := fun θ => by
    unfold weight; rw [spin_exp]; ring
  simp only [this]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq]
  simp
  field_simp
  ring

lemma measurable_wd : Measurable (fun z : Circle => ((Real.toNNReal (weight z) : ℝ≥0) : ℝ≥0∞)) :=
  (continuous_weight.measurable.real_toNNReal).coe_nnreal_ennreal

instance tilted_prob : IsProbabilityMeasure tilted := by
  constructor
  unfold tilted
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := ofReal_integral_eq_lintegral_ofReal
    (continuous_weight.integrable_of_hasCompactSupport (μ := uniform)
      (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall fun z => (weight_pos z).le)
  rw [integral_weight, ENNReal.ofReal_one] at h
  exact h.symm

lemma integral_spin_tilted : ∫ z, spin z ∂tilted = 1 / 4 := by
  unfold tilted
  rw [integral_withDensity_eq_integral_smul continuous_weight.measurable.real_toNNReal]
  rw [← integral_weight_spin]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (weight_pos z).le]

/-! Product measure lemmas -/

lemma measurable_splice (s : Finset ℕ) :
    Measurable (fun p : Config × Config => splice s p.2 p.1) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : i ∈ s
  · simp only [splice, hi, if_true]; exact (measurable_pi_apply i).comp measurable_snd
  · simp only [splice, hi, if_false]; exact (measurable_pi_apply i).comp measurable_fst

lemma measurable_splice_left (s : Finset ℕ) (x : Config) :
    Measurable (fun y : Config => splice s y x) :=
  (measurable_splice s).comp (measurable_const.prodMk measurable_id)

lemma measurable_insertFirst :
    Measurable (fun p : Config × Circle => insertFirst p.2 p.1) := by
  refine measurable_pi_lambda _ fun i => ?_
  cases i with
  | zero => exact measurable_snd
  | succ i => exact (measurable_pi_apply i).comp measurable_fst

lemma measurable_insertFirst_left (x : Config) :
    Measurable (fun z : Circle => insertFirst z x) :=
  measurable_insertFirst.comp (measurable_const.prodMk measurable_id)

lemma eq_infinitePi_range (μ : ℕ → Measure Circle) [∀ i, IsProbabilityMeasure (μ i)]
    {ν : Measure Config}
    (h : ∀ (N : ℕ) (t : ℕ → Set Circle), (∀ i, MeasurableSet (t i)) →
      ν (Set.pi (Finset.range (N + 1)) t) = ∏ i ∈ Finset.range (N + 1), μ i (t i)) :
    ν = Measure.infinitePi μ := by
  refine Measure.eq_infinitePi _ fun S t ht => ?_
  let t' : ℕ → Set Circle := fun i => if i ∈ S then t i else univ
  have hsub : S ⊆ Finset.range (S.sup id + 1) := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have e : Set.pi (S : Set ℕ) t = Set.pi (Finset.range (S.sup id + 1) : Set ℕ) t' := by
    ext x
    simp only [Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h i _
      by_cases hi : i ∈ S
      · simp only [t', hi, if_true]; exact h i hi
      · simp [t', hi]
    · intro h i hi
      have := h i (hsub hi)
      simpa [t', hi] using this
  rw [e, h _ t' (fun i => by by_cases hi : i ∈ S <;> simp [t', hi, ht])]
  rw [← Finset.prod_subset hsub (fun i _ hi => by simp [t', hi])]
  exact Finset.prod_congr rfl (fun i hi => by simp [t', hi])

lemma shift_law (μ : ℕ → Measure Circle) [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.infinitePi (fun i => μ (i + 1))).prod (μ 0)).map
      (fun p : Config × Circle => insertFirst p.2 p.1) = Measure.infinitePi μ := by
  apply eq_infinitePi_range
  intro N t ht
  rw [Measure.map_apply measurable_insertFirst
    (MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => ht i))]
  have e : (fun p : Config × Circle => insertFirst p.2 p.1) ⁻¹'
      (Set.pi (Finset.range (N + 1)) t) =
      (Set.pi (Finset.range N) (fun i => t (i + 1))) ×ˢ (t 0) := by
    ext ⟨x, z⟩
    simp only [mem_preimage, Set.mem_pi, Finset.coe_range, mem_Iio, mem_prod]
    constructor
    · intro h
      exact ⟨fun i hi => h (i + 1) (by omega), h 0 (by omega)⟩
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero => exact h2
      | succ i => exact h1 i (by omega)
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht _), Finset.prod_range_succ']

lemma splice_law (μ q : ℕ → Measure Circle) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (q i)] (s : Finset ℕ) (h : ∀ i ∈ s, q i = μ i) :
    ((Measure.infinitePi μ).prod (Measure.infinitePi q)).map
      (fun p : Config × Config => splice s p.2 p.1) = Measure.infinitePi μ := by
  refine Measure.eq_infinitePi _ fun S t ht => ?_
  rw [Measure.map_apply (measurable_splice s)
    (MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => ht i))]
  have e : (fun p : Config × Config => splice s p.2 p.1) ⁻¹' (Set.pi (S : Set ℕ) t) =
      (Set.pi (S : Set ℕ) (fun i => if i ∈ s then univ else t i)) ×ˢ
      (Set.pi (S : Set ℕ) (fun i => if i ∈ s then t i else univ)) := by
    ext ⟨x, y⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · by_cases his : i ∈ s
        · simp [his]
        · have := h i hi; simpa [splice, his] using this
      · by_cases his : i ∈ s
        · have := h i hi; simpa [splice, his] using this
        · simp [his]
    · rintro ⟨h1, h2⟩ i hi
      by_cases his : i ∈ s
      · have := h2 i hi; simpa [splice, his] using this
      · have := h1 i hi; simpa [splice, his] using this
  rw [e, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ => by by_cases his : i ∈ s <;> simp [his, ht]),
    Measure.infinitePi_pi _ (fun i _ => by by_cases his : i ∈ s <;> simp [his, ht]),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  by_cases his : i ∈ s
  · simp [his, h i his]
  · simp [his]

lemma splice_integral (μ q : ℕ → Measure Circle) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (q i)] (s : Finset ℕ) (h : ∀ i ∈ s, q i = μ i)
    (E : Set Config) (hE : MeasurableSet E) :
    ∫⁻ x, (Measure.infinitePi q).map (fun y => splice s y x) E ∂(Measure.infinitePi μ) =
      Measure.infinitePi μ E := by
  conv_rhs => rw [← splice_law μ q s h]
  rw [Measure.map_apply (measurable_splice s) hE, Measure.prod_apply (measurable_splice s hE)]
  refine lintegral_congr fun x => ?_
  rw [Measure.map_apply (measurable_splice_left s x) hE]
  rfl

lemma withDensity_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    {G : α → β} (hG : Measurable G) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.map G).withDensity f = (μ.withDensity (fun a => f (G a))).map G := by
  ext E hE
  rw [withDensity_apply _ hE, Measure.map_apply hG hE, withDensity_apply _ (hG hE),
    setLIntegral_map hE hf hG]

instance cutMarginal_prob (i : ℕ) : IsProbabilityMeasure (cutMarginal i) := by
  cases i with
  | zero => exact tilted_prob
  | succ i => exact uniform_prob

lemma cutLaw_eq : angularProduct.withDensity
    (fun y : Config => ((Real.toNNReal (weight (y 0)) : ℝ≥0) : ℝ≥0∞)) = cutLaw := by
  have h1 : (angularProduct.prod uniform).map
      (fun p : Config × Circle => insertFirst p.2 p.1) = angularProduct :=
    shift_law (fun _ => uniform)
  have h2 : (angularProduct.prod tilted).map
      (fun p : Config × Circle => insertFirst p.2 p.1) = cutLaw :=
    shift_law cutMarginal
  have hm : Measurable (fun y : Config => ((Real.toNNReal (weight (y 0)) : ℝ≥0) : ℝ≥0∞)) :=
    measurable_wd.comp (measurable_pi_apply 0)
  conv_lhs => rw [← h1]
  rw [withDensity_map _ measurable_insertFirst hm, ← h2]
  congr 1
  unfold tilted
  rw [prod_withDensity_right measurable_wd]
  rfl

/-! The Gibbs kernel -/

lemma energy_eq (n : ℕ) (frozen : Config) (s : Finset ℕ) (z : Config) :
    Real.exp (-energy (n + 1) frozen s z) =
      if Disjoint s (Finset.range (n + 1)) then 1 else weight (z 0) := by
  unfold energy
  split_ifs with h
  · simp
  · have : replacedTail (n + 1) frozen z 0 = z 0 := by simp [replacedTail, splice]
    rw [neg_neg]; unfold potential; rw [this, Real.exp_log (weight_pos _)]

lemma kernel_eq (n : ℕ) (frozen : Config) (s : Finset ℕ) (x : Config) :
    gibbsKernel (n + 1) frozen s x =
      (if 0 ∈ s then cutLaw else angularProduct).map (fun y => splice s y x) := by
  unfold gibbsKernel gibbsSample
  simp only [energy_eq]
  by_cases h0 : 0 ∈ s
  · have hd : ¬ Disjoint s (Finset.range (n + 1)) := by
      rw [Finset.not_disjoint_iff]; exact ⟨0, h0, by simp⟩
    have hs : ∀ y : Config, splice s y x 0 = y 0 := fun y => by simp [splice, h0]
    simp only [hd, if_false, hs, h0, if_true]
    have e : angularProduct.withDensity (fun y : Config => ENNReal.ofReal (weight (y 0))) =
      cutLaw := cutLaw_eq
    have hp : IsProbabilityMeasure cutLaw := by
      unfold cutLaw; infer_instance
    rw [e, measure_univ, inv_one, one_smul]
  · have hs : ∀ y : Config, splice s y x 0 = x 0 := fun y => by simp [splice, h0]
    simp only [hs, h0, if_false]
    rw [withDensity_const]
    have hp : IsProbabilityMeasure angularProduct := by
      unfold angularProduct; infer_instance
    have hc0 : ENNReal.ofReal (if Disjoint s (Finset.range (n + 1)) then 1 else weight (x 0))
        ≠ 0 := by
      split_ifs <;> simp [weight_pos]
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Measure.map_smul, smul_smul,
      ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul]

lemma gibbs_cutLaw (n : ℕ) (frozen : Config) : GibbsLaw (n + 1) frozen cutLaw := by
  intro s E hE
  simp only [kernel_eq]
  by_cases h0 : 0 ∈ s
  · simp only [h0, if_true]
    exact splice_integral cutMarginal cutMarginal s (fun _ _ => rfl) E hE
  · simp only [h0, if_false]
    refine splice_integral cutMarginal (fun _ => uniform) s (fun i hi => ?_) E hE
    cases i with
    | zero => exact absurd hi h0
    | succ i => rfl

lemma ruelle_target : RuelleLaw target := by
  intro E hE
  have h : ∀ x : Config, ruelle (E.indicator fun _ => 1) x =
      tilted ((fun z => insertFirst z x) ⁻¹' E) := by
    intro x
    have hA : MeasurableSet ((fun z => insertFirst z x) ⁻¹' E) :=
      measurable_insertFirst_left x hE
    unfold ruelle tilted
    rw [withDensity_apply _ hA, ← lintegral_indicator hA]
    refine lintegral_congr fun z => ?_
    have hp : potential (insertFirst z x) = Real.log (weight z) := rfl
    rw [hp, Real.exp_log (weight_pos z)]
    by_cases hz : insertFirst z x ∈ E
    · rw [indicator_of_mem hz,
        indicator_of_mem (show z ∈ (fun z => insertFirst z x) ⁻¹' E from hz), mul_one]
      rfl
    · rw [indicator_of_notMem hz,
        indicator_of_notMem (show z ∉ (fun z => insertFirst z x) ⁻¹' E from hz), mul_zero]
  simp only [h]
  have hs : (target.prod tilted).map (fun p : Config × Circle => insertFirst p.2 p.1) =
      target := shift_law (fun _ => tilted)
  conv_rhs => rw [← hs]
  rw [Measure.map_apply measurable_insertFirst hE,
    Measure.prod_apply (measurable_insertFirst hE)]
  rfl

lemma gibbs_marginal (n : ℕ) (frozen : Config) (ν : Measure Config) [IsProbabilityMeasure ν]
    (h : GibbsLaw (n + 1) frozen ν) : ν.map (fun x => x 1) = uniform := by
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply 1) hA, ← h {1} _ (measurable_pi_apply 1 hA)]
  simp only [kernel_eq]
  have h0 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by simp
  simp only [h0, if_false]
  have key : ∀ x : Config, (angularProduct.map (fun y => splice {1} y x))
      ((fun x : Config => x 1) ⁻¹' A) = uniform A := by
    intro x
    rw [Measure.map_apply (measurable_splice_left _ x) (measurable_pi_apply 1 hA)]
    have e : (fun y => splice {1} y x) ⁻¹' ((fun x : Config => x 1) ⁻¹' A) =
        (fun y : Config => y 1) ⁻¹' A := by
      ext y; simp [splice]
    rw [e, ← Measure.map_apply (measurable_pi_apply 1) hA]
    exact congrArg (fun m => m A) (Measure.infinitePi_map_eval (fun _ => uniform) 1)
  simp only [key, lintegral_const, measure_univ, mul_one]

end OMA.X_mo_66845

open OMA.S_mo_66845 OMA.X_mo_66845 MeasureTheory Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_66845.main := by
  have hT : IsProbabilityMeasure target := by
    unfold target; infer_instance
  have hC : IsProbabilityMeasure cutLaw := by
    unfold cutLaw; infer_instance
  refine ⟨lip, hT, ruelle_target, fun frozen => ⟨hC, fun n => gibbs_cutLaw n frozen, ?_⟩⟩
  intro ν hν hG hW
  let f : C(Config, ℝ) := ⟨fun x => spin (x 1), continuous_spin.comp (continuous_apply 1)⟩
  have h1 := hW f
  have h2 : ∀ n, ∫ x, f x ∂ν n = 0 := by
    intro n
    have := hν n
    have hm := gibbs_marginal n frozen (ν n) (hG n)
    show ∫ x, spin (x 1) ∂ν n = 0
    rw [← integral_map (φ := fun x : Config => x 1) (measurable_pi_apply 1).aemeasurable
      continuous_spin.aestronglyMeasurable, hm, integral_spin]
  have h3 : ∫ x, f x ∂target = 1 / 4 := by
    show ∫ x, spin (x 1) ∂target = 1 / 4
    have hm : target.map (fun x => x 1) = tilted :=
      Measure.infinitePi_map_eval (fun _ => tilted) 1
    rw [← integral_map (φ := fun x : Config => x 1) (measurable_pi_apply 1).aemeasurable
      continuous_spin.aestronglyMeasurable, hm, integral_spin_tilted]
  simp only [h2, h3] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at this
