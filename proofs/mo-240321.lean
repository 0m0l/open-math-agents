import OMAStatements.S_mo_240321
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic

/-!
Counterexample to MathOverflow 240321. In the circle convolution algebra, bounded
functions supported on shrinking neighborhoods give a weak-star limit in the bidual.
The small support makes both multiplication operators tend to zero in operator norm.
Normalized averages on the neighborhoods detect the nonzero limit.
-/

namespace ArensCircle

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Convolution

noncomputable section

private theorem bounded_ultralimit (U : Ultrafilter ℕ) (f : ℕ → ℂ) {C : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ C) :
    ∃ z : ℂ, ‖z‖ ≤ C ∧ Tendsto f (U : Filter ℕ) (𝓝 z) := by
  have hball : Metric.closedBall (0 : ℂ) C ∈ U.map f :=
    Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun n => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hf n)
  obtain ⟨z, hz, ht⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds' _ hball
  exact ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz,
    by simpa only [Ultrafilter.coe_map, Tendsto] using ht⟩

private def limitFunctional {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Ultrafilter ℕ) (F : ℕ → E →L[ℂ] ℂ) (bound : ∀ n x, ‖F n x‖ ≤ ‖x‖) :
    E →L[ℂ] ℂ := by
  let h (x : E) := bounded_ultralimit U (fun n => F n x) (fun n => bound n x)
  let g (x : E) := (h x).choose
  have conv (x : E) : Tendsto (fun n => F n x) (U : Filter ℕ) (𝓝 (g x)) :=
    (h x).choose_spec.2
  refine LinearMap.mkContinuous
    { toFun := g
      map_add' := fun x y => ?_
      map_smul' := fun c x => ?_ } 1 (fun x => by simpa using (h x).choose_spec.1)
  · exact tendsto_nhds_unique (conv (x + y)) (by simpa using (conv x).add (conv y))
  · exact tendsto_nhds_unique (conv (c • x)) (by simpa using (conv x).const_smul c)

private theorem limitFunctional_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Ultrafilter ℕ) (F : ℕ → E →L[ℂ] ℂ) (bound : ∀ n x, ‖F n x‖ ≤ ‖x‖) (x : E) :
    Tendsto (fun n => F n x) (U : Filter ℕ) (𝓝 (limitFunctional U F bound x)) :=
  (bounded_ultralimit U (fun n => F n x) (fun n => bound n x)).choose_spec.2


private def rightAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (mul : E →L[ℂ] E →L[ℂ] E) (m : StrongDual ℂ (StrongDual ℂ E)) (φ : StrongDual ℂ E) :
    StrongDual ℂ E :=
  (((ContinuousLinearMap.compL ℂ E (StrongDual ℂ E) ℂ m).comp
    ((ContinuousLinearMap.compL ℂ E E ℂ).flip.comp mul).flip) φ)

private lemma rightAction_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (mul : E →L[ℂ] E →L[ℂ] E) (m : StrongDual ℂ (StrongDual ℂ E)) (φ : StrongDual ℂ E)
    (x : E) : rightAction mul m φ x = m (φ.comp (mul x)) := rfl

private lemma arens_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (mul : E →L[ℂ] E →L[ℂ] E) (l r : StrongDual ℂ (StrongDual ℂ E)) (φ : StrongDual ℂ E) :
    OMA.S_mo_240321.firstArensProduct mul l r φ = l (rightAction mul r φ) := rfl

private theorem has_two_sided_annihilator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (mul : E →L[ℂ] E →L[ℂ] E) (comm : ∀ x y, mul x y = mul y x)
    (u : ℕ → E) (hu : ∀ n, ‖u n‖ ≤ 1) (δ : ℕ → ℝ) (hδ₀ : ∀ n, 0 ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0))
    (small : ∀ n x, ‖mul (u n) x‖ ≤ δ n * ‖x‖)
    (φ₀ : StrongDual ℂ E) (detect : ∀ n, φ₀ (u n) = 1) :
    ∃ m : StrongDual ℂ (StrongDual ℂ E), m ≠ 0 ∧ ∀ r,
      OMA.S_mo_240321.firstArensProduct mul m r = 0 ∧
      OMA.S_mo_240321.firstArensProduct mul r m = 0 := by
  obtain ⟨U, hU⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  let ev (n : ℕ) : StrongDual ℂ E →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (u n)
  have hb (n : ℕ) (φ : StrongDual ℂ E) : ‖ev n φ‖ ≤ ‖φ‖ := by
    calc
      ‖ev n φ‖ ≤ ‖φ‖ * ‖u n‖ := φ.le_opNorm (u n)
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left (hu n) (norm_nonneg φ)
      _ = ‖φ‖ := mul_one _
  let m := limitFunctional U ev hb
  have hlim (φ : StrongDual ℂ E) : Tendsto (fun n => φ (u n)) (U : Filter ℕ) (𝓝 (m φ)) :=
    limitFunctional_tendsto U ev hb φ
  have hzero (φ : StrongDual ℂ E) (C : ℝ)
      (h : ∀ n, ‖φ (u n)‖ ≤ C * δ n) : m φ = 0 :=
    tendsto_nhds_unique (hlim φ) (tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun n => norm_nonneg _) h (by simpa using (hδ.mono_left hU).const_mul C)))
  have hdetect : m φ₀ = 1 :=
    tendsto_nhds_unique (hlim φ₀) (by simpa only [detect] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) (U : Filter ℕ) (𝓝 1)))
  refine ⟨m, fun hm => one_ne_zero (hdetect.symm.trans (by simp [hm])), fun r => ⟨?_, ?_⟩⟩
  · ext φ
    rw [arens_apply, zero_apply]
    apply hzero (rightAction mul r φ) (‖r‖ * ‖φ‖)
    intro n
    rw [rightAction_apply]
    calc
      ‖r (φ.comp (mul (u n)))‖ ≤ ‖r‖ * ‖φ.comp (mul (u n))‖ := r.le_opNorm _
      _ ≤ ‖r‖ * (‖φ‖ * δ n) := by
        gcongr
        apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (hδ₀ n))
        intro x
        change ‖φ (mul (u n) x)‖ ≤ ‖φ‖ * δ n * ‖x‖
        calc
          _ ≤ ‖φ‖ * ‖mul (u n) x‖ := φ.le_opNorm _
          _ ≤ _ := by rw [mul_assoc]; gcongr; exact small n x
      _ = _ := by ring
  · ext φ
    rw [arens_apply, zero_apply]
    have hright : rightAction mul m φ = 0 := by
      ext x
      rw [rightAction_apply, zero_apply]
      apply hzero (φ.comp (mul x)) (‖φ‖ * ‖x‖)
      intro n
      change ‖φ (mul x (u n))‖ ≤ _
      rw [comm x]
      calc
        _ ≤ ‖φ‖ * ‖mul (u n) x‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * (δ n * ‖x‖) := by gcongr; exact small n x
        _ = _ := by ring
    rw [hright, map_zero]

private abbrev G := AddCircle (1 : ℝ)
private abbrev haar : Measure G := OMA.S_mo_240321.haarProb G
private instance circleNontrivial : Nontrivial G := by
  refine ⟨⟨((1 / 2 : ℝ) : G), 0, fun h => ?_⟩⟩
  exact (by norm_num : (1 / 2 : ℝ) ≠ 0)
    ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (by norm_num)).mp h)

private abbrev A := Lp ℂ ⊤ haar
private abbrev B := ContinuousLinearMap.mul ℂ ℂ

private lemma ae_bound (f : A) : ∀ᵐ t ∂haar, ‖f t‖ ≤ ‖f‖ := by
  filter_upwards [ae_le_eLpNormEssSup (μ := haar) (f := (f : G → ℂ))] with t ht
  rw [← eLpNorm_exponent_top] at ht
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ht).trans_eq (by simp)

private lemma integrableLp (f : A) : Integrable (f : G → ℂ) haar :=
  (Lp.memLp f).integrable (by simp)

private lemma convolutionBound (f g : A) (x : G) :
    ‖((f : G → ℂ) ⋆[B, haar] (g : G → ℂ)) x‖ ≤ (∫ t, ‖f t‖ ∂haar) * ‖g‖ := by
  rw [convolution_mul]
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrableLp f).norm.mul_const ‖g‖) ?_
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant haar x).tendsto_ae
    (ae_bound g)] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

private lemma integralNormBound (f : A) : (∫ t, ‖f t‖ ∂haar) ≤ ‖f‖ := by
  have huniv : haar Set.univ = 1 := Measure.addHaarMeasure_self
  have hn : 0 ≤ ∫ t, ‖f t‖ ∂haar := integral_nonneg (fun _ => norm_nonneg _)
  simpa [huniv, Measure.real, Real.norm_of_nonneg hn] using
    (norm_integral_le_of_norm_le_const (μ := haar) (C := ‖f‖) (f := fun t => ‖f t‖)
      (by filter_upwards [ae_bound f] with t ht using (by simpa using ht)))

private theorem convolutionMem (f g : A) : MemLp ((f : G → ℂ) ⋆[B, haar] (g : G → ℂ)) ⊤ haar :=
  MemLp.of_bound ((integrableLp f).integrable_convolution B (integrableLp g)).aestronglyMeasurable
    ((∫ t, ‖f t‖ ∂haar) * ‖g‖) (Eventually.of_forall (convolutionBound f g))

private def product (f g : A) : A := (convolutionMem f g).toLp _

private lemma product_ae (f g : A) :
    (product f g : G → ℂ) =ᵐ[haar] (f : G → ℂ) ⋆[B, haar] (g : G → ℂ) :=
  (convolutionMem f g).coeFn_toLp

private lemma linfty_norm_le {f : A} {bound : ℝ} (hn : 0 ≤ bound)
    (h : ∀ᵐ t ∂haar, ‖f t‖ ≤ bound) : ‖f‖ ≤ bound := by
  have hs : eLpNorm (f : G → ℂ) ⊤ haar ≤ ENNReal.ofReal bound := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound h
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hn)

private lemma product_bound (f g : A) :
    ‖product f g‖ ≤ (∫ t, ‖f t‖ ∂haar) * ‖g‖ := by
  apply linfty_norm_le (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _))
  filter_upwards [product_ae f g] with t ht
  exact ht ▸ convolutionBound f g t

private lemma product_comm (f g : A) : product f g = product g f := by
  apply Lp.ext
  filter_upwards [product_ae f g, product_ae g f] with t ht hu
  rw [ht, hu, convolution_mul, convolution_mul_swap]
  simp only [mul_comm]

private lemma convolution_exists (f g : A) :
    ConvolutionExists (f : G → ℂ) (g : G → ℂ) B haar := by
  intro x
  refine ((integrableLp f).norm.mul_const ‖g‖).mono'
    ((Lp.aestronglyMeasurable f).convolution_integrand_snd B (Lp.aestronglyMeasurable g) x) ?_
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant haar x).tendsto_ae
    (ae_bound g)] with t ht
  simpa [B, norm_mul] using mul_le_mul_of_nonneg_left ht (norm_nonneg (f t))

private lemma product_add (f g h : A) : product f (g+h) = product f g + product f h := by
  apply Lp.ext
  have heq := convolution_congr B (EventuallyEq.rfl : (f : G → ℂ) =ᵐ[haar] f)
    (Lp.coeFn_add g h)
  filter_upwards [product_ae f (g+h), Lp.coeFn_add (product f g) (product f h),
    product_ae f g, product_ae f h] with x ha hb hc hd
  rw [ha, hb]
  change _ = (product f g : G → ℂ) x + (product f h : G → ℂ) x
  rw [heq, (convolution_exists f g).distrib_add (convolution_exists f h)]
  simp only [Pi.add_apply, hc, hd]

private lemma product_smul (f g : A) (a : ℂ) : product f (a • g) = a • product f g := by
  apply Lp.ext
  have heq := convolution_congr B (EventuallyEq.rfl : (f : G → ℂ) =ᵐ[haar] f)
    (Lp.coeFn_smul a g)
  filter_upwards [product_ae f (a • g), Lp.coeFn_smul a (product f g), product_ae f g]
    with x ha hb hc
  rw [ha, hb, heq, convolution_smul]
  simp only [Pi.smul_apply, hc]

private def multiplication : A →L[ℂ] A →L[ℂ] A :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ product
      (fun f g h => by rw [product_comm (f+g), product_add, product_comm h f, product_comm h g])
      (fun a f g => by rw [product_comm (a • f), product_smul, product_comm g f])
      product_add (fun a f g => product_smul f g a))
    1 (fun f g => by
      simpa using (product_bound f g).trans
        (mul_le_mul_of_nonneg_right (integralNormBound f) (norm_nonneg _)))

private lemma multiplication_convolution : OMA.S_mo_240321.IsLinftyConvolution multiplication := by
  intro f g
  exact (product_ae f g).trans (Eventually.of_forall fun x => convolution_mul)

private def neighborhood (n : ℕ) : Set G := Metric.ball 0 (1 / ((n : ℝ) + 1))

private lemma neighborhood_measurable (n : ℕ) : MeasurableSet (neighborhood n) :=
  Metric.isOpen_ball.measurableSet

private lemma neighborhood_antitone : Antitone neighborhood := by
  intro n m h
  apply Metric.ball_subset_ball
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.succ_le_succ h

private def size (n : ℕ) : ℝ := haar.real (neighborhood n)

private lemma size_pos (n : ℕ) : 0 < size n := by
  apply ENNReal.toReal_pos
  · exact ne_of_gt (Metric.isOpen_ball.measure_pos haar
      ⟨0, Metric.mem_ball_self (by positivity)⟩)
  · exact measure_ne_top haar _

private lemma size_tendsto_zero : Tendsto size atTop (𝓝 0) := by
  have hset : (⋂ n, neighborhood n) = ({0} : Set G) := by
    ext x
    simp only [mem_iInter, mem_singleton_iff, neighborhood, Metric.mem_ball]
    constructor
    · intro hx
      have hdist := le_of_tendsto_of_tendsto' tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hx n).le)
      exact dist_le_zero.mp hdist
    · rintro rfl n
      simpa using (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  have h := tendsto_measure_iInter_atTop (μ := haar)
    (fun n => (neighborhood_measurable n).nullMeasurableSet) neighborhood_antitone
    ⟨0, measure_ne_top haar _⟩
  rw [hset, measure_singleton] at h
  change Tendsto (fun n : ℕ => (haar (neighborhood n)).toReal) atTop (𝓝 (0 : ℝ))
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

private def indicator (n : ℕ) : G → ℂ := (neighborhood n).indicator fun _ => 1

private lemma indicator_bound (n : ℕ) (x : G) : ‖indicator n x‖ ≤ 1 := by
  by_cases hx : x ∈ neighborhood n <;> simp [indicator, hx]

private theorem indicatorMem (n : ℕ) : MemLp (indicator n) ⊤ haar :=
  MemLp.of_bound ((stronglyMeasurable_const.indicator (neighborhood_measurable n)).aestronglyMeasurable)
    1 (Eventually.of_forall (indicator_bound n))

private def u (n : ℕ) : A := (indicatorMem n).toLp _

private lemma u_ae (n : ℕ) : (u n : G → ℂ) =ᵐ[haar] indicator n :=
  (indicatorMem n).coeFn_toLp

private lemma u_bound (n : ℕ) : ‖u n‖ ≤ 1 := by
  apply linfty_norm_le zero_le_one
  filter_upwards [u_ae n] with t ht
  exact ht ▸ indicator_bound n t

private lemma u_integral_norm (n : ℕ) : (∫ t, ‖u n t‖ ∂haar) = size n := by
  rw [integral_congr_ae (show (fun t => ‖u n t‖) =ᵐ[haar] fun t => ‖indicator n t‖ from
    (u_ae n).fun_comp norm)]
  have eq : (fun t => ‖indicator n t‖) = (neighborhood n).indicator (fun _ => (1 : ℝ)) := by
    funext t
    by_cases ht : t ∈ neighborhood n <;> simp [indicator, ht]
  rw [eq, integral_indicator (neighborhood_measurable n), integral_const]
  simp [size]

private def integralOnNeighborhood (n : ℕ) : A →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t in neighborhood n, f t ∂haar
      map_add' := fun f g => by
        rw [integral_congr_ae
          ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_eq (Lp.coeFn_add f g))]
        exact integral_add ((integrableLp f).restrict) ((integrableLp g).restrict)
      map_smul' := fun a f => by
        rw [integral_congr_ae
          ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_eq (Lp.coeFn_smul a f))]
        exact integral_smul a (fun t : G => f t) }
    (size n) (fun f => by
      simpa [size, mul_comm] using
        norm_integral_le_of_norm_le_const (μ := haar.restrict (neighborhood n))
          ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le (ae_bound f)))

private def average (n : ℕ) : A →L[ℂ] ℂ :=
  ((size n : ℂ)⁻¹) • integralOnNeighborhood n

private lemma average_bound (n : ℕ) (f : A) : ‖average n f‖ ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := haar.restrict (neighborhood n))
    ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le (ae_bound f))
  have h' : ‖∫ t in neighborhood n, f t ∂haar‖ ≤ ‖f‖ * size n := by
    simpa [size, measureReal_restrict_apply_univ] using h
  change ‖(size n : ℂ)⁻¹ * (∫ t in neighborhood n, f t ∂haar)‖ ≤ ‖f‖
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (size_pos n).le]
  calc
    _ ≤ (size n)⁻¹ * (‖f‖ * size n) := mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr (size_pos n).le)
    _ = ‖f‖ := by field_simp [(size_pos n).ne']

private lemma average_u {m n : ℕ} (h : n ≤ m) : average m (u n) = 1 := by
  have heq : (u n : G → ℂ) =ᵐ[haar.restrict (neighborhood m)] fun _ => 1 := by
    filter_upwards [(Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_eq (u_ae n),
      ae_restrict_mem (neighborhood_measurable m)] with t ht hm
    simpa [indicator, neighborhood_antitone h hm] using ht
  change (size m : ℂ)⁻¹ * (∫ t in neighborhood m, u n t ∂haar) = 1
  rw [integral_congr_ae heq, integral_const, measureReal_restrict_apply_univ]
  change (size m : ℂ)⁻¹ * ((size m : ℂ) * 1) = 1
  simp [inv_mul_cancel₀ (by exact_mod_cast (size_pos m).ne' : (size m : ℂ) ≠ 0)]

private theorem circle_counterexample : ¬ (type_of% @OMA.S_mo_240321.main) := by
  intro h
  obtain ⟨U, hU⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  let φ := limitFunctional U average average_bound
  have hφ (n : ℕ) : φ (u n) = 1 := by
    apply tendsto_nhds_unique (limitFunctional_tendsto U average average_bound (u n))
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) (U : Filter ℕ) (𝓝 1)).congr'
      (((eventually_ge_atTop n).filter_mono hU).mono (fun m hm => (average_u hm).symm))
  obtain ⟨w, hw, annihilates⟩ := has_two_sided_annihilator multiplication product_comm u u_bound
    size (fun n => (size_pos n).le) size_tendsto_zero
    (fun n f => by
      change ‖product (u n) f‖ ≤ size n * ‖f‖
      simpa only [u_integral_norm] using product_bound (u n) f) φ hφ
  rcases h G multiplication multiplication_convolution with left | right
  · exact hw (left w (fun r => (annihilates r).1))
  · exact hw (right w (fun r => (annihilates r).2))

end

end ArensCircle

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240321.main) :=
  ArensCircle.circle_counterexample
