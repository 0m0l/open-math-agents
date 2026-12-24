import OMAStatements.S_pareto_largest_loss_dominance
import Mathlib

open MeasureTheory ProbabilityTheory Set

namespace OMA_Helpers

lemma tailInt {a q k : ℝ} (ha : 0 < a) (hq : 0 < q) (hk : 0 ≤ k) :
    ∫⁻ z in Ioi a, ENNReal.ofReal (k * z ^ (-(q+1))) = ENNReal.ofReal (k * a ^ (-q) / q) := by
  have h1 : -(q+1) < -1 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt h1 ha).const_mul k)]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt h1 ha]
    congr 1
    have : -(q+1)+1 = -q := by ring
    rw [this]; field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have : 0 < z := ha.trans hz
    positivity

lemma paretoLint (s α : ℝ) {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ z, f z ∂(paretoMeasure s α) =
      ∫⁻ z in Ioi s, ENNReal.ofReal (α * s ^ α * z ^ (-(α+1))) * f z := by
  have hm : Measurable (paretoPDF s α) := (measurable_paretoPDFReal s α).ennreal_ofReal
  rw [paretoMeasure, lintegral_withDensity_eq_lintegral_mul _ hm hf,
    setLIntegral_congr Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
  congr 1
  funext z
  by_cases h : s ≤ z <;> simp [paretoPDF, paretoPDFReal, h, Set.indicator]

lemma ae_ge (s α : ℝ) : ∀ᵐ z ∂(paretoMeasure s α), s ≤ z := by
  have h := paretoLint s α (f := (Iio s).indicator 1) (measurable_one.indicator measurableSet_Iio)
  rw [lintegral_indicator_one measurableSet_Iio] at h
  rw [ae_iff]
  have e : {a | ¬ s ≤ a} = Iio s := by ext; simp
  rw [e, h]
  rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi]
  · simp
  · intro z hz
    have : ¬ z < s := not_lt.2 (le_of_lt hz)
    simp [this]

lemma tail {s α t : ℝ} (hs : 0 < s) (hα : 0 < α) (ht : s ≤ t) :
    paretoMeasure s α (Ioi t) = ENNReal.ofReal (s ^ α * t ^ (-α)) := by
  have h := paretoLint s α (f := (Ioi t).indicator 1) (measurable_one.indicator measurableSet_Ioi)
  rw [lintegral_indicator_one measurableSet_Ioi] at h
  have e : (fun z => ENNReal.ofReal (α * s ^ α * z ^ (-(α+1))) * (Ioi t).indicator 1 z)
      = (Ioi t).indicator (fun z => ENNReal.ofReal (α * s ^ α * z ^ (-(α+1)))) := by
    funext z
    by_cases hz : t < z <;> simp [Set.indicator, hz]
  rw [h, e, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.2 (Ioi_subset_Ioi ht), tailInt (hs.trans_le ht) hα (by positivity)]
  congr 1
  field_simp

lemma anti {α a b : ℝ} (hα : 0 < α) (h : a ≤ b) :
    ENNReal.ofReal b ^ (-α) ≤ ENNReal.ofReal a ^ (-α) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h) hα.le)

lemma tail_le {s α : ℝ} (hs : 0 < s) (hα : 0 < α) (t : ℝ) :
    paretoMeasure s α (Ici t) ≤ ENNReal.ofReal (s ^ α) * ENNReal.ofReal t ^ (-α) := by
  haveI := isProbabilityMeasure_paretoMeasure hs hα
  rcases le_total s t with h | h
  · have hac : paretoMeasure s α ≪ volume := withDensity_absolutelyContinuous _ _
    rw [← measure_congr (hac.ae_eq Ioi_ae_eq_Ici), tail hs hα h,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (hs.trans_le h)]
  · refine prob_le_one.trans (le_trans ?_ (mul_le_mul_right (anti hα h) _))
    rw [ENNReal.ofReal_rpow_of_pos hs, ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add hs]
    simp

lemma part1 {s α r a : ℝ} (hs : 0 < s) (hα : 0 < α) (hα' : α ≤ 1/2) (hsa : s < a) (har : a < r) :
    ∫⁻ z in Ioc s a, ENNReal.ofReal (α * s ^ α * z ^ (-(α+1))) * ENNReal.ofReal (r - z) ^ (-α)
     ≤ ENNReal.ofReal (s ^ α * r ^ (-α) *
        (√(s ^ (-(2*α)) - r ^ (-(2*α))) - √(a ^ (-(2*α)) - r ^ (-(2*α))))) := by
  have hr : 0 < r := by linarith
  set K' : ℝ → ℝ := fun z => s ^ α * r ^ (-α) *
    (α * z ^ (-(2*α) - 1) / √(z ^ (-(2*α)) - r ^ (-(2*α)))) with hK'
  have hpos : ∀ z, 0 < z → z < r → 0 < z ^ (-(2*α)) - r ^ (-(2*α)) := fun z h0 h1 =>
    sub_pos.2 (Real.rpow_lt_rpow_of_neg h0 h1 (by linarith))
  have hd : ∀ z ∈ uIcc s a, HasDerivAt
      (fun z => s ^ α * r ^ (-α) * (-√(z ^ (-(2*α)) - r ^ (-(2*α))))) (K' z) z := by
    intro z hz
    rw [uIcc_of_le hsa.le] at hz
    have h0 : 0 < z := hs.trans_le hz.1
    have hp := hpos z h0 (hz.2.trans_lt har)
    have := ((((Real.hasDerivAt_rpow_const (p := -(2*α)) (Or.inl h0.ne')).sub_const
      (r ^ (-(2*α)))).sqrt hp.ne').neg).const_mul (s ^ α * r ^ (-α))
    exact this.congr_deriv (by simp only [hK']; ring)
  have hc : ContinuousOn K' (uIcc s a) := by
    intro z hz
    rw [uIcc_of_le hsa.le] at hz
    have h0 : 0 < z := hs.trans_le hz.1
    have hp := hpos z h0 (hz.2.trans_lt har)
    apply ContinuousAt.continuousWithinAt
    refine continuousAt_const.mul (ContinuousAt.div (continuousAt_const.mul
      (Real.continuousAt_rpow_const _ _ (Or.inl h0.ne'))) ?_ (Real.sqrt_pos.2 hp).ne')
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl h0.ne')).sub continuousAt_const).sqrt
  have hi := hc.intervalIntegrable (μ := volume)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_of_le hsa.le] at hF
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hsa.le).1 hi
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc s a)] K' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have h0 : 0 < z := hs.trans hz.1
    simp only [hK', Pi.zero_apply]
    positivity
  have hE := ofReal_integral_eq_lintegral_ofReal hi' hnn
  rw [hF] at hE
  have : s ^ α * r ^ (-α) *
        (√(s ^ (-(2*α)) - r ^ (-(2*α))) - √(a ^ (-(2*α)) - r ^ (-(2*α)))) =
     s ^ α * r ^ (-α) * (-√(a ^ (-(2*α)) - r ^ (-(2*α)))) -
     s ^ α * r ^ (-α) * (-√(s ^ (-(2*α)) - r ^ (-(2*α)))) := by ring
  rw [this, hE]
  refine setLIntegral_mono' measurableSet_Ioc fun z hz => ?_
  have h0 : 0 < z := hs.trans hz.1
  have hzr : z < r := hz.2.trans_lt har
  have hp := hpos z h0 hzr
  have hrz : 0 < r - z := by linarith
  rw [ENNReal.ofReal_rpow_of_pos hrz, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have sub : r ^ (2*α) ≤ z ^ (2*α) + (r - z) ^ (2*α) := by
    have := Real.rpow_add_le_add_rpow h0.le hrz.le (by linarith : 0 ≤ 2*α) (by linarith)
    simpa using this
  have sq : ∀ y : ℝ, 0 < y → y ^ (2*α) = (y ^ α)^2 := fun y hy => by
    rw [mul_comm, Real.rpow_mul hy.le]; norm_num
  have e1 : z ^ (-(2*α) - 1) = ((z ^ α)^2)⁻¹ * z⁻¹ := by
    rw [Real.rpow_sub h0, Real.rpow_neg h0.le, sq z h0, Real.rpow_one]; rfl
  have e2 : z ^ (-(α+1)) = (z ^ α)⁻¹ * z⁻¹ := by
    rw [Real.rpow_neg h0.le, Real.rpow_add h0, Real.rpow_one, mul_inv]
  rw [sq r hr, sq z h0, sq _ hrz] at sub
  have hA : 0 < r ^ α := by positivity
  have hB : 0 < z ^ α := by positivity
  have hD : 0 < (r - z) ^ α := by positivity
  have hS : 0 < s ^ α := by positivity
  have hsq : √(z ^ (-(2*α)) - r ^ (-(2*α))) ≤ (r ^ α)⁻¹ * (z ^ α)⁻¹ * (r - z) ^ α := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [Real.rpow_neg h0.le, Real.rpow_neg hr.le, sq r hr, sq z h0]
    have : ((z ^ α)^2)⁻¹ - ((r ^ α)^2)⁻¹ =
      ((r ^ α)⁻¹ * (z ^ α)⁻¹)^2 * ((r ^ α)^2 - (z ^ α)^2) := by field_simp
    rw [this, mul_pow _ ((r-z)^α)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hq := Real.sqrt_pos.2 hp
  simp only [hK']
  rw [e1, e2, Real.rpow_neg hr.le, Real.rpow_neg hrz.le]
  rw [← mul_div_assoc, le_div_iff₀ hq]
  calc _ ≤ α * s ^ α * ((z ^ α)⁻¹ * z⁻¹) * ((r - z) ^ α)⁻¹ *
        ((r ^ α)⁻¹ * (z ^ α)⁻¹ * (r - z) ^ α) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by field_simp

lemma part2 {s α b : ℝ} (hs : 0 < s) (hα : 0 < α) (hb : 0 < b) :
    ∫⁻ z in Ioi b, ENNReal.ofReal (α * s ^ α * z ^ (-(α+1))) * ENNReal.ofReal z ^ (-α)
     = ENNReal.ofReal (s ^ α * b ^ (-(2*α)) / 2) := by
  have := tailInt (k := α * s ^ α) hb (by linarith : 0 < 2*α) (by positivity)
  rw [show s ^ α * b ^ (-(2*α)) / 2 = α * s ^ α * b ^ (-(2*α)) / (2*α) by field_simp, ← this]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  have h0 : 0 < z := hb.trans hz
  rw [ENNReal.ofReal_rpow_of_pos h0, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
    ← Real.rpow_add h0]
  congr 3; ring

lemma core {s α r : ℝ} (hs : 0 < s) (hα : 0 < α) (hα' : α ≤ 1/2) (hr : 0 < r) :
    ∫⁻ z, ENNReal.ofReal (max z (r - z)) ^ (-α) ∂(paretoMeasure s α)
      ≤ ENNReal.ofReal r ^ (-α) := by
  haveI := isProbabilityMeasure_paretoMeasure hs hα
  rcases le_or_gt r s with h | hsr
  · calc _ ≤ ∫⁻ z, ENNReal.ofReal r ^ (-α) ∂(paretoMeasure s α) := by
          apply lintegral_mono_ae
          filter_upwards [ae_ge s α] with z hz
          exact anti hα ((h.trans hz).trans (le_max_left _ _))
      _ = _ := by simp
  have sq : ∀ y : ℝ, 0 < y → y ^ (2*α) = (y ^ α)^2 := fun y hy => by
    rw [mul_comm, Real.rpow_mul hy.le]; norm_num
  have hA : 0 < r ^ α := by positivity
  have hS : 0 < s ^ α := by positivity
  rw [paretoLint s α (by fun_prop), ENNReal.ofReal_rpow_of_pos hr]
  obtain ⟨a, ha0, har, hap⟩ : ∃ a : ℝ, 0 < a ∧ a < r ∧ a ^ (2*α) = r ^ (2*α) / 2 := by
    refine ⟨r * (1/2) ^ (1/(2*α)), by positivity, ?_, ?_⟩
    · exact mul_lt_of_lt_one_right hr (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
    · rw [Real.mul_rpow hr.le (by positivity), ← Real.rpow_mul (by norm_num)]
      have : 1/(2*α)*(2*α) = 1 := by field_simp
      rw [this, Real.rpow_one]; ring
  have key : ∀ b, 0 < b →
      ∫⁻ z in Ioi b, ENNReal.ofReal (α * s ^ α * z ^ (-(α+1))) *
        ENNReal.ofReal (max z (r - z)) ^ (-α) ≤ ENNReal.ofReal (s ^ α * b ^ (-(2*α)) / 2) := by
    intro b hb
    rw [← part2 hs hα hb]
    exact lintegral_mono fun z => mul_le_mul_right (anti hα (le_max_left _ _)) _
  rcases le_or_gt a s with h | hsa
  · refine (key s hs).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 := Real.rpow_le_rpow ha0.le h (by linarith : 0 ≤ 2*α)
    rw [hap, sq r hr, sq s hs] at h2
    rw [Real.rpow_neg hs.le, Real.rpow_neg hr.le, sq s hs]
    have h3 : r ^ α ≤ 2 * s ^ α := by nlinarith
    rw [show s ^ α * ((s ^ α)^2)⁻¹ / 2 = (2 * s ^ α)⁻¹ by field_simp]
    exact inv_anti₀ hA h3
  · rw [← Ioc_union_Ioi_eq_Ioi hsa.le]
    refine (lintegral_union_le _ _ _).trans ?_
    have h1 := part1 hs hα hα' hsa har
    have h1' := le_trans
      (lintegral_mono (μ := volume.restrict (Ioc s a)) fun z =>
        mul_le_mul_right (anti hα (le_max_right z (r - z)))
          (ENNReal.ofReal (α * s ^ α * z ^ (-(α+1))))) h1
    refine (add_le_add h1' (key a ha0)).trans ?_
    have ea : a ^ (-(2*α)) = 2 * ((r ^ α)⁻¹)^2 := by
      rw [Real.rpow_neg ha0.le, hap, sq r hr]; field_simp
    have er : r ^ (-(2*α)) = ((r ^ α)⁻¹)^2 := by
      rw [Real.rpow_neg hr.le, sq r hr, inv_pow]
    have es : s ^ (-(2*α)) = ((s ^ α)⁻¹)^2 := by
      rw [Real.rpow_neg hs.le, sq s hs, inv_pow]
    have hq1 : √(a ^ (-(2*α)) - r ^ (-(2*α))) = (r ^ α)⁻¹ := by
      rw [ea, er, show 2 * ((r ^ α)⁻¹)^2 - ((r ^ α)⁻¹)^2 = ((r ^ α)⁻¹)^2 by ring]
      exact Real.sqrt_sq (by positivity)
    have hq2 : √(s ^ (-(2*α)) - r ^ (-(2*α))) ≤ (s ^ α)⁻¹ := by
      rw [es, er]
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (r ^ α)⁻¹]⟩
    have hq3 : (r ^ α)⁻¹ ≤ √(s ^ (-(2*α)) - r ^ (-(2*α))) := by
      rw [← hq1]
      apply Real.sqrt_le_sqrt
      have := Real.rpow_le_rpow_of_nonpos hs hsa.le (by linarith : -(2*α) ≤ 0)
      linarith
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (by rw [hq1]; linarith)) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hq1, ea, Real.rpow_neg hr.le]
    calc _ = s ^ α * (r ^ α)⁻¹ * √(s ^ (-(2*α)) - r ^ (-(2*α))) := by ring
      _ ≤ s ^ α * (r ^ α)⁻¹ * (s ^ α)⁻¹ := mul_le_mul_of_nonneg_left hq2 (by positivity)
      _ = _ := by field_simp

lemma step {s α : ℝ} (hs : 0 < s) (hα : 0 < α) (hα' : α ≤ 1/2) (m r : ℝ) :
    ∫⁻ z, ENNReal.ofReal (max (max z m) (r - z)) ^ (-α) ∂(paretoMeasure s α)
      ≤ ENNReal.ofReal (max m r) ^ (-α) := by
  haveI := isProbabilityMeasure_paretoMeasure hs hα
  rcases le_or_gt r m with h | h
  · calc _ ≤ ∫⁻ z, ENNReal.ofReal m ^ (-α) ∂(paretoMeasure s α) :=
          lintegral_mono fun z => anti hα ((le_max_right _ _).trans (le_max_left _ _))
      _ = _ := by simp [max_eq_left h]
  · rw [max_eq_right h.le]
    rcases le_or_gt r 0 with h0 | h0
    · rw [ENNReal.ofReal_of_nonpos h0, ENNReal.zero_rpow_of_neg (by linarith)]
      exact le_top
    · exact (lintegral_mono fun z => anti hα
        (max_le_max (le_max_left _ _) le_rfl)).trans (core hs hα hα' h0)

/-- maximum (with 0) of the losses over a finite set -/
noncomputable def M {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (S : Finset (Fin n)) (ω : Ω) : ℝ :=
  ((S.sup fun i => (X i ω).toNNReal : NNReal) : ℝ)

lemma msup {ι κ : Type*} (S : Finset κ) (g : κ → ι) :
    Measurable (fun v : ι → ℝ => ((S.sup fun i => (v (g i)).toNNReal : NNReal) : ℝ)) := by
  classical
  refine measurable_coe_nnreal_real.comp ?_
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [Finset.sup_insert]
    exact (measurable_pi_apply (g a)).real_toNNReal.sup ih

lemma indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S) :
    IndepFun (fun ω => (M X S ω, ∑ i ∈ S, X i ω)) (X j) μ := by
  have h := hind.indepFun_finset₀ S {j} (by simpa using hj) hX
  have hg : Measurable (fun v : S → ℝ =>
      (((S.attach.sup fun i => (v i).toNNReal : NNReal) : ℝ), ∑ i, v i)) :=
    (msup S.attach id).prodMk (by fun_prop)
  have hp : Measurable (fun v : ({j} : Finset (Fin n)) → ℝ => v ⟨j, by simp⟩) :=
    measurable_pi_apply _
  have h2 := h.comp hg hp
  have e : (fun ω => (M X S ω, ∑ i ∈ S, X i ω)) = (fun v : S → ℝ =>
      (((S.attach.sup fun i => (v i).toNNReal : NNReal) : ℝ), ∑ i, v i)) ∘
        fun a i => X (↑i) a := by
    funext ω
    simp only [M, Function.comp]
    congr 1
    · rw [Finset.sup_attach S (fun i => (X i ω).toNNReal)]
    · exact (Finset.sum_coe_sort S (fun i => X i ω)).symm
  rw [e]
  exact h2

lemma aem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (S : Finset (Fin n)) :
    AEMeasurable (fun ω => (M X S ω, ∑ i ∈ S, X i ω)) μ := by
  have h : AEMeasurable (fun ω i => X i ω) μ := aemeasurable_pi_lambda _ hX
  have g : Measurable (fun v : Fin n → ℝ =>
      (((S.sup fun i => (v i).toNNReal : NNReal) : ℝ), ∑ i ∈ S, v i)) :=
    (msup S id).prodMk (by fun_prop)
  exact g.comp_aemeasurable h

lemma fub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → ℝ × ℝ} {Z : Ω → ℝ} (hU : AEMeasurable U μ) (hZ : AEMeasurable Z μ)
    (h : IndepFun U Z μ) {f : (ℝ × ℝ) × ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ ω, f (U ω, Z ω) ∂μ = ∫⁻ ω, ∫⁻ z, f (U ω, z) ∂(μ.map Z) ∂μ := by
  haveI := Measure.isProbabilityMeasure_map hZ
  haveI := Measure.isProbabilityMeasure_map hU
  rw [← lintegral_map' (f := f) (g := fun ω => (U ω, Z ω)) hf.aemeasurable (hU.prodMk hZ),
    (indepFun_iff_map_prod_eq_prod_map_map hU hZ).1 h, lintegral_prod _ hf.aemeasurable,
    lintegral_map' (hf.lintegral_prod_right').aemeasurable hU]

lemma ind {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    {s : Fin n → ℝ} (hs : ∀ i, 0 < s i)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (paretoMeasure (s i) α) μ)
    (hind : iIndepFun X μ) {x : ℝ} (hx : 0 < x) (S : Finset (Fin n)) :
    ∫⁻ ω, ENNReal.ofReal (max (M X S ω) (x - ∑ i ∈ S, X i ω)) ^ (-α) ∂μ
      ≤ ENNReal.ofReal x ^ (-α) := by
  have hm := fun i => (hX i).aemeasurable
  induction S using Finset.induction_on with
  | empty => simp [M, max_eq_right hx.le]
  | insert a S ha ih =>
    refine le_trans ?_ ih
    have hf := fub (aem hm S) (hm a) (indep hm hind ha)
      (f := fun p => ENNReal.ofReal (max (max p.2 p.1.1) ((x - p.1.2) - p.2)) ^ (-α))
      (by fun_prop)
    simp only [(hX a).map_eq] at hf
    refine le_trans (lintegral_mono fun ω => anti hα ?_)
      (hf.le.trans (lintegral_mono fun ω => step (hs a) hα hα' _ _))
    simp only [M, Finset.sup_insert, Finset.sum_insert ha, NNReal.coe_max, Real.coe_toNNReal']
    refine max_le_max (max_le_max (le_max_left _ _) le_rfl) (by linarith)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_pareto_largest_loss_dominance.main := by
  intro Ω _ μ _ n α hα hα' s hs X hX hind J hJ hmax j x
  have hm := fun i => (hX i).aemeasurable
  have hge : ∀ᵐ ω ∂μ, ∀ i, s i ≤ X i ω := ae_all_iff.2 fun i => by
    have := ae_ge (s i) α
    rw [← (hX i).map_eq] at this
    exact ae_of_ae_map (hm i) this
  rcases lt_or_ge x (s j) with hx | hx
  · apply measure_mono_ae
    filter_upwards [hge] with ω h _
    exact hx.trans_le (h j)
  have hx0 : 0 < x := (hs j).trans_le hx
  have hR : μ {ω | x < X j ω} = ENNReal.ofReal (s j ^ α) * ENNReal.ofReal x ^ (-α) := by
    have := tail (hs j) hα hx
    rw [← (hX j).map_eq, Measure.map_apply_of_aemeasurable (hm j) measurableSet_Ioi] at this
    rw [ENNReal.ofReal_rpow_of_pos hx0, ← ENNReal.ofReal_mul (by have := hs j; positivity), ← this]
    rfl
  set S := Finset.univ.erase j with hS
  have hjS : j ∉ S := by simp [hS]
  set D : Set ((ℝ × ℝ) × ℝ) := {p | max p.1.1 (x - p.1.2) ≤ p.2} with hD
  have hDm : MeasurableSet D := measurableSet_le (by fun_prop) (by fun_prop)
  have hf := fub (aem hm S) (hm j) (indep hm hind hjS) (f := D.indicator 1)
    (measurable_one.indicator hDm)
  calc μ {ω | x < OMA.S_pareto_largest_loss_dominance.payment X J j ω}
      ≤ μ ((fun ω => ((M X S ω, ∑ i ∈ S, X i ω), X j ω)) ⁻¹' D) := by
        apply measure_mono_ae
        filter_upwards [hge, hmax] with ω h1 h2 h3
        change x < Set.indicator _ _ ω at h3
        by_cases hj : J ω = j
        · rw [Set.indicator_of_mem (by exact hj), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            at h3
          rw [hj] at h2
          have h4 : x - ∑ i ∈ S, X i ω ≤ X j ω := by linarith
          refine max_le ?_ h4
          have h0 : 0 ≤ X j ω := (hs j).le.trans (h1 j)
          have : (S.sup fun i => (X i ω).toNNReal) ≤ (X j ω).toNNReal :=
            Finset.sup_le fun i _ => Real.toNNReal_le_toNNReal (h2 i)
          have := NNReal.coe_le_coe.2 this
          rwa [Real.coe_toNNReal _ h0] at this
        · rw [Set.indicator_of_notMem (by exact hj)] at h3
          linarith
    _ = ∫⁻ ω, D.indicator 1 ((M X S ω, ∑ i ∈ S, X i ω), X j ω) ∂μ := by
        rw [← lintegral_indicator_one₀ (((aem hm S).prodMk (hm j)).nullMeasurable hDm)]
        rfl
    _ = _ := hf
    _ ≤ ∫⁻ ω, ENNReal.ofReal (s j ^ α) *
          ENNReal.ofReal (max (M X S ω) (x - ∑ i ∈ S, X i ω)) ^ (-α) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [(hX j).map_eq]
        refine le_trans (le_of_eq ?_) (tail_le (hs j) hα _)
        rw [← lintegral_indicator_one measurableSet_Ici]
        rfl
    _ = ENNReal.ofReal (s j ^ α) * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        rw [hR]
        exact mul_le_mul_right (ind hα hα' hs hX hind hx0 S) _
