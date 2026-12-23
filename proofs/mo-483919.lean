import OMAStatements.S_mo_483919
import Mathlib

namespace OMA.P483919

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_483919
open scoped Topology

/-! ## Real inequalities -/

lemma exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
  norm_num at this
  linarith

lemma K0 (x : ℝ) : |Real.exp x - 1 - x| ≤ 2 * x ^ 2 * Real.exp |x| := by
  have hpos : 0 ≤ Real.exp x - 1 - x := by linarith [Real.add_one_le_exp x]
  rw [abs_of_nonneg hpos]
  have h1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  rcases le_or_gt |x| 1 with hx | hx
  · have := Real.abs_exp_sub_one_sub_id_le hx
    rw [abs_of_nonneg hpos] at this
    nlinarith [sq_nonneg x]
  · rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx h1 ⊢
      have : 1 ≤ x ^ 2 := by nlinarith
      nlinarith [Real.exp_pos x]
    · rw [abs_of_neg h0] at hx h1 ⊢
      have hex : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h0.le
      have : -x ≤ x ^ 2 := by nlinarith
      nlinarith

lemma one_add_sq_le (z : ℝ) : 1 + z ^ 2 ≤ 2 * Real.exp |z| := by
  have := Real.quadratic_le_exp_of_nonneg (abs_nonneg z)
  have h2 : |z| ^ 2 = z ^ 2 := sq_abs z
  nlinarith [abs_nonneg z]

/-- The dominating function. -/
noncomputable def Bd (z : ℝ) : ℝ := (8 * z ^ 2 + 3) * Real.exp |z|

lemma K1 (t z : ℝ) (ht : t ≠ 0) (ht1 : |t| ≤ 1) :
    |(Real.exp (t * z - t ^ 2 / 2) - 1 - t * z) / t ^ 2| ≤ Bd z := by
  set a := t * z - t ^ 2 / 2 with ha
  have h0 := K0 a
  have ht2 : 0 < t ^ 2 := by positivity
  have ht2le : t ^ 2 ≤ 1 := by
    have : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
    rwa [sq_abs] at this
  have ha2 : a ^ 2 ≤ t ^ 2 * (2 * z ^ 2 + 1 / 2) := by
    have : a = t * (z - t / 2) := by rw [ha]; ring
    rw [this, mul_pow]
    have : (z - t / 2) ^ 2 ≤ 2 * z ^ 2 + 1 / 2 := by nlinarith [sq_nonneg (z + t / 2)]
    exact mul_le_mul_of_nonneg_left this ht2.le
  have haa : |a| ≤ |z| + 1 / 2 := by
    have : |a| ≤ |t * z| + |t ^ 2 / 2| := by rw [ha]; exact abs_sub _ _
    rw [abs_mul, abs_div, abs_of_pos ht2, abs_two] at this
    have : |t| * |z| ≤ |z| := by nlinarith [abs_nonneg z]
    linarith
  have hexp : Real.exp |a| ≤ 2 * Real.exp |z| := by
    calc Real.exp |a| ≤ Real.exp (|z| + 1 / 2) := Real.exp_le_exp.2 haa
      _ = Real.exp |z| * Real.exp (1 / 2) := Real.exp_add _ _
      _ ≤ Real.exp |z| * 2 := by
          exact mul_le_mul_of_nonneg_left exp_half_lt_two.le (Real.exp_pos _).le
      _ = 2 * Real.exp |z| := by ring
  have hz1 : 1 ≤ Real.exp |z| := Real.one_le_exp (abs_nonneg z)
  have key : |Real.exp a - 1 - t * z| ≤ t ^ 2 * Bd z := by
    have e1 : Real.exp a - 1 - t * z = (Real.exp a - 1 - a) - t ^ 2 / 2 := by rw [ha]; ring
    rw [e1]
    have step1 : |(Real.exp a - 1 - a) - t ^ 2 / 2| ≤ |Real.exp a - 1 - a| + t ^ 2 / 2 := by
      have := abs_sub (Real.exp a - 1 - a) (t ^ 2 / 2)
      rwa [abs_of_pos (by positivity : (0 : ℝ) < t ^ 2 / 2)] at this
    have step2 : 2 * a ^ 2 * Real.exp |a| ≤ 2 * (t ^ 2 * (2 * z ^ 2 + 1 / 2)) * (2 * Real.exp |z|) := by
      have hA : 0 ≤ a ^ 2 := sq_nonneg a
      have hE : 0 ≤ Real.exp |a| := (Real.exp_pos _).le
      have := mul_le_mul ha2 hexp hE (by positivity)
      nlinarith
    unfold Bd
    nlinarith [mul_le_mul_of_nonneg_left hz1 ht2.le]
  rw [abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
  linarith [key]

lemma K2 (z : ℝ) :
    Tendsto (fun t : ℝ => (Real.exp (t * z - t ^ 2 / 2) - 1 - t * z) / t ^ 2)
      (𝓝[≠] 0) (𝓝 ((z ^ 2 - 1) / 2)) := by
  set c : ℝ := |z| + 1 / 2 with hc
  have hc0 : 0 < c := by positivity
  -- remainder part
  set R : ℝ → ℝ := fun t => Real.exp (t * z - t ^ 2 / 2) - 1 - (t * z - t ^ 2 / 2)
    - (t * z - t ^ 2 / 2) ^ 2 / 2 with hR
  have hsplit : ∀ t : ℝ, t ≠ 0 → (Real.exp (t * z - t ^ 2 / 2) - 1 - t * z) / t ^ 2 =
      R t / t ^ 2 + ((z - t / 2) ^ 2 - 1) / 2 := by
    intro t ht
    simp only [hR]
    field_simp
    ring
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < min 1 (1 / c) := by
    have : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ))
    exact this.eventually (gt_mem_nhds (by positivity))
  have hRlim : Tendsto (fun t => R t / t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖R t / t ^ 2‖ ≤ |t| * c ^ 3 := by
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht ht0
      have ht0' : t ≠ 0 := ht0
      have ht1 : |t| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
      have htc : |t| < 1 / c := lt_of_lt_of_le ht (min_le_right _ _)
      have ha : |t * z - t ^ 2 / 2| ≤ |t| * c := by
        have : t * z - t ^ 2 / 2 = t * (z - t / 2) := by ring
        rw [this, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
        have := abs_sub z (t / 2)
        rw [abs_div, abs_two] at this
        rw [hc]; linarith
      have ha1 : |t * z - t ^ 2 / 2| ≤ 1 := by
        have : |t| * c < 1 := by
          rw [lt_div_iff₀ hc0] at htc; linarith
        linarith
      have hb := Real.exp_bound ha1 (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      norm_num at hb
      have hRt : |R t| ≤ |t * z - t ^ 2 / 2| ^ 3 := by
        simp only [hR]
        have e : Real.exp (t * z - t ^ 2 / 2) - 1 - (t * z - t ^ 2 / 2) - (t * z - t ^ 2 / 2) ^ 2 / 2
            = Real.exp (t * z - t ^ 2 / 2) - (1 + (t * z - t ^ 2 / 2) + (t * z - t ^ 2 / 2) ^ 2 / 2) := by
          ring
        rw [e]
        have h3 : 0 ≤ |t * z - t ^ 2 / 2| ^ 3 := by positivity
        linarith
      have ht2 : 0 < t ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
      have hp : |t * z - t ^ 2 / 2| ^ 3 ≤ (|t| * c) ^ 3 := by
        exact pow_le_pow_left₀ (abs_nonneg _) ha 3
      have : (|t| * c) ^ 3 = |t| * c ^ 3 * t ^ 2 := by
        rw [mul_pow, ← sq_abs t]; ring
      linarith
    have hlim0 : Tendsto (fun t : ℝ => |t| * c ^ 3) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => |t| * c ^ 3) (𝓝 0) (𝓝 (|0| * c ^ 3)) :=
        ((continuous_abs.mul continuous_const).tendsto 0)
      simp only [abs_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbound hlim0
  have hpoly : Tendsto (fun t : ℝ => ((z - t / 2) ^ 2 - 1) / 2) (𝓝[≠] 0) (𝓝 ((z ^ 2 - 1) / 2)) := by
    have : Tendsto (fun t : ℝ => ((z - t / 2) ^ 2 - 1) / 2) (𝓝 0)
        (𝓝 (((z - 0 / 2) ^ 2 - 1) / 2)) := by
      apply Continuous.tendsto
      fun_prop
    simp only [zero_div, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsum := hRlim.add hpoly
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hsplit t ht).symm

/-! ## Norm bounds -/

lemma neg_eq_of_isNorm {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] {N : V → ℝ}
    (hN : IsNorm N) (x : V) : N (-x) = N x := by
  have := hN.2.2.2.2 (-1) x
  simpa using this

lemma le_mul_norm_of_isNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : V → ℝ}
    (hN : IsNorm N) : ∃ C : ℝ, 0 ≤ C ∧ ∀ g, N g ≤ C * ‖g‖ := by
  obtain ⟨hc, hnn, hz, _, hhom⟩ := hN
  have h0 : N 0 = 0 := (hz 0).2 rfl
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 hc 0 1 one_pos
  refine ⟨2 / δ, by positivity, fun g => ?_⟩
  by_cases hg : g = 0
  · simp [hg, h0]
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg
  set s : ℝ := δ / (2 * ‖g‖) with hs
  have hspos : 0 < s := by positivity
  have hsg : s * ‖g‖ = δ / 2 := by rw [hs]; field_simp
  have hdist : dist (s • g) 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hspos, hsg]
    linarith
  have h1 := hδ' (s • g) hdist
  rw [Real.dist_eq, h0, sub_zero, hhom, abs_of_pos hspos,
    abs_of_nonneg (mul_nonneg hspos.le (hnn g))] at h1
  have key : δ * N g < 2 * ‖g‖ := by
    have := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < 2 * ‖g‖)
    have e : s * N g * (2 * ‖g‖) = δ * N g := by rw [hs]; field_simp
    rw [e, one_mul] at this
    exact this
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

/-! ## Gaussian integrability -/

lemma integrable_pow_exp_abs (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun z : ℝ => |z| ^ n * Real.exp (c * |z|)) (gaussianReal 0 1) := by
  have h := integrable_pow_abs_mul_exp_add_of_integrable_exp_mul (X := id)
    (μ := gaussianReal 0 1) (v := 0) (t := c + 1) (x := c)
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) _)
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) _) hc
    (by rw [abs_of_pos (by linarith)]; linarith) n
  simpa using h

lemma integrable_of_le_pow_exp {h : ℝ → ℝ} (hcont : Continuous h) (n : ℕ) (c K : ℝ) (hc : 0 ≤ c)
    (hb : ∀ z, |h z| ≤ K * (|z| ^ n * Real.exp (c * |z|))) :
    Integrable h (gaussianReal 0 1) :=
  ((integrable_pow_exp_abs n c hc).const_mul K).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)

section PartA

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma norm_prod_le' (g : ℝ × E) : ‖g‖ ≤ |g.1| + ‖g.2‖ := by
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · rw [Real.norm_eq_abs]; linarith [norm_nonneg g.2]
  · linarith [abs_nonneg g.1]

lemma integrable_mul_N {N : ℝ × E → ℝ} (hN : IsNorm N) {h : ℝ → ℝ} (hc : Continuous h)
    (h1 : Integrable h (gaussianReal 0 1))
    (h2 : Integrable (fun z => h z * |z|) (gaussianReal 0 1)) :
    Integrable (fun g : ℝ × E => h g.1 * N g) ((gaussianReal 0 1).prod (stdGaussian E)) := by
  obtain ⟨C, hC0, hC⟩ := le_mul_norm_of_isNorm hN
  have hν : Integrable (fun w : E => ‖w‖) (stdGaussian E) := IsGaussian.integrable_id.norm
  have h2' : Integrable (fun z => |h z| * |z|) (gaussianReal 0 1) := by
    simpa [abs_mul] using h2.abs
  have hb : Integrable (fun g : ℝ × E => C * (|h g.1| * |g.1| + |h g.1| * ‖g.2‖))
      ((gaussianReal 0 1).prod (stdGaussian E)) := by
    refine Integrable.const_mul ?_ C
    exact (h2'.comp_fst _).add (h1.abs.smul_prod hν)
  refine hb.mono' ?_ (ae_of_all _ fun g => ?_)
  · exact ((hc.comp continuous_fst).mul hN.1).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hN.2.1 g)]
    calc |h g.1| * N g ≤ |h g.1| * (C * ‖g‖) := mul_le_mul_of_nonneg_left (hC g) (abs_nonneg _)
      _ ≤ |h g.1| * (C * (|g.1| + ‖g.2‖)) := by
          gcongr
          exact norm_prod_le' g
      _ = C * (|h g.1| * |g.1| + |h g.1| * ‖g.2‖) := by ring

lemma tilt (t : ℝ) : gaussianReal t 1 =
    (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (Real.exp (t * x - t ^ 2 / 2))) := by
  ext s hs
  rw [gaussianReal_apply t one_ne_zero s, withDensity_apply _ hs,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma shift_integral (t : ℝ) (f : ℝ × E → ℝ) :
    ∫ g, f (g + (t, 0)) ∂((gaussianReal 0 1).prod (stdGaussian E)) =
      ∫ g, Real.exp (t * g.1 - t ^ 2 / 2) * f g ∂((gaussianReal 0 1).prod (stdGaussian E)) := by
  have hmap : ((gaussianReal 0 1).prod (stdGaussian E)).map
      (MeasurableEquiv.addRight ((t, 0) : ℝ × E)) =
      ((gaussianReal 0 1).withDensity
        (fun x => ENNReal.ofReal (Real.exp (t * x - t ^ 2 / 2)))).prod (stdGaussian E) := by
    have e1 : (⇑(MeasurableEquiv.addRight ((t, 0) : ℝ × E))) = Prod.map (· + t) id := by
      funext g
      ext <;> simp
    rw [e1, ← Measure.map_prod_map _ _ (measurable_add_const t) measurable_id, Measure.map_id,
      gaussianReal_map_add_const, zero_add, tilt]
  have h := integral_map_equiv (MeasurableEquiv.addRight ((t, 0) : ℝ × E)) f
    (μ := (gaussianReal 0 1).prod (stdGaussian E))
  rw [hmap, prod_withDensity_left (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  rw [show (fun g => f (g + ((t, 0) : ℝ × E))) =
      fun g => f ((MeasurableEquiv.addRight ((t, 0) : ℝ × E)) g) from rfl, ← h]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma map_neg_prod :
    ((gaussianReal 0 1).prod (stdGaussian E)).map (MeasurableEquiv.neg (ℝ × E)) =
      (gaussianReal 0 1).prod (stdGaussian E) := by
  have e1 : (⇑(MeasurableEquiv.neg (ℝ × E))) =
      Prod.map (fun x : ℝ => -x) (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) := by
    funext g
    ext <;> simp
  rw [e1, ← Measure.map_prod_map _ _ measurable_neg
    (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).continuous.measurable, gaussianReal_map_neg,
    neg_zero, stdGaussian_map]

lemma integral_fst_mul_eq_zero {N : ℝ × E → ℝ} (hN : IsNorm N) :
    ∫ g, g.1 * N g ∂((gaussianReal 0 1).prod (stdGaussian E)) = 0 := by
  have h := integral_map_equiv (MeasurableEquiv.neg (ℝ × E)) (fun g : ℝ × E => g.1 * N g)
    (μ := (gaussianReal 0 1).prod (stdGaussian E))
  rw [map_neg_prod] at h
  have e : ∀ g : ℝ × E, (fun g : ℝ × E => g.1 * N g) ((MeasurableEquiv.neg (ℝ × E)) g) =
      -(g.1 * N g) := by
    intro g
    simp [neg_eq_of_isNorm hN]
  simp only [e, integral_neg] at h
  linarith

theorem partA (N : (ℝ × E) → ℝ) (hN : IsNorm N) :
    let μ := (gaussianReal 0 1).prod (stdGaussian E)
    (∀ t : ℝ, increment μ N (t, 0) =
      (∫ g, Real.exp (t * g.1 - t ^ 2 / 2) * N g ∂μ) - ∫ g, N g ∂μ) ∧
    Tendsto (fun t : ℝ => increment μ N (t, 0) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (𝓝 ((∫ g, (g.1 ^ 2 - 1) * N g ∂μ) / 2)) := by
  intro μ
  have hA1 : ∀ t : ℝ, increment μ N (t, 0) =
      (∫ g, Real.exp (t * g.1 - t ^ 2 / 2) * N g ∂μ) - ∫ g, N g ∂μ := by
    intro t
    simp only [increment, μ]
    rw [shift_integral]
  refine ⟨hA1, ?_⟩
  -- integrability facts
  have hIN : Integrable (fun g : ℝ × E => (1 : ℝ) * N g) μ := by
    refine integrable_mul_N hN (h := fun _ => (1 : ℝ)) continuous_const ?_ ?_
    · exact integrable_of_le_pow_exp continuous_const 0 0 1 le_rfl (fun z => by simp)
    · refine integrable_of_le_pow_exp (by fun_prop) 1 0 1 le_rfl (fun z => ?_)
      simp
  have hIz : Integrable (fun g : ℝ × E => g.1 * N g) μ := by
    refine integrable_mul_N hN (h := fun z => z) continuous_id ?_ ?_
    · refine integrable_of_le_pow_exp continuous_id 1 0 1 le_rfl (fun z => ?_)
      simp
    · refine integrable_of_le_pow_exp (by fun_prop) 2 0 1 le_rfl (fun z => ?_)
      simp [abs_mul, sq]
  have hIe : ∀ t : ℝ, Integrable (fun g : ℝ × E => Real.exp (t * g.1 - t ^ 2 / 2) * N g) μ := by
    intro t
    have hle : ∀ z : ℝ, Real.exp (t * z - t ^ 2 / 2) ≤ Real.exp (|t| * |z|) := by
      intro z
      apply Real.exp_le_exp.2
      have : t * z ≤ |t| * |z| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith [sq_nonneg t]
    refine integrable_mul_N hN (h := fun z => Real.exp (t * z - t ^ 2 / 2)) (by fun_prop) ?_ ?_
    · refine integrable_of_le_pow_exp (by fun_prop) 0 |t| 1 (abs_nonneg t) (fun z => ?_)
      rw [abs_of_pos (Real.exp_pos _)]
      simpa using hle z
    · refine integrable_of_le_pow_exp (by fun_prop) 1 |t| 1 (abs_nonneg t) (fun z => ?_)
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
      simp only [pow_one, one_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hle z) (abs_nonneg z)
  have hzero : ∫ g, g.1 * N g ∂μ = 0 := integral_fst_mul_eq_zero hN
  -- the dominated convergence
  set F : ℝ → ℝ × E → ℝ := fun t g =>
    ((Real.exp (t * g.1 - t ^ 2 / 2) - 1 - t * g.1) / t ^ 2) * N g with hF
  have heq : ∀ t : ℝ, t ≠ 0 → ∫ g, F t g ∂μ = increment μ N (t, 0) / t ^ 2 := by
    intro t ht
    have e : (fun g => F t g) = fun g =>
        ((Real.exp (t * g.1 - t ^ 2 / 2) * N g - 1 * N g) - t * (g.1 * N g)) / t ^ 2 := by
      funext g
      simp only [hF]
      ring
    have hsub : Integrable (fun g : ℝ × E => Real.exp (t * g.1 - t ^ 2 / 2) * N g - 1 * N g) μ :=
      (hIe t).sub hIN
    have hzt : Integrable (fun g : ℝ × E => t * (g.1 * N g)) μ := hIz.const_mul t
    rw [e, integral_div, integral_sub hsub hzt,
      integral_sub (hIe t) hIN, integral_const_mul t (fun a : ℝ × E => a.1 * N a), hzero, hA1 t]
    simp
  have hB : Integrable (fun g : ℝ × E => Bd g.1 * N g) μ := by
    have hBb : ∀ z : ℝ, |Bd z| ≤ 22 * (|z| ^ 0 * Real.exp (2 * |z|)) := by
      intro z
      unfold Bd
      have h1 := one_add_sq_le z
      have hp : 0 < Real.exp |z| := Real.exp_pos _
      rw [abs_of_pos (by positivity), pow_zero, one_mul,
        show 2 * |z| = |z| + |z| by ring, Real.exp_add]
      nlinarith [sq_nonneg z]
    refine integrable_mul_N hN (h := Bd) (by unfold Bd; fun_prop) ?_ ?_
    · exact integrable_of_le_pow_exp (by unfold Bd; fun_prop) 0 2 22 (by norm_num) hBb
    · refine integrable_of_le_pow_exp (by unfold Bd; fun_prop) 1 2 22 (by norm_num) (fun z => ?_)
      rw [abs_mul, abs_abs, pow_one]
      have := hBb z
      rw [pow_zero, one_mul] at this
      calc |Bd z| * |z| ≤ 22 * Real.exp (2 * |z|) * |z| :=
            mul_le_mul_of_nonneg_right this (abs_nonneg z)
        _ = 22 * (|z| * Real.exp (2 * |z|)) := by ring
  have hlim : Tendsto (fun t => ∫ g, F t g ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ g, ((g.1 ^ 2 - 1) / 2) * N g ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun g => Bd g.1 * N g) ?_ ?_ hB ?_
    · refine Eventually.of_forall fun t => ?_
      have : Continuous (F t) := by
        simp only [hF]
        have := hN.1
        fun_prop
      exact this.aestronglyMeasurable
    · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 := by
        have : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_abs.tendsto (0 : ℝ))
        exact this.eventually (gt_mem_nhds one_pos)
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht ht0
      refine ae_of_all _ fun g => ?_
      simp only [hF]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hN.2.1 g)]
      exact mul_le_mul_of_nonneg_right (K1 t g.1 ht0 ht.le) (hN.2.1 g)
    · exact ae_of_all _ fun g => (K2 g.1).mul_const (N g)
  have htarget : (∫ g, (g.1 ^ 2 - 1) * N g ∂μ) / 2 = ∫ g, ((g.1 ^ 2 - 1) / 2) * N g ∂μ := by
    rw [← integral_div]
    congr 1
    funext g
    ring
  rw [htarget]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact heq t ht

end PartA

/-! ## Part B -/

section PartB

/-- The norm `|x₁| + max |x₂| (M |x₃|)`. -/
noncomputable def Nn (M : ℝ) (x : ℝ × ℝ × ℝ) : ℝ := |x.1| + max |x.2.1| (M * |x.2.2|)

lemma isNorm_Nn (M : ℝ) (hM : 0 < M) : IsNorm (Nn M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Nn; fun_prop
  · intro x; unfold Nn; positivity
  · intro x
    constructor
    · intro h
      unfold Nn at h
      have h1 : 0 ≤ |x.1| := abs_nonneg _
      have h2 : |x.2.1| ≤ max |x.2.1| (M * |x.2.2|) := le_max_left _ _
      have h3 : M * |x.2.2| ≤ max |x.2.1| (M * |x.2.2|) := le_max_right _ _
      have h4 : 0 ≤ |x.2.1| := abs_nonneg _
      have h5 : 0 ≤ M * |x.2.2| := by positivity
      have a1 : x.1 = 0 := abs_eq_zero.1 (by linarith)
      have a2 : x.2.1 = 0 := abs_eq_zero.1 (by linarith)
      have a3 : x.2.2 = 0 := by
        have : M * |x.2.2| = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact abs_eq_zero.1 h
      exact Prod.ext a1 (Prod.ext a2 a3)
    · intro h; subst h; simp [Nn]
  · intro x y
    unfold Nn
    simp only [Prod.fst_add, Prod.snd_add]
    have e1 := abs_add_le x.1 y.1
    have e2 := abs_add_le x.2.1 y.2.1
    have e3 := abs_add_le x.2.2 y.2.2
    have : max |x.2.1 + y.2.1| (M * |x.2.2 + y.2.2|) ≤
        max |x.2.1| (M * |x.2.2|) + max |y.2.1| (M * |y.2.2|) := by
      apply max_le
      · linarith [le_max_left |x.2.1| (M * |x.2.2|), le_max_left |y.2.1| (M * |y.2.2|)]
      · have : M * |x.2.2 + y.2.2| ≤ M * |x.2.2| + M * |y.2.2| := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left e3 hM.le
        linarith [le_max_right |x.2.1| (M * |x.2.2|), le_max_right |y.2.1| (M * |y.2.2|)]
    linarith
  · intro a x
    unfold Nn
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul]
    rw [mul_add, show M * (|a| * |x.2.2|) = |a| * (M * |x.2.2|) by ring,
      ← mul_max_of_nonneg _ _ (abs_nonneg a)]

noncomputable abbrev γ1 : Measure ℝ := gaussianReal 0 1
noncomputable abbrev μ3 : Measure (ℝ × ℝ × ℝ) := γ1.prod (γ1.prod γ1)

lemma map_neg_μ3 : μ3.map (MeasurableEquiv.neg (ℝ × ℝ × ℝ)) = μ3 := by
  have e1 : (⇑(MeasurableEquiv.neg (ℝ × ℝ × ℝ))) =
      Prod.map (fun x : ℝ => -x) (Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x)) := by
    funext g
    ext <;> simp
  rw [e1, ← Measure.map_prod_map _ _ measurable_neg (measurable_neg.prodMap measurable_neg),
    ← Measure.map_prod_map _ _ measurable_neg measurable_neg, gaussianReal_map_neg, neg_zero]

lemma integral_neg_μ3 (f : ℝ × ℝ × ℝ → ℝ) : ∫ g, f (-g) ∂μ3 = ∫ g, f g ∂μ3 := by
  have h := integral_map_equiv (MeasurableEquiv.neg (ℝ × ℝ × ℝ)) f (μ := μ3)
  rw [map_neg_μ3] at h
  rw [h]
  rfl

lemma integrable_abs_γ : Integrable (fun z : ℝ => |z|) γ1 :=
  integrable_of_le_pow_exp continuous_abs 1 0 1 le_rfl (fun z => by simp)

lemma integrable_Nn (M : ℝ) (hM : 0 < M) (x : ℝ × ℝ × ℝ) :
    Integrable (fun g => Nn M (g + x)) μ3 := by
  have hb : Integrable (fun g : ℝ × ℝ × ℝ => (|g.1| + |g.2.1| + M * |g.2.2|) + Nn M x) μ3 := by
    refine Integrable.add ?_ (integrable_const _)
    refine Integrable.add (Integrable.add ?_ ?_) ?_
    · exact integrable_abs_γ.comp_fst _
    · exact (integrable_abs_γ.comp_fst γ1).comp_snd γ1
    · exact ((integrable_abs_γ.comp_snd γ1).comp_snd γ1).const_mul M
  refine hb.mono' ?_ (ae_of_all _ fun g => ?_)
  · have : Continuous (fun g => Nn M (g + x)) := by unfold Nn; fun_prop
    exact this.aestronglyMeasurable
  · have hN := isNorm_Nn M hM
    rw [Real.norm_eq_abs, abs_of_nonneg (hN.2.1 _)]
    have h1 := hN.2.2.2.1 g x
    have h2 : Nn M g ≤ |g.1| + |g.2.1| + M * |g.2.2| := by
      unfold Nn
      have := max_le_add_of_nonneg (abs_nonneg g.2.1) (by positivity : 0 ≤ M * |g.2.2|)
      linarith
    linarith

lemma increment_sym (M : ℝ) (hM : 0 < M) (x : ℝ × ℝ × ℝ) :
    increment μ3 (Nn M) x =
      ∫ g, ((Nn M (g + x) + Nn M (g + -x)) / 2 - Nn M g) ∂μ3 := by
  have hN := isNorm_Nn M hM
  have hs : ∫ g, Nn M (g + -x) ∂μ3 = ∫ g, Nn M (g + x) ∂μ3 := by
    rw [← integral_neg_μ3 (fun g => Nn M (g + x))]
    congr 1
    funext g
    rw [show -g + x = -(g + -x) by abel, neg_eq_of_isNorm hN]
  have i1 := integrable_Nn M hM x
  have i2 := integrable_Nn M hM (-x)
  have i0 : Integrable (fun g => Nn M g) μ3 := by
    simpa using integrable_Nn M hM 0
  have i12 : Integrable (fun g => (Nn M (g + x) + Nn M (g + -x)) / 2) μ3 := (i1.add i2).div_const 2
  rw [integral_sub i12 i0, integral_div, integral_add i1 i2, hs]
  unfold increment
  ring

lemma increment_sym_nonneg_integrand (M : ℝ) (hM : 0 < M) (x g : ℝ × ℝ × ℝ) :
    0 ≤ (Nn M (g + x) + Nn M (g + -x)) / 2 - Nn M g := by
  have hN := isNorm_Nn M hM
  have := hN.2.2.2.1 (g + x) (g + -x)
  have h2 : Nn M ((g + x) + (g + -x)) = 2 * Nn M g := by
    rw [show (g + x) + (g + -x) = (2 : ℝ) • g by rw [two_smul]; abel, hN.2.2.2.2, abs_two]
  linarith

lemma increment_nonneg (M : ℝ) (hM : 0 < M) (x : ℝ × ℝ × ℝ) : 0 ≤ increment μ3 (Nn M) x := by
  rw [increment_sym M hM x]
  exact integral_nonneg fun g => increment_sym_nonneg_integrand M hM x g

/-- The symmetric second difference of `|·|`. -/
noncomputable def hP (t z : ℝ) : ℝ := (|z + t| + |z - t|) / 2 - |z|

lemma hP_nonneg (t z : ℝ) : 0 ≤ hP t z := by
  unfold hP
  have := abs_add_le (z + t) (z - t)
  rw [show z + t + (z - t) = 2 * z by ring, abs_mul, abs_two] at this
  linarith

lemma hP_le (t z : ℝ) (ht : 0 < t) : hP t z ≤ t := by
  unfold hP
  have h1 := abs_add_le z t
  have h2 := abs_sub z t
  rw [abs_of_pos ht] at h1 h2
  linarith

/-- The first increment does not depend on `M` and is positive. -/
lemma increment_first (t : ℝ) (ht : 0 < t) :
    ∃ P : ℝ, 0 < P ∧ ∀ M : ℝ, 0 < M → increment μ3 (Nn M) (t, 0, 0) = P := by
  refine ⟨∫ g, hP t g.1 ∂μ3, ?_, ?_⟩
  · have hint : Integrable (fun g : ℝ × ℝ × ℝ => hP t g.1) μ3 := by
      refine Integrable.comp_fst ?_ _
      refine (integrable_const t).mono' ?_ (ae_of_all _ fun z => ?_)
      · have : Continuous (hP t) := by unfold hP; fun_prop
        exact this.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (hP_nonneg t z)]
        exact hP_le t z ht
    have hnn : (0 : ℝ × ℝ × ℝ → ℝ) ≤ fun g => hP t g.1 := fun g => hP_nonneg t g.1
    rw [integral_pos_iff_support_of_nonneg hnn hint]
    have hsub : (Set.Ioo (-t) t) ×ˢ (Set.univ : Set (ℝ × ℝ)) ⊆
        Function.support (fun g : ℝ × ℝ × ℝ => hP t g.1) := by
      rintro ⟨z, w⟩ ⟨hz, -⟩
      rw [Function.mem_support]
      simp only [Set.mem_Ioo] at hz
      unfold hP
      rw [abs_of_pos (by linarith : 0 < z + t), abs_of_neg (by linarith : z - t < 0)]
      have : |z| < t := abs_lt.2 hz
      intro h0
      linarith
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod, measure_univ, mul_one]
    have hvol : volume (Set.Ioo (-t) t) ≠ 0 := by
      rw [Real.volume_Ioo]
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      linarith
    exact pos_iff_ne_zero.2 fun h0 =>
      hvol ((gaussianReal_absolutelyContinuous' 0 one_ne_zero) h0)
  · intro M hM
    rw [increment_sym M hM]
    congr 1
    funext g
    simp only [Nn, hP, Prod.fst_add, Prod.snd_add, Prod.neg_mk, Prod.fst_neg, Prod.snd_neg,
      neg_zero, add_zero]
    rw [← sub_eq_add_neg]
    ring

lemma increment_second_tendsto (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => increment μ3 (Nn ((n : ℝ) + 1)) (0, t, 0)) atTop (𝓝 0) := by
  have e : ∀ n : ℕ, increment μ3 (Nn ((n : ℝ) + 1)) (0, t, 0) =
      ∫ g, (max |g.2.1 + t| (((n : ℝ) + 1) * |g.2.2|) - max |g.2.1| (((n : ℝ) + 1) * |g.2.2|))
        ∂μ3 := by
    intro n
    have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    unfold increment
    rw [← integral_sub (integrable_Nn _ hM _) (by simpa using integrable_Nn _ hM 0)]
    congr 1
    funext g
    simp only [Nn, Prod.fst_add, Prod.snd_add, add_zero]
    ring
  simp_rw [e]
  have hae : ∀ᵐ g ∂μ3, g.2.2 ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    have : {g : ℝ × ℝ × ℝ | g.2.2 = 0} = Set.univ ×ˢ (Set.univ ×ˢ {0}) := by
      ext g; simp
    rw [this, Measure.prod_prod, Measure.prod_prod]
    haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    simp
  rw [show (0 : ℝ) = ∫ g : ℝ × ℝ × ℝ, (0 : ℝ) ∂μ3 by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => t) ?_ (integrable_const t) ?_ ?_
  · intro n
    have : Continuous (fun g : ℝ × ℝ × ℝ =>
        max |g.2.1 + t| (((n : ℝ) + 1) * |g.2.2|) - max |g.2.1| (((n : ℝ) + 1) * |g.2.2|)) := by
      fun_prop
    exact this.aestronglyMeasurable
  · intro n
    refine ae_of_all _ fun g => ?_
    rw [Real.norm_eq_abs]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := abs_abs_sub_abs_le_abs_sub (g.2.1 + t) g.2.1
    rw [add_sub_cancel_left, abs_of_pos ht] at this
    exact this
  · filter_upwards [hae] with g hg
    have hpos : 0 < |g.2.2| := abs_pos.2 hg
    obtain ⟨n0, hn0⟩ := exists_nat_gt ((|g.2.1| + t) / |g.2.2|)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n0] with n hn
    have hbig : |g.2.1| + t ≤ ((n : ℝ) + 1) * |g.2.2| := by
      rw [div_lt_iff₀ hpos] at hn0
      have : (n0 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have h1 : |g.2.1 + t| ≤ ((n : ℝ) + 1) * |g.2.2| := by
      have := abs_add_le g.2.1 t
      rw [abs_of_pos ht] at this
      linarith
    have h2 : |g.2.1| ≤ ((n : ℝ) + 1) * |g.2.2| := by linarith
    rw [max_eq_right h1, max_eq_right h2, sub_self]

theorem partB : ∀ t K : ℝ, 0 < t → 0 < K →
      let γ := gaussianReal 0 1
      let μ := γ.prod (γ.prod γ)
      ∃ N : (ℝ × ℝ × ℝ) → ℝ, IsNorm N ∧
        N (t, 0, 0) = t ∧ N (0, t, 0) = t ∧
        0 < increment μ N (t, 0, 0) ∧ 0 ≤ increment μ N (0, t, 0) ∧
        K * increment μ N (0, t, 0) < increment μ N (t, 0, 0) := by
  intro t K ht hK γ μ
  obtain ⟨P, hP, hPeq⟩ := increment_first t ht
  have hlim := (increment_second_tendsto t ht).const_mul K
  rw [mul_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hP)).exists
  have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨Nn ((n : ℝ) + 1), isNorm_Nn _ hM, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Nn, abs_of_pos ht]
  · simp [Nn, abs_of_pos ht, ht.le]
  · show 0 < increment μ3 _ _
    rw [hPeq _ hM]; exact hP
  · exact increment_nonneg _ hM _
  · show K * increment μ3 _ _ < increment μ3 _ _
    rw [hPeq _ hM]; exact hn

end PartB

theorem solution' :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
      (N : (ℝ × E) → ℝ), IsNorm N →
      let μ := (gaussianReal 0 1).prod (stdGaussian E)
      (∀ t : ℝ, increment μ N (t, 0) =
        (∫ g, Real.exp (t * g.1 - t ^ 2 / 2) * N g ∂μ) - ∫ g, N g ∂μ) ∧
      Tendsto (fun t : ℝ => increment μ N (t, 0) / t ^ 2)
        (nhdsWithin 0 {0}ᶜ) (𝓝 ((∫ g, (g.1 ^ 2 - 1) * N g ∂μ) / 2))) ∧
    (∀ t K : ℝ, 0 < t → 0 < K →
      let γ := gaussianReal 0 1
      let μ := γ.prod (γ.prod γ)
      ∃ N : (ℝ × ℝ × ℝ) → ℝ, IsNorm N ∧
        N (t, 0, 0) = t ∧ N (0, t, 0) = t ∧
        0 < increment μ N (t, 0, 0) ∧ 0 ≤ increment μ N (0, t, 0) ∧
        K * increment μ N (0, t, 0) < increment μ N (t, 0, 0)) :=
  ⟨fun E _ _ _ _ _ N hN => partA N hN, partB⟩

end OMA.P483919

theorem OMA.solution : type_of% @OMA.S_mo_483919.main := OMA.P483919.solution'
