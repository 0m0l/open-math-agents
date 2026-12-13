import OMAStatements.S_mo_306790
import Mathlib

namespace OMA.P_mo_306790

open MeasureTheory Set Filter Topology

lemma kernel_inv_eq (a : ℝ) (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) = 1 / a := by
  rw [integral_exp_mul_Ioi (by linarith) 0]
  simp [div_neg, neg_div]

lemma kernel_exp_le (a t : ℝ) (ha : 1 ≤ a) (ht : 0 < t) :
    Real.exp (-a * t) ≤ Real.exp (-t) := by
  apply Real.exp_le_exp.mpr
  nlinarith

lemma kernel_nonneg (g : ℝ → ℝ) (hg : Integrable g (volume.restrict (Ioi 0))) :
    0 ≤ ∫ y in Ioi (0 : ℝ), g y * ∫ x in Ioi (0 : ℝ), g x / (x ^ 2 + y ^ 2 + 1) := by
  have hS : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hμ
  have hgm : AEStronglyMeasurable g μ := hg.aestronglyMeasurable
  have hga : Integrable (fun x => ‖g x‖) μ := hg.norm
  have hexp : Integrable (fun t : ℝ => Real.exp (-t)) μ := integrableOn_exp_neg_Ioi 0
  have hpos : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem hS
  -- triple integrand, coordinates ((y, t), x)
  set K : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    g p.1.1 * g p.2 * Real.exp (-(p.2 ^ 2 + p.1.1 ^ 2 + 1) * p.1.2) with hK
  have hKi : Integrable K ((μ.prod μ).prod μ) := by
    have hb : Integrable (fun p : (ℝ × ℝ) × ℝ => (‖g p.1.1‖ * Real.exp (-p.1.2)) * ‖g p.2‖)
        ((μ.prod μ).prod μ) := (hga.mul_prod hexp).mul_prod hga
    refine hb.mono' ?_ ?_
    · refine ((hgm.comp_fst.comp_fst).mul hgm.comp_snd).mul ?_
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · have h1 : ∀ᵐ p ∂((μ.prod μ).prod μ), 0 < p.1.2 :=
        Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hpos)
      filter_upwards [h1] with p hp
      simp only [hK, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hge : 1 ≤ p.2 ^ 2 + p.1.1 ^ 2 + 1 := by nlinarith [sq_nonneg p.2, sq_nonneg p.1.1]
      have := kernel_exp_le (p.2 ^ 2 + p.1.1 ^ 2 + 1) p.1.2 hge hp
      have h2 : 0 ≤ |g p.1.1| * |g p.2| := by positivity
      calc |g p.1.1| * |g p.2| * Real.exp (-(p.2 ^ 2 + p.1.1 ^ 2 + 1) * p.1.2)
          ≤ |g p.1.1| * |g p.2| * Real.exp (-p.1.2) := mul_le_mul_of_nonneg_left this h2
        _ = |g p.1.1| * Real.exp (-p.1.2) * |g p.2| := by ring
  -- Step A
  have hA : ∀ y, g y * ∫ x in Ioi (0 : ℝ), g x / (x ^ 2 + y ^ 2 + 1)
      = ∫ t in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), K ((y, t), x) := by
    intro y
    have hint : Integrable (fun z : ℝ × ℝ =>
        g y * g z.1 * Real.exp (-(z.1 ^ 2 + y ^ 2 + 1) * z.2)) (μ.prod μ) := by
      have hb : Integrable (fun z : ℝ × ℝ => ‖g y‖ * (‖g z.1‖ * Real.exp (-z.2))) (μ.prod μ) :=
        (hga.mul_prod hexp).const_mul _
      refine hb.mono' ?_ ?_
      · refine (aestronglyMeasurable_const.mul hgm.comp_fst).mul ?_
        exact (Continuous.aestronglyMeasurable (by fun_prop))
      · have h1 : ∀ᵐ z ∂(μ.prod μ), 0 < z.2 := Measure.quasiMeasurePreserving_snd.ae hpos
        filter_upwards [h1] with z hz
        simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hge : 1 ≤ z.1 ^ 2 + y ^ 2 + 1 := by nlinarith [sq_nonneg z.1, sq_nonneg y]
        have := kernel_exp_le (z.1 ^ 2 + y ^ 2 + 1) z.2 hge hz
        have h2 : 0 ≤ |g y| * |g z.1| := by positivity
        calc |g y| * |g z.1| * Real.exp (-(z.1 ^ 2 + y ^ 2 + 1) * z.2)
            ≤ |g y| * |g z.1| * Real.exp (-z.2) := mul_le_mul_of_nonneg_left this h2
          _ = |g y| * (|g z.1| * Real.exp (-z.2)) := by ring
    rw [← integral_const_mul]
    have hc : ∀ x, g y * (g x / (x ^ 2 + y ^ 2 + 1)) = ∫ t in Ioi (0 : ℝ),
        g y * g x * Real.exp (-(x ^ 2 + y ^ 2 + 1) * t) := by
      intro x
      rw [integral_const_mul, kernel_inv_eq _ (by positivity)]
      ring
    simp_rw [hc]
    exact integral_integral_swap (f := fun x t => g y * g x *
      Real.exp (-(x ^ 2 + y ^ 2 + 1) * t)) hint
  -- Step B
  have hB : ∫ y in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), K ((y, t), x)
      = ∫ t in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), K ((y, t), x) :=
    integral_integral_swap (f := fun y t => ∫ x in Ioi (0 : ℝ), K ((y, t), x))
      hKi.integral_prod_left
  -- Step C
  set F : ℝ → ℝ := fun t => ∫ x in Ioi (0 : ℝ), g x * Real.exp (-(x ^ 2) * t) with hF
  have hC : ∀ t, ∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), K ((y, t), x)
      = Real.exp (-t) * (F t * F t) := by
    intro t
    have h1 : ∀ y, ∫ x in Ioi (0 : ℝ), K ((y, t), x)
        = (g y * Real.exp (-(y ^ 2) * t) * Real.exp (-t)) * F t := by
      intro y
      rw [hF, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hK]
      have : Real.exp (-(x ^ 2 + y ^ 2 + 1) * t)
          = Real.exp (-(y ^ 2) * t) * Real.exp (-t) * Real.exp (-(x ^ 2) * t) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
      rw [this]
      ring
    simp_rw [h1]
    rw [integral_mul_const, integral_mul_const]
    ring
  rw [integral_congr_ae (Eventually.of_forall hA), hB,
    integral_congr_ae (Eventually.of_forall hC)]
  exact setIntegral_nonneg hS fun t _ => mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)

/-- The weight x/(x^2+1) is square integrable on (0, inf); so is x/(x^2+c) for c at least 1. -/
lemma weight_memLp (c : ℝ) (hc : 1 ≤ c) :
    MemLp (fun x : ℝ => x / (x ^ 2 + c)) 2 (volume.restrict (Ioi 0)) := by
  have hm : Continuous (fun x : ℝ => x / (x ^ 2 + c)) :=
    continuous_id.div (by fun_prop) (fun x => by positivity)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine (integrable_inv_one_add_sq.restrict).mono' (hm.pow 2).aestronglyMeasurable (Eventually.of_forall ?_)
  intro x
  have h1 : 0 < x ^ 2 + c := by positivity
  have h2 : 0 < 1 + x ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow,
    div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h2]
  nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), mul_pos h1 h2]

/-- Products of square integrable functions are integrable. -/
lemma int_mul {f g : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    (hg : MemLp g 2 (volume.restrict (Ioi 0))) :
    Integrable (fun x => f x * g x) (volume.restrict (Ioi 0)) :=
  hf.integrable_mul hg

/-- phi y = int f x * x / (x^2+y^2+1) is continuous. -/
lemma phi_cont (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    Continuous (fun y : ℝ => ∫ x in Ioi (0 : ℝ), f x * (x / (x ^ 2 + y ^ 2 + 1))) := by
  have hb : Integrable (fun x => |f x| * (x / (x ^ 2 + 1))) (volume.restrict (Ioi 0)) :=
    int_mul hf.abs (weight_memLp 1 le_rfl)
  refine continuous_of_dominated (bound := fun x => |f x| * (x / (x ^ 2 + 1))) ?_ ?_ hb ?_
  · intro y
    exact hf.1.mul (Continuous.aestronglyMeasurable
      (continuous_id.div (by fun_prop) (fun x => by positivity)))
  · intro y
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : (0 : ℝ) < x := hx
    have hd : 0 ≤ x / (x ^ 2 + y ^ 2 + 1) := div_nonneg hx'.le (by positivity)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hd]
    gcongr
    nlinarith [sq_nonneg y]
  · refine Eventually.of_forall (fun x => ?_)
    exact continuous_const.mul (continuous_const.div (by fun_prop) (fun y => by positivity))

/-- The pole forces the numerator to vanish. -/
lemma phi_zero (x₀ : ℝ) (hx₀ : 0 < x₀) (f φ : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    (hφ : Continuous φ)
    (h : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), f y = (1 / (y - x₀)) * (y * φ y)) :
    φ x₀ = 0 := by
  by_contra hc
  set c := φ x₀ with hcdef
  have hcpos : 0 < |c| := abs_pos.mpr hc
  obtain ⟨ε, hε, hεφ⟩ := Metric.continuous_iff.mp hφ x₀ (|c| / 2) (by linarith)
  set δ := min 1 (ε / 2) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set K := (x₀ * (|c| / 2)) ^ 2 with hK
  have hKpos : 0 < K := by positivity
  have hsub : Ioo x₀ (x₀ + δ) ⊆ Ioi 0 := fun y hy => lt_trans hx₀ hy.1
  have hint : IntegrableOn (fun y => f y ^ 2) (Ioo x₀ (x₀ + δ)) := by
    have : IntegrableOn (fun y => f y ^ 2) (Ioi 0) := hf.integrable_sq
    exact this.mono_set hsub
  have hae : ∀ᵐ y ∂(volume.restrict (Ioo x₀ (x₀ + δ))),
      f y = (1 / (y - x₀)) * (y * φ y) := ae_restrict_of_ae_restrict_of_subset hsub h
  have hmem : ∀ᵐ y ∂(volume.restrict (Ioo x₀ (x₀ + δ))), y ∈ Ioo x₀ (x₀ + δ) :=
    ae_restrict_mem measurableSet_Ioo
  have hinv : IntegrableOn (fun y => (y - x₀)⁻¹) (Ioo x₀ (x₀ + δ)) := by
    refine Integrable.mono' (hint.const_mul K⁻¹)
      ((measurable_id.sub_const _).inv.aestronglyMeasurable) ?_
    filter_upwards [hae, hmem] with y hy hy'
    obtain ⟨h1, h2⟩ := hy'
    have ht : 0 < y - x₀ := by linarith
    have ht1 : y - x₀ < 1 := by linarith
    have hdist : dist y x₀ < ε := by
      rw [Real.dist_eq, abs_of_pos ht]; linarith
    have hφy := hεφ y hdist
    rw [Real.dist_eq] at hφy
    have hφlow : |c| / 2 ≤ |φ y| := by
      have := abs_sub_abs_le_abs_sub c (φ y)
      rw [abs_sub_comm] at this
      linarith
    have hyφ : x₀ * (|c| / 2) ≤ |y * φ y| := by
      rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < y)]
      exact mul_le_mul (by linarith) hφlow (by positivity) (by linarith)
    have hsq : K ≤ (y * φ y) ^ 2 := by
      rw [hK, ← sq_abs (y * φ y)]
      exact pow_le_pow_left₀ (by positivity) hyφ 2
    have hfy : f y ^ 2 = (y * φ y) ^ 2 / (y - x₀) ^ 2 := by
      rw [hy]; field_simp
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), hfy]
    rw [le_inv_mul_iff₀ hKpos]
    calc K * (y - x₀)⁻¹ = K / (y - x₀) := by ring
      _ ≤ K / (y - x₀) ^ 2 := by
        apply div_le_div_of_nonneg_left hKpos.le (by positivity)
        nlinarith
      _ ≤ (y * φ y) ^ 2 / (y - x₀) ^ 2 := by
        apply div_le_div_of_nonneg_right hsq (by positivity)
  have hII : IntervalIntegrable (fun y => (y - x₀)⁻¹) volume x₀ (x₀ + δ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr hinv
  rcases intervalIntegrable_sub_inv_iff.mp hII with h' | h'
  · linarith
  · exact h' (left_mem_uIcc)

end OMA.P_mo_306790

open MeasureTheory Set OMA.P_mo_306790 in
theorem OMA.solution : type_of% @OMA.S_mo_306790.main := by
  intro x₀ hx₀ f hf hf0 hfix
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  set φ : ℝ → ℝ := fun y => ∫ x in Ioi (0 : ℝ), f x * (x / (x ^ 2 + y ^ 2 + 1)) with hφdef
  set w : ℝ → ℝ := fun x => x / (x ^ 2 + (x₀ ^ 2 + 1)) with hwdef
  set g : ℝ → ℝ := fun x => f x * w x with hgdef
  set ψ : ℝ → ℝ := fun y => ∫ x in Ioi (0 : ℝ), g x / (x ^ 2 + y ^ 2 + 1) with hψdef
  have hwm : MemLp w 2 μ := weight_memLp (x₀ ^ 2 + 1) (by nlinarith [sq_nonneg x₀])
  have hg : Integrable g μ := int_mul hf hwm
  have hintc : ∀ c : ℝ, 1 ≤ c → Integrable (fun x => f x * (x / (x ^ 2 + c))) μ :=
    fun c hc => int_mul hf (weight_memLp c hc)
  -- step 1: the fixed point equation in terms of phi
  have h1 : ∀ᵐ y ∂μ, f y = (1 / (y - x₀)) * (y * φ y) := by
    filter_upwards [hfix] with y hy
    rw [← hy]
    unfold OMA.S_mo_306790.transform
    congr 1
    rw [hφdef, ← integral_const_mul]
    congr 1
    funext x
    ring
  -- step 2: phi vanishes at the pole
  have h2 : φ x₀ = 0 := phi_zero x₀ hx₀ f φ hf (phi_cont f hf) h1
  -- step 3: phi y = (x0^2 - y^2) psi y
  have h3 : ∀ y : ℝ, φ y = (x₀ ^ 2 - y ^ 2) * ψ y := by
    intro y
    have e : φ y = φ y - φ x₀ := by rw [h2, sub_zero]
    rw [e, hφdef]
    simp only
    have ia := hintc (y ^ 2 + 1) (by nlinarith [sq_nonneg y])
    have ib := hintc (x₀ ^ 2 + 1) (by nlinarith [sq_nonneg x₀])
    simp only [← add_assoc] at ia ib
    rw [← integral_sub ia ib, hψdef, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [hgdef, hwdef]
    have hx' : (0 : ℝ) < x := hx
    have d1 : 0 < x ^ 2 + y ^ 2 + 1 := by positivity
    have d2 : 0 < x ^ 2 + (x₀ ^ 2 + 1) := by positivity
    field_simp
    ring
  -- step 4: f y = -(y (x0 + y)) psi y almost everywhere
  have h4 : ∀ᵐ y ∂μ, f y = -(y * (x₀ + y)) * ψ y := by
    have hne : ∀ᵐ y ∂μ, y ≠ x₀ := ae_restrict_of_ae (Measure.ae_ne volume x₀)
    filter_upwards [h1, hne] with y hy hne
    rw [hy, h3 y]
    have : y - x₀ ≠ 0 := sub_ne_zero.mpr hne
    field_simp
    ring
  -- step 5: the energy identity
  set q : ℝ → ℝ := fun y => f y ^ 2 / ((y ^ 2 + (x₀ ^ 2 + 1)) * (x₀ + y)) with hqdef
  have hpos : ∀ᵐ y ∂μ, 0 < y := ae_restrict_mem measurableSet_Ioi
  have h5 : q =ᵐ[μ] fun y => -(g y * ψ y) := by
    filter_upwards [h4, hpos] with y hy hy0
    simp only [hqdef, hgdef, hwdef]
    rw [hy]
    have d1 : 0 < y ^ 2 + (x₀ ^ 2 + 1) := by positivity
    have d2 : 0 < x₀ + y := by linarith
    field_simp
  have hq0 : 0 ≤ᵐ[μ] q := by
    filter_upwards [hpos] with y hy0
    simp only [hqdef, Pi.zero_apply]
    have d2 : 0 < x₀ + y := by linarith
    positivity
  have hqi : Integrable q μ := by
    refine (hf.integrable_sq.const_mul (x₀⁻¹)).mono' ?_ ?_
    · have hm : Measurable (fun y : ℝ => ((y ^ 2 + (x₀ ^ 2 + 1)) * (x₀ + y))⁻¹) := by
        fun_prop
      refine ((hf.1.pow 2).mul hm.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall (fun y => ?_))
      simp [hqdef, div_eq_mul_inv]
    · filter_upwards [hpos] with y hy0
      simp only [hqdef]
      have d1 : 1 ≤ y ^ 2 + (x₀ ^ 2 + 1) := by nlinarith [sq_nonneg y, sq_nonneg x₀]
      have d2 : x₀ ≤ x₀ + y := by linarith
      have d3 : x₀ ≤ (y ^ 2 + (x₀ ^ 2 + 1)) * (x₀ + y) := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hx₀ d3
  have hle : ∫ y, q y ∂μ ≤ 0 := by
    rw [integral_congr_ae h5, integral_neg]
    have := kernel_nonneg g hg
    simp only [hψdef]
    linarith
  have hq : q =ᵐ[μ] 0 := by
    have hz : ∫ y, q y ∂μ = 0 := le_antisymm hle (integral_nonneg_of_ae hq0)
    exact (integral_eq_zero_iff_of_nonneg_ae hq0 hqi).1 hz
  apply hf0
  filter_upwards [hq, hpos] with y hy hy0
  simp only [hqdef, Pi.zero_apply] at hy
  have d1 : 0 < y ^ 2 + (x₀ ^ 2 + 1) := by positivity
  have d2 : 0 < x₀ + y := by linarith
  rw [div_eq_zero_iff] at hy
  rcases hy with hy | hy
  · simpa using hy
  · exact absurd hy (by positivity)
