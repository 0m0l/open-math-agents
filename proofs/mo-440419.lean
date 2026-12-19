import OMAStatements.S_mo_440419
import Mathlib

open MeasureTheory Filter Topology in
/-- exponential decay beats polynomial decay, with explicit constant -/
lemma OMA.aux_exp_le (t : ℝ) (ht : 0 < t) (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    Real.exp (-t * r) ≤ (max 1 ((n : ℝ) / t)) ^ n * (1 + r) ^ (-(n : ℝ)) := by
  set c : ℝ := max 1 ((n : ℝ) / t) with hc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc2 : (n : ℝ) / t ≤ c := le_max_right _ _
  have h1 : 1 + r ≤ c * Real.exp (t * r / n) := by
    have h2 : t * r / n + 1 ≤ Real.exp (t * r / n) := Real.add_one_le_exp _
    have h3 : 1 + r ≤ c * (t * r / n + 1) := by
      have h4 : r ≤ c * (t * r / n) := by
        have : r = (n / t) * (t * r / n) := by field_simp
        calc r = (n / t) * (t * r / n) := this
          _ ≤ c * (t * r / n) := by
            apply mul_le_mul_of_nonneg_right hc2
            positivity
      nlinarith
    calc 1 + r ≤ c * (t * r / n + 1) := h3
      _ ≤ c * Real.exp (t * r / n) := by
        apply mul_le_mul_of_nonneg_left h2 (by linarith)
  have h5 : (1 + r) ^ n ≤ c ^ n * Real.exp (t * r) := by
    have h6 : (1 + r) ^ n ≤ (c * Real.exp (t * r / n)) ^ n :=
      pow_le_pow_left₀ (by linarith) h1 n
    have h7 : Real.exp (t * r / n) ^ n = Real.exp (t * r) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    rw [mul_pow, h7] at h6
    exact h6
  have hpos : (0 : ℝ) < (1 + r) ^ n := by positivity
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast, neg_mul, Real.exp_neg]
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

lemma OMA.aux_symbol_le (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 1 / 2 ≤ s) (r : ℝ) (hr : 0 ≤ r) :
    Real.exp (-t * r ^ (2 * s)) ≤ Real.exp t * Real.exp (-t * r) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : r ≤ 1 + r ^ (2 * s) := by
    rcases le_total r 1 with h1 | h1
    · have := Real.rpow_nonneg hr (2 * s)
      linarith
    · have h2 : r ^ (1 : ℝ) ≤ r ^ (2 * s) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      rw [Real.rpow_one] at h2
      linarith
  nlinarith

open MeasureTheory Filter Topology in
lemma OMA.aux_P_one (d : ℕ) (t : ℝ) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    OMA.S_mo_440419.P d 1 t x = ((OMA.S_mo_440419.heat d t x : ℝ) : ℂ) := by
  unfold OMA.S_mo_440419.P OMA.S_mo_440419.heat
  have h1 : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
        ((Real.exp (-t * ‖ξ‖ ^ ((2 : ℝ) * 1)) : ℝ) : ℂ) =
      Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) := by
    intro ξ
    rw [mul_one, Real.rpow_two, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h1]
  have hb : 0 < (t : ℂ).re := by simpa using ht
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb Complex.I x]
  rw [finrank_euclideanSpace_fin]
  have hpt : (0 : ℝ) ≤ Real.pi / t := by positivity
  have h2 : ((Real.pi : ℂ) / (t : ℂ)) ^ ((d : ℂ) / 2) =
      (((Real.pi / t) ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hpt]
    push_cast
    rfl
  have h3 : Complex.exp (Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * (t : ℂ))) =
      ((Real.exp (-‖x‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.I_sq]
    congr 1
    push_cast
    ring
  rw [h2, h3]
  have h4 : ((2 * Real.pi)⁻¹) ^ d * (Real.pi / t) ^ ((d : ℝ) / 2) =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
    have hpi := Real.pi_pos
    have e1 : ((2 * Real.pi)⁻¹) ^ d = ((2 * Real.pi) ^ (2 : ℝ)) ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_mul (by positivity)]
      have : (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) := by ring
      rw [this, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
    have e2 : (Real.pi / t) ^ ((d : ℝ) / 2) = (t / Real.pi) ^ (-(d : ℝ) / 2) := by
      have : -(d : ℝ) / 2 = -((d : ℝ) / 2) := by ring
      rw [this, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [e1, e2, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [Real.rpow_two]
    field_simp
    ring
  rw [← h4]
  push_cast
  ring

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_440419.main := by
  intro d t ht ε hε
  let E := EuclideanSpace ℝ (Fin d)
  let a : ℝ → E → ℝ := fun s ξ => Real.exp (-t * ‖ξ‖ ^ (2 * s))
  let n : ℕ := d + 1
  let c : ℝ := max 1 ((n : ℝ) / t)
  let g : E → ℝ := fun ξ => Real.exp t * (c ^ n * (1 + ‖ξ‖) ^ (-(n : ℝ)))
  have hg : Integrable g := by
    have h0 : Integrable (fun ξ : E => (1 + ‖ξ‖) ^ (-(n : ℝ))) := by
      apply integrable_one_add_norm
      rw [finrank_euclideanSpace_fin]
      simp [n]
    exact (h0.const_mul _).const_mul _
  have hbound : ∀ s : ℝ, 1 / 2 ≤ s → ∀ ξ : E, a s ξ ≤ g ξ := by
    intro s hs ξ
    have h1 := OMA.aux_symbol_le t ht s hs ‖ξ‖ (norm_nonneg _)
    have h2 := OMA.aux_exp_le t ht n (Nat.succ_pos d) ‖ξ‖ (norm_nonneg _)
    calc a s ξ ≤ Real.exp t * Real.exp (-t * ‖ξ‖) := h1
      _ ≤ g ξ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos t).le
  have hapos : ∀ s ξ, 0 < a s ξ := fun s ξ => Real.exp_pos _
  have hmeas : ∀ s : ℝ, Measurable (a s) := by
    intro s
    show Measurable fun ξ : E => Real.exp (-t * ‖ξ‖ ^ (2 * s))
    fun_prop
  have hint : ∀ s : ℝ, 1 / 2 ≤ s → Integrable (a s) := by
    intro s hs
    refine hg.mono' (hmeas s).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (hapos s ξ).le]
    exact hbound s hs ξ
  have hhalf : ∀ᶠ s in 𝓝[<] (1 : ℝ), (1 : ℝ) / 2 ≤ s :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_ge_nhds (by norm_num))
  have hlim : Tendsto (fun s => ∫ ξ : E, |a s ξ - a 1 ξ|) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ _ξ : E, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ => 2 * g ξ)
    · exact Eventually.of_forall fun s =>
        (((hmeas s).sub (hmeas 1)).abs).aestronglyMeasurable
    · filter_upwards [hhalf] with s hs
      refine Eventually.of_forall fun ξ => ?_
      rw [Real.norm_eq_abs, abs_abs]
      have h1 := hbound s hs ξ
      have h2 := hbound 1 (by norm_num) ξ
      have h3 := hapos s ξ
      have h4 := hapos 1 ξ
      rw [abs_le]
      constructor <;> linarith
    · exact hg.const_mul 2
    · refine Eventually.of_forall fun ξ => ?_
      have hc : ContinuousAt (fun s : ℝ => |a s ξ - a 1 ξ|) 1 := by
        have h1 : ContinuousAt (fun s : ℝ => ‖ξ‖ ^ (2 * s)) 1 := by
          have h2 : ContinuousAt (fun u : ℝ => ‖ξ‖ ^ u) (2 * 1) :=
            Real.continuousAt_const_rpow' (by norm_num)
          exact ContinuousAt.comp (f := fun s : ℝ => 2 * s) h2
            (continuous_const.mul continuous_id).continuousAt
        have h3 : ContinuousAt (fun s : ℝ => a s ξ) 1 :=
          Real.continuous_exp.continuousAt.comp (continuousAt_const.mul h1)
        exact (h3.sub continuousAt_const).abs
      have := hc.tendsto
      simp only [sub_self, abs_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  rw [integral_zero] at hlim
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), (∫ ξ : E, |a s ξ - a 1 ξ|) < ε :=
    hlim.eventually (gt_mem_nhds hε)
  filter_upwards [hhalf, hev] with s hs hsε x
  rw [← OMA.aux_P_one d t ht x]
  unfold OMA.S_mo_440419.P
  rw [← mul_sub, norm_mul]
  have hk : ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d‖ ≤ 1 := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    apply pow_le_one₀ (by positivity)
    apply inv_le_one_of_one_le₀
    have := Real.pi_gt_three
    linarith
  have hI : ∀ s : ℝ, 1 / 2 ≤ s → Integrable (fun ξ : E =>
      Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * ((a s ξ : ℝ) : ℂ)) := by
    intro s hs
    refine (hint s hs).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · apply Measurable.aestronglyMeasurable
      have := hmeas s
      fun_prop
    · rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real]
      exact le_of_eq (Real.norm_of_nonneg (hapos s ξ).le)
  have hsub : ‖(∫ ξ : E, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * ((a s ξ : ℝ) : ℂ)) -
      ∫ ξ : E, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * ((a 1 ξ : ℝ) : ℂ)‖
      ≤ ∫ ξ : E, |a s ξ - a 1 ξ| := by
    rw [← integral_sub (hI s hs) (hI 1 (by norm_num))]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext ξ
    rw [← mul_sub, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d‖ * _ ≤ 1 * (∫ ξ : E, |a s ξ - a 1 ξ|) :=
        mul_le_mul hk hsub (norm_nonneg _) zero_le_one
    _ < ε := by rw [one_mul]; exact hsε
