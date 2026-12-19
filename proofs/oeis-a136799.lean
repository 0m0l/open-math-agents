import OMAStatements.S_oeis_a136799

open OMA.S_oeis_a136799
open Complex Real Filter Topology MeasureTheory Set Finset
open scoped Chebyshev Nat.Prime ArithmeticFunction.Moebius

namespace OMA.P_oeis_a136799

-- ============================================================================
-- Section 1: Rectangle Cauchy Formula and Newman's Tauberian Theorem
-- ============================================================================

noncomputable def rectInt (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ x : ℝ in x₁..x₂, f (↑x + ↑y₁ * I)) - (∫ x : ℝ in x₁..x₂, f (↑x + ↑y₂ * I)) +
  I * (∫ y : ℝ in y₁..y₂, f (↑x₂ + ↑y * I)) - I * (∫ y : ℝ in y₁..y₂, f (↑x₁ + ↑y * I))

lemma rectInt_eq_zero_of_diffOn (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ)
    (H : DifferentiableOn ℂ f (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂)) :
    rectInt f x₁ x₂ y₁ y₂ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (↑x₁ + ↑y₁ * I)
    (↑x₂ + ↑y₂ * I) (by simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im] using H)
  simpa [rectInt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, smul_eq_mul] using h

lemma rectInt_eq_zero_of_diff_off_singleton (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) (p : ℂ)
    (Hc : ContinuousOn f (uIcc x₁ x₂ ×ℂ uIcc y₁ y₂))
    (Hd : ∀ z ∈ (Ioo (min x₁ x₂) (max x₁ x₂) ×ℂ Ioo (min y₁ y₂) (max y₁ y₂)) \ {p},
      DifferentiableAt ℂ f z) :
    rectInt f x₁ x₂ y₁ y₂ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f
    (↑x₁ + ↑y₁ * I) (↑x₂ + ↑y₂ * I) {p} (Set.countable_singleton p)
    (by simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im] using Hc)
    (by simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im] using Hd)
  simpa [rectInt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, smul_eq_mul] using h

lemma integral_div_sq_add_sq (a : ℝ) (ha : 0 < a) (u v : ℝ) :
    ∫ t in u..v, a / (t ^ 2 + a ^ 2) = Real.arctan (v / a) - Real.arctan (u / a) := by
  have hderiv : ∀ t ∈ uIcc u v, HasDerivAt (fun s => Real.arctan (s / a)) (a / (t ^ 2 + a ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun s => s / a) (1 / a) t := (hasDerivAt_id t).div_const a
    have h2 := h1.arctan
    have ha0 : a ≠ 0 := ha.ne'
    have hpos : t ^ 2 + a ^ 2 ≠ 0 := by positivity
    have heq : 1 / (1 + (t / a) ^ 2) * (1 / a) = a / (t ^ 2 + a ^ 2) := by field_simp; ring
    rwa [heq] at h2
  have hcont : Continuous (fun t => a / (t ^ 2 + a ^ 2)) := by
    refine continuous_const.div (by fun_prop) (fun t => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)

lemma integral_id_div_sq_add_sq_symm (a : ℝ) (ha : 0 < a) (R : ℝ) :
    ∫ t in (-R)..R, t / (a ^ 2 + t ^ 2) = 0 := by
  have hderiv : ∀ t ∈ uIcc (-R) R,
      HasDerivAt (fun s => (1 / 2 : ℝ) * Real.log (a ^ 2 + s ^ 2)) (t / (a ^ 2 + t ^ 2)) t := by
    intro t _
    have hpos : a ^ 2 + t ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s => a ^ 2 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_const t (a ^ 2)).fun_add (hasDerivAt_pow 2 t)
    have h2 := (h1.log hpos).const_mul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) * (2 * t / (a ^ 2 + t ^ 2)) = t / (a ^ 2 + t ^ 2) := by field_simp
    rwa [heq] at h2
  have hcont : Continuous (fun t => t / (a ^ 2 + t ^ 2)) :=
    continuous_id.div (by fun_prop) (fun t => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-R) R)]
  simp

lemma rectInt_inv {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    rectInt (fun z => z⁻¹) (-δ) R (-R) R = 2 * ↑Real.pi * I := by
  unfold rectInt
  have hne_bot : ∀ x : ℝ, (↑x + ↑(-R) * I : ℂ) ≠ 0 := fun x h => by
    have := congr_arg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (↑x + ↑R * I : ℂ) ≠ 0 := fun x h => by
    have := congr_arg Complex.im h; simp at this; linarith
  have hne_right : ∀ y : ℝ, (↑R + ↑y * I : ℂ) ≠ 0 := fun y h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hne_left : ∀ y : ℝ, (↑(-δ) + ↑y * I : ℂ) ≠ 0 := fun y h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hint_bot : IntervalIntegrable (fun x : ℝ => (↑x + ↑(-R) * I : ℂ)⁻¹) volume (-δ) R :=
    (Continuous.inv₀ (by fun_prop) hne_bot).intervalIntegrable _ _
  have hint_top : IntervalIntegrable (fun x : ℝ => (↑x + ↑R * I : ℂ)⁻¹) volume (-δ) R :=
    (Continuous.inv₀ (by fun_prop) hne_top).intervalIntegrable _ _
  have hhoriz : (∫ x : ℝ in (-δ)..R, (↑x + ↑(-R) * I : ℂ)⁻¹) -
      (∫ x : ℝ in (-δ)..R, (↑x + ↑R * I : ℂ)⁻¹) =
      2 * I * ↑(Real.arctan 1 + Real.arctan (δ / R)) := by
    rw [← intervalIntegral.integral_sub hint_bot hint_top]
    have hfun : (fun x : ℝ => (↑x + ↑(-R) * I : ℂ)⁻¹ - (↑x + ↑R * I : ℂ)⁻¹) =
        fun x : ℝ => (2 * I) * ↑(R / (x ^ 2 + R ^ 2)) := by
      ext x
      have h1 : (↑x : ℂ) - ↑R * I ≠ 0 := by
        have := hne_bot x; push_cast at this; simpa [sub_eq_add_neg] using this
      have h2 : (↑x : ℂ) + ↑R * I ≠ 0 := hne_top x
      have hpos : (↑x : ℂ) ^ 2 + (↑R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : x ^ 2 + R ^ 2 ≠ 0)
      rw [show (↑x + ↑(-R) * I : ℂ) = ↑x - ↑R * I by push_cast; ring]
      push_cast
      field_simp [h1, h2, hpos]
      ring_nf
      simp only [Complex.I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_div_sq_add_sq R hR (-δ) R, div_self hR.ne', neg_div, Real.arctan_neg, sub_neg_eq_add]
  have hright : ∫ y : ℝ in (-R)..R, (↑R + ↑y * I : ℂ)⁻¹ = ↑(2 * Real.arctan 1) := by
    have hfun : (fun y : ℝ => (↑R + ↑y * I : ℂ)⁻¹) =
        fun y : ℝ => (↑(R / (R ^ 2 + y ^ 2)) : ℂ) - I * ↑(y / (R ^ 2 + y ^ 2)) := by
      ext y
      have h1 := hne_right y
      have hpos : (↑R : ℂ) ^ 2 + (↑y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : R ^ 2 + y ^ 2 ≠ 0)
      push_cast
      field_simp
      ring_nf
      simp only [Complex.I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
      ring
    have hc1 : IntervalIntegrable (fun y : ℝ => (↑(R / (R ^ 2 + y ^ 2)) : ℂ)) volume (-R) R :=
      (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) (fun y => by positivity))).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun y : ℝ => I * (↑(y / (R ^ 2 + y ^ 2)) : ℂ)) volume (-R) R :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) (fun y => by positivity)))).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      integral_id_div_sq_add_sq_symm R hR R]
    have hsq : ∫ y in (-R)..R, R / (R ^ 2 + y ^ 2) = 2 * Real.arctan 1 := by
      have := integral_div_sq_add_sq R hR (-R) R
      simp_rw [add_comm (R ^ 2)]
      rw [this, div_self hR.ne', neg_div, div_self hR.ne', Real.arctan_neg]
      ring
    rw [hsq]; simp
  have hleft : ∫ y : ℝ in (-R)..R, (↑(-δ) + ↑y * I : ℂ)⁻¹ = ↑(-2 * Real.arctan (R / δ)) := by
    have hfun : (fun y : ℝ => (↑(-δ) + ↑y * I : ℂ)⁻¹) =
        fun y : ℝ => -(↑(δ / (δ ^ 2 + y ^ 2)) : ℂ) - I * ↑(y / (δ ^ 2 + y ^ 2)) := by
      ext y
      have h1 : (-↑δ : ℂ) + ↑y * I ≠ 0 := by simpa using hne_left y
      have hpos : (↑δ : ℂ) ^ 2 + (↑y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : δ ^ 2 + y ^ 2 ≠ 0)
      push_cast
      field_simp
      ring_nf
      simp only [Complex.I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
      ring
    have hc1 : IntervalIntegrable (fun y : ℝ => -(↑(δ / (δ ^ 2 + y ^ 2)) : ℂ)) volume (-R) R :=
      (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) (fun y => by positivity))).neg.intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun y : ℝ => I * (↑(y / (δ ^ 2 + y ^ 2)) : ℂ)) volume (-R) R :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div (by fun_prop) (fun y => by positivity)))).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, integral_id_div_sq_add_sq_symm δ hδ R]
    have hsq : ∫ y in (-R)..R, δ / (δ ^ 2 + y ^ 2) = 2 * Real.arctan (R / δ) := by
      have := integral_div_sq_add_sq δ hδ (-R) R
      simp_rw [add_comm (δ ^ 2)]
      rw [this, neg_div, Real.arctan_neg]
      ring
    rw [hsq]; simp
  rw [hhoriz, hright, hleft]
  have hatan : Real.arctan (δ / R) + Real.arctan (R / δ) = Real.pi / 2 := by
    have h1 : R / δ = (δ / R)⁻¹ := by field_simp
    rw [h1, Real.arctan_inv_of_pos (div_pos hδ hR)]
    ring
  have hatan1 : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  calc 2 * I * (↑(Real.arctan 1) + ↑(Real.arctan (δ / R))) +
        I * (2 * ↑(Real.arctan 1)) - I * (-2 * ↑(Real.arctan (R / δ)))
      = I * (4 * ↑(Real.arctan 1) + 2 * (↑(Real.arctan (δ / R)) + ↑(Real.arctan (R / δ)))) := by ring
    _ = I * (4 * ↑(Real.pi / 4) + 2 * ↑(Real.pi / 2)) := by
        rw [hatan1, ← Complex.ofReal_add, hatan]
    _ = 2 * ↑Real.pi * I := by push_cast; ring

lemma rect_cauchy_formula_zero {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (H : ℂ → ℂ)
    (hH : ∀ z ∈ Icc (-δ) R ×ℂ Icc (-R) R, DifferentiableAt ℂ H z) :
    2 * ↑Real.pi * I * H 0 = rectInt (fun z => H z / z) (-δ) R (-R) R := by
  let K : ℂ → ℂ := fun z => if z = 0 then deriv H 0 else (H z - H 0) / z
  have hrect_eq : uIcc (-δ) R ×ℂ uIcc (-R) R = Icc (-δ) R ×ℂ Icc (-R) R := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
  have h0_mem : (0 : ℂ) ∈ Icc (-δ) R ×ℂ Icc (-R) R := by
    simp [Complex.mem_reProdIm, hδ.le, hR.le]
  have hK_cont : ContinuousOn K (uIcc (-δ) R ×ℂ uIcc (-R) R) := by
    rw [hrect_eq]
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have hd : HasDerivAt H (deriv H 0) 0 := (hH 0 h0_mem).hasDerivAt
      have hlim : Tendsto (fun w => (H w - H 0) / w) (𝓝[≠] 0) (𝓝 (deriv H 0)) := by
        have h := hasDerivAt_iff_tendsto_slope.mp hd
        refine h.congr fun w => ?_
        simp [slope_def_field]
      have hK_at : ContinuousAt K 0 := by
        rw [← continuousWithinAt_compl_self, ContinuousWithinAt, show K 0 = deriv H 0 by simp [K]]
        exact hlim.congr' (eventually_nhdsWithin_of_forall fun w hw => by
          have hw0 : w ≠ 0 := hw
          simp only [K, if_neg hw0])
      exact hK_at.continuousWithinAt
    · have hcont_at : ContinuousAt (fun w => (H w - H 0) / w) z :=
        ((hH z hz).continuousAt.sub continuousAt_const).div continuousAt_id hz0
      have hK_at : ContinuousAt K z :=
        hcont_at.congr (eventually_of_mem (isOpen_ne.mem_nhds hz0) fun w hw => by
          have hw0 : w ≠ 0 := hw
          simp only [K, if_neg hw0])
      exact hK_at.continuousWithinAt
  have hK_diff : ∀ z ∈ (Ioo (min (-δ) R) (max (-δ) R) ×ℂ Ioo (min (-R) R) (max (-R) R)) \ {0},
      DifferentiableAt ℂ K z := by
    intro z ⟨hz, hz0⟩
    have hz_mem : z ∈ Icc (-δ) R ×ℂ Icc (-R) R := by
      rw [min_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left (by linarith), max_eq_right (by linarith)] at hz
      exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    have hd_at : DifferentiableAt ℂ (fun w => (H w - H 0) / w) z :=
      ((hH z hz_mem).sub (differentiableAt_const _)).div differentiableAt_id hz0
    exact hd_at.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ne.mem_nhds hz0) fun w hw => by
        have hw0 : w ≠ 0 := hw
        simp only [K, if_neg hw0])
  have hK0 : rectInt K (-δ) R (-R) R = 0 :=
    rectInt_eq_zero_of_diff_off_singleton K (-δ) R (-R) R 0 hK_cont hK_diff
  have hne_bot : ∀ x : ℝ, (↑x + ↑(-R) * I : ℂ) ≠ 0 := fun x h => by
    have := congr_arg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (↑x + ↑R * I : ℂ) ≠ 0 := fun x h => by
    have := congr_arg Complex.im h; simp at this; linarith
  have hne_right : ∀ y : ℝ, (↑R + ↑y * I : ℂ) ≠ 0 := fun y h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hne_left : ∀ y : ℝ, (↑(-δ) + ↑y * I : ℂ) ≠ 0 := fun y h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hcontH : ContinuousOn H (Icc (-δ) R ×ℂ Icc (-R) R) :=
    fun z hz => (hH z hz).continuousAt.continuousWithinAt
  have hbot_eq : ∫ x : ℝ in (-δ)..R, K (↑x + ↑(-R) * I) =
      (∫ x : ℝ in (-δ)..R, H (↑x + ↑(-R) * I) / (↑x + ↑(-R) * I)) -
      H 0 * ∫ x : ℝ in (-δ)..R, (↑x + ↑(-R) * I : ℂ)⁻¹ := by
    have hc1 : IntervalIntegrable (fun x : ℝ => H (↑x + ↑(-R) * I) / (↑x + ↑(-R) * I)) volume (-δ) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      refine (hcontH.comp (by fun_prop) (fun x hx => by
        simp [Complex.mem_reProdIm, hx.1, hx.2, hR.le])).div (by fun_prop) (fun x _ => hne_bot x)
    have hc2 : IntervalIntegrable (fun x : ℝ => H 0 * (↑x + ↑(-R) * I : ℂ)⁻¹) volume (-δ) R :=
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_bot)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hc1 hc2]
    exact intervalIntegral.integral_congr fun x _ => by
      simp only [K, if_neg (hne_bot x)]; ring
  have htop_eq : ∫ x : ℝ in (-δ)..R, K (↑x + ↑R * I) =
      (∫ x : ℝ in (-δ)..R, H (↑x + ↑R * I) / (↑x + ↑R * I)) -
      H 0 * ∫ x : ℝ in (-δ)..R, (↑x + ↑R * I : ℂ)⁻¹ := by
    have hc1 : IntervalIntegrable (fun x : ℝ => H (↑x + ↑R * I) / (↑x + ↑R * I)) volume (-δ) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      refine (hcontH.comp (by fun_prop) (fun x hx => by
        simp [Complex.mem_reProdIm, hx.1, hx.2, hR.le])).div (by fun_prop) (fun x _ => hne_top x)
    have hc2 : IntervalIntegrable (fun x : ℝ => H 0 * (↑x + ↑R * I : ℂ)⁻¹) volume (-δ) R :=
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_top)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hc1 hc2]
    exact intervalIntegral.integral_congr fun x _ => by
      simp only [K, if_neg (hne_top x)]; ring
  have hright_eq : ∫ y : ℝ in (-R)..R, K (↑R + ↑y * I) =
      (∫ y : ℝ in (-R)..R, H (↑R + ↑y * I) / (↑R + ↑y * I)) -
      H 0 * ∫ y : ℝ in (-R)..R, (↑R + ↑y * I : ℂ)⁻¹ := by
    have hc1 : IntervalIntegrable (fun y : ℝ => H (↑R + ↑y * I) / (↑R + ↑y * I)) volume (-R) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      refine (hcontH.comp (by fun_prop) (fun y hy => by
        simp [Complex.mem_reProdIm, hy.1, hy.2]; linarith)).div (by fun_prop) (fun y _ => hne_right y)
    have hc2 : IntervalIntegrable (fun y : ℝ => H 0 * (↑R + ↑y * I : ℂ)⁻¹) volume (-R) R :=
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_right)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hc1 hc2]
    exact intervalIntegral.integral_congr fun y _ => by
      simp only [K, if_neg (hne_right y)]; ring
  have hleft_eq : ∫ y : ℝ in (-R)..R, K (↑(-δ) + ↑y * I) =
      (∫ y : ℝ in (-R)..R, H (↑(-δ) + ↑y * I) / (↑(-δ) + ↑y * I)) -
      H 0 * ∫ y : ℝ in (-R)..R, (↑(-δ) + ↑y * I : ℂ)⁻¹ := by
    have hc1 : IntervalIntegrable (fun y : ℝ => H (↑(-δ) + ↑y * I) / (↑(-δ) + ↑y * I)) volume (-R) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by linarith)]
      refine (hcontH.comp (by fun_prop) (fun y hy => by
        simp [Complex.mem_reProdIm, hy.1, hy.2]; linarith)).div (by fun_prop) (fun y _ => hne_left y)
    have hc2 : IntervalIntegrable (fun y : ℝ => H 0 * (↑(-δ) + ↑y * I : ℂ)⁻¹) volume (-R) R :=
      (continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_left)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hc1 hc2]
    exact intervalIntegral.integral_congr fun y _ => by
      simp only [K, if_neg (hne_left y)]; ring
  have hsplit : rectInt K (-δ) R (-R) R =
      rectInt (fun z => H z / z) (-δ) R (-R) R - H 0 * rectInt (fun z => z⁻¹) (-δ) R (-R) R := by
    unfold rectInt
    rw [hbot_eq, htop_eq, hright_eq, hleft_eq]
    ring
  rw [hsplit, rectInt_inv hδ hR, sub_eq_zero] at hK0
  rw [hK0]; ring

lemma differentiable_laplace_trunc (f : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, |f t| ≤ B) (T : ℝ) (hT : 0 ≤ T) :
    Differentiable ℂ (fun z : ℂ => ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * ↑t)) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t => (f t : ℂ) * Complex.exp (-z * ↑t)
  let F' : ℂ → ℝ → ℂ := fun z t => (f t : ℂ) * (-(↑t : ℂ) * Complex.exp (-z * ↑t))
  let bound : ℝ → ℝ := fun t => B * T * Real.exp ((‖z₀‖ + 1) * T)
  have h1 : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (uIoc 0 T)) :=
    Eventually.of_forall fun z =>
      ((Complex.continuous_ofReal.measurable.comp hf_meas).mul (by fun_prop)).aestronglyMeasurable
  have h2 : IntervalIntegrable (F z₀) volume 0 T := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => B * Real.exp (‖z₀‖ * T))
      intervalIntegrable_const (h1.self_of_nhds) ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
    rw [uIoc_of_le hT] at ht
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
      have : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
      rw [this]
      calc -z₀.re * t ≤ |z₀.re| * t := mul_le_mul_of_nonneg_right (neg_le_abs _) ht.1.le
        _ ≤ ‖z₀‖ * t := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z₀) ht.1.le
        _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
    exact mul_le_mul (hf_bdd t ht.1.le) (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) hB
  have h3 : AEStronglyMeasurable (F' z₀) (volume.restrict (uIoc 0 T)) :=
    ((Complex.continuous_ofReal.measurable.comp hf_meas).mul (by fun_prop)).aestronglyMeasurable
  have h4 : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ bound t := by
    refine Eventually.of_forall fun t ht z hz => ?_
    rw [uIoc_of_le hT] at ht
    simp only [F', bound, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := Metric.mem_ball.mp hz
      rw [Complex.dist_eq] at this
      linarith [norm_sub_norm_le z z₀]
    have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
      have : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [this]
      calc -z.re * t ≤ |z.re| * t := mul_le_mul_of_nonneg_right (neg_le_abs _) ht.1.le
        _ ≤ ‖z‖ * t := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) ht.1.le
        _ ≤ (‖z₀‖ + 1) * T := mul_le_mul hz_norm ht.2 ht.1.le (by positivity)
    calc |f t| * (|t| * Real.exp (-z * ↑t).re)
        ≤ B * (T * Real.exp ((‖z₀‖ + 1) * T)) := by
          refine mul_le_mul (hf_bdd t ht.1.le) ?_ (by positivity) hB
          rw [abs_of_nonneg ht.1.le]
          exact mul_le_mul ht.2 (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) hT
      _ = B * T * Real.exp ((‖z₀‖ + 1) * T) := by ring
  have h5 : IntervalIntegrable bound volume 0 T := intervalIntegrable_const
  have h6 : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (fun w => F w t) (F' z t) z := by
    refine Eventually.of_forall fun t _ z _ => ?_
    have hd : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg).mul_const (t : ℂ)
    have hce := (hd.cexp).const_mul (f t : ℂ)
    have heq : (f t : ℂ) * (Complex.exp (-z * ↑t) * -↑t) = F' z t := by simp only [F']; ring
    rwa [heq] at hce
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ zero_lt_one) h1 h2 h3 h4 h5 h6).2.differentiableAt

lemma weight_div_norm_horiz {x R : ℝ} (hR : 0 < R) (hx : |x| ≤ R) (s : ℝ) (hs : s = R ∨ s = -R) :
    ‖(1 + (↑x + ↑s * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑x + ↑s * I)‖ ≤ 3 * |x| / R ^ 2 := by
  have hz_ne : (↑x + ↑s * I : ℂ) ≠ 0 := fun h => by
    have := congr_arg Complex.im h; simp at this; rcases hs with rfl | rfl <;> linarith
  have hs2 : s ^ 2 = R ^ 2 := by rcases hs with rfl | rfl <;> ring
  have hnum : 1 + (↑x + ↑s * I : ℂ) ^ 2 / ↑(R ^ 2) =
      (↑x : ℂ) * (↑x + 2 * ↑s * I) / ↑(R ^ 2) := by
    have hR2 : (↑(R ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : R ^ 2 ≠ 0)
    field_simp
    have hs2c : (↑s : ℂ) ^ 2 = ↑(R ^ 2) := by exact_mod_cast hs2
    ring_nf
    rw [Complex.I_sq, hs2c]
    ring
  rw [hnum, norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hR)]
  have h1 : ‖(↑x + 2 * ↑s * I : ℂ)‖ ≤ 3 * R := by
    calc ‖(↑x + 2 * ↑s * I : ℂ)‖ ≤ ‖(↑x : ℂ)‖ + ‖(2 * ↑s * I : ℂ)‖ := norm_add_le _ _
      _ = |x| + 2 * |s| := by simp
      _ = |x| + 2 * R := by rcases hs with rfl | rfl <;> simp [abs_of_pos hR]
      _ ≤ R + 2 * R := by linarith
      _ = 3 * R := by ring
  have h2 : R ≤ ‖(↑x + ↑s * I : ℂ)‖ := by
    calc R = |s| := by rcases hs with rfl | rfl <;> simp [abs_of_pos hR]
      _ = |(↑x + ↑s * I : ℂ).im| := by simp
      _ ≤ ‖(↑x + ↑s * I : ℂ)‖ := Complex.abs_im_le_norm _
  rw [div_div]
  have hpos1 : 0 < R ^ 2 * ‖(↑x + ↑s * I : ℂ)‖ := by positivity
  rw [div_le_div_iff₀ hpos1 (sq_pos_of_pos hR)]
  calc |x| * ‖(↑x + 2 * ↑s * I : ℂ)‖ * R ^ 2
      ≤ |x| * (3 * R) * R ^ 2 := by gcongr
    _ = 3 * |x| * (R ^ 2 * R) := by ring
    _ ≤ 3 * |x| * (R ^ 2 * ‖(↑x + ↑s * I : ℂ)‖) := by gcongr

lemma weight_div_norm_vert {y R : ℝ} (hR : 0 < R) (hy : |y| ≤ R) (s : ℝ) (hs : s = R ∨ s = -R) :
    ‖(1 + (↑s + ↑y * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑s + ↑y * I)‖ ≤ 3 / R := by
  have h1 : ‖(↑s + ↑y * I : ℂ)‖ ^ 2 = R ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    rcases hs with rfl | rfl <;> ring
  have h2 : ‖(↑s + ↑y * I : ℂ)‖ ^ 2 ≤ 2 * R ^ 2 := by
    have hy2 : y ^ 2 ≤ R ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    rw [h1]; linarith
  have h3 : R ≤ ‖(↑s + ↑y * I : ℂ)‖ := by
    calc R = |s| := by rcases hs with rfl | rfl <;> simp [abs_of_pos hR]
      _ = |(↑s + ↑y * I : ℂ).re| := by simp
      _ ≤ ‖(↑s + ↑y * I : ℂ)‖ := Complex.abs_re_le_norm _
  rw [norm_div]
  have hnum : ‖1 + (↑s + ↑y * I : ℂ) ^ 2 / ↑(R ^ 2)‖ ≤ 3 := by
    calc ‖1 + (↑s + ↑y * I : ℂ) ^ 2 / ↑(R ^ 2)‖
        ≤ ‖(1 : ℂ)‖ + ‖(↑s + ↑y * I : ℂ) ^ 2 / ↑(R ^ 2)‖ := norm_add_le _ _
      _ = 1 + ‖(↑s + ↑y * I : ℂ)‖ ^ 2 / R ^ 2 := by
          simp [norm_pow]
      _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by gcongr
      _ = 3 := by field_simp; ring
  calc ‖1 + (↑s + ↑y * I : ℂ) ^ 2 / ↑(R ^ 2)‖ / ‖(↑s + ↑y * I : ℂ)‖
      ≤ 3 / R := div_le_div₀ (by norm_num) hnum hR h3

lemma tail_laplace_bound (f : ℝ → ℝ) (B : ℝ) (_hB : 0 ≤ B)
    (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, |f t| ≤ B)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖(∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * ↑t)) -
      (∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * ↑t))‖ ≤
      B * Real.exp (-z.re * T) / z.re := by
  have hint_exp : IntegrableOn (fun t : ℝ => B * Real.exp (-z.re * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul B
  have hint_f : IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * ↑t)) (Ioi 0) volume := by
    refine hint_exp.mono'
      (((Complex.continuous_ofReal.measurable.comp hf_meas).mul (by fun_prop)).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (hf_bdd t ht.le) (Real.exp_nonneg _)
  have hsplit : (∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * ↑t)) =
      (∫ t in Ioc 0 T, (f t : ℂ) * Complex.exp (-z * ↑t)) +
      (∫ t in Ioi T, (f t : ℂ) * Complex.exp (-z * ↑t)) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT).symm
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_f.mono_set Ioc_subset_Ioi_self) (hint_f.mono_set (Ioi_subset_Ioi hT))]
  rw [intervalIntegral.integral_of_le hT, hsplit, add_sub_cancel_left]
  have hint_expT : IntegrableOn (fun t : ℝ => B * Real.exp (-z.re * t)) (Ioi T) volume :=
    hint_exp.mono_set (Ioi_subset_Ioi hT)
  calc ‖∫ t in Ioi T, (f t : ℂ) * Complex.exp (-z * ↑t)‖
      ≤ ∫ t in Ioi T, ‖(f t : ℂ) * Complex.exp (-z * ↑t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi T, B * Real.exp (-z.re * t) := by
        refine setIntegral_mono_on (hint_f.mono_set (Ioi_subset_Ioi hT)).norm hint_expT
          measurableSet_Ioi fun t ht => ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
          mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (hf_bdd t (hT.trans ht.le)) (Real.exp_nonneg _)
    _ = B * ∫ t in Ioi T, Real.exp (-z.re * t) := integral_const_mul _ _
    _ = B * (Real.exp (-z.re * T) / z.re) := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hz) T]; ring_nf
    _ = B * Real.exp (-z.re * T) / z.re := by ring

lemma trunc_laplace_bound (f : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, |f t| ≤ B)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * ↑t)‖ ≤
      B * Real.exp (-z.re * T) / (-z.re) := by
  have hpos : 0 < -z.re := neg_pos.mpr hz
  have hint_f : IntervalIntegrable (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * ↑t)) volume 0 T := by
    refine IntervalIntegrable.mono_fun' (g := fun t => B * Real.exp (-z.re * t))
      ((continuous_const.mul (by fun_prop)).intervalIntegrable 0 T)
      (((Complex.continuous_ofReal.measurable.comp hf_meas).mul (by fun_prop)).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
    rw [uIoc_of_le hT] at ht
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (hf_bdd t ht.1.le) (Real.exp_nonneg _)
  calc ‖∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * ↑t)‖
      ≤ ∫ t in (0 : ℝ)..T, ‖(f t : ℂ) * Complex.exp (-z * ↑t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hT
    _ ≤ ∫ t in (0 : ℝ)..T, B * Real.exp (-z.re * t) := by
        refine intervalIntegral.integral_mono_on hT hint_f.norm
          ((continuous_const.mul (by fun_prop)).intervalIntegrable 0 T) fun t ht => ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
          mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (hf_bdd t ht.1) (Real.exp_nonneg _)
    _ = B * ((Real.exp (-z.re * T) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul]
        have hd : ∀ t ∈ uIcc 0 T,
            HasDerivAt (fun s => Real.exp (-z.re * s) / (-z.re)) (Real.exp (-z.re * t)) t := by
          intro t _
          have h1 : HasDerivAt (fun s => -z.re * s) (-z.re) t := by
            simpa using (hasDerivAt_id t).const_mul (-z.re)
          have h2 := h1.exp.div_const (-z.re)
          have heq : Real.exp (-z.re * t) * (-z.re) / (-z.re) = Real.exp (-z.re * t) :=
            mul_div_cancel_right₀ _ hpos.ne'
          rwa [heq] at h2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun s => Real.exp (-z.re * s)).intervalIntegrable 0 T)]
        simp [sub_div]
    _ ≤ B * (Real.exp (-z.re * T) / (-z.re)) := by
        gcongr; linarith
    _ = B * Real.exp (-z.re * T) / (-z.re) := by ring

set_option maxHeartbeats 800000 in
lemma newman_tauberian (f : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf_meas : Measurable f) (hf_bdd : ∀ t ≥ 0, |f t| ≤ B)
    (U : Set ℂ) (hU_open : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (G : ℂ → ℂ) (hG_diff : DifferentiableOn ℂ G U)
    (hG_eq : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * ↑t)) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (f t : ℂ)) atTop (nhds (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max 1 (24 * B / (Real.pi * ε) + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR : 0 < R := by linarith
  have hR_bound : 24 * B / (2 * Real.pi * R) < ε / 2 := by
    have h1 : 24 * B / (Real.pi * ε) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_iff₀ (by positivity)] at h1 ⊢
    nlinarith
  -- Find δ ∈ (0, R) such that Icc (-δ) R ×ℂ Icc (-R) R ⊆ U
  let K : Set ℂ := Icc (0 : ℝ) R ×ℂ Icc (-R) R
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ U := fun z hz => hU_sub hz.1.1
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_comp.exists_thickening_subset_open hU_open hK_sub
  let δ : ℝ := min (R / 2) (r / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_R : δ < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrect_sub : Icc (-δ) R ×ℂ Icc (-R) R ⊆ U := by
    intro z hz
    by_cases hre : 0 ≤ z.re
    · exact hU_sub hre
    · push Not at hre
      apply hr_sub
      rw [Metric.mem_thickening_iff]
      refine ⟨↑(0 : ℝ) + ↑z.im * I, ?_, ?_⟩
      · simp [K, Complex.mem_reProdIm, hR.le, hz.2.1, hz.2.2]
      · have hdist : dist z (↑(0 : ℝ) + ↑z.im * I) = |z.re| := by
          rw [Complex.dist_eq]
          have : z - (↑(0 : ℝ) + ↑z.im * I) = ↑z.re := by apply Complex.ext <;> simp
          rw [this, Complex.norm_real, Real.norm_eq_abs]
        rw [hdist, abs_of_neg hre]
        have : -z.re ≤ δ := by linarith [hz.1.1]
        linarith [min_le_right (R / 2) (r / 2)]
  -- Bound M on G(z) * (1 + z^2 / R^2) / z on the left boundary edges
  let φ : ℂ → ℂ := fun z => G z * (1 + z ^ 2 / ↑(R ^ 2)) / z
  have hG_cont : ContinuousOn G (Icc (-δ) R ×ℂ Icc (-R) R) := hG_diff.continuousOn.mono hrect_sub
  have hφ_cont_bot : ContinuousOn (fun x : ℝ => φ (↑x + ↑(-R) * I)) (Icc (-δ) 0) := by
    have hne : ∀ x ∈ Icc (-δ) 0, (↑x + ↑(-R) * I : ℂ) ≠ 0 := fun x _ h => by
      have := congr_arg Complex.im h; simp at this; linarith
    refine ((hG_cont.comp (by fun_prop) (fun x hx => by
      simp [Complex.mem_reProdIm, hx.1, hx.2.trans hR.le, hR.le])).mul (by fun_prop)).div
      (by fun_prop) hne
  have hφ_cont_top : ContinuousOn (fun x : ℝ => φ (↑x + ↑R * I)) (Icc (-δ) 0) := by
    have hne : ∀ x ∈ Icc (-δ) 0, (↑x + ↑R * I : ℂ) ≠ 0 := fun x _ h => by
      have := congr_arg Complex.im h; simp at this; linarith
    refine ((hG_cont.comp (by fun_prop) (fun x hx => by
      simp [Complex.mem_reProdIm, hx.1, hx.2.trans hR.le, hR.le])).mul (by fun_prop)).div
      (by fun_prop) hne
  have hφ_cont_left : ContinuousOn (fun y : ℝ => φ (↑(-δ) + ↑y * I)) (Icc (-R) R) := by
    have hne : ∀ y ∈ Icc (-R) R, (↑(-δ) + ↑y * I : ℂ) ≠ 0 := fun y _ h => by
      have := congr_arg Complex.re h; simp at this; linarith
    refine ((hG_cont.comp (by fun_prop) (fun y hy => by
      simp [Complex.mem_reProdIm, hy.1, hy.2, le_trans (neg_nonpos.mpr hδ.le) hR.le])).mul
      (by fun_prop)).div (by fun_prop) hne
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont_bot
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont_top
  obtain ⟨M3, hM3⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont_left
  let M : ℝ := max 1 (max M1 (max M2 M3))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM1' : ∀ x ∈ Icc (-δ) 0, ‖φ (↑x + ↑(-R) * I)‖ ≤ M := fun x hx =>
    (hM1 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM2' : ∀ x ∈ Icc (-δ) 0, ‖φ (↑x + ↑R * I)‖ ≤ M := fun x hx =>
    (hM2 x hx).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hM3' : ∀ y ∈ Icc (-R) R, ‖φ (↑(-δ) + ↑y * I)‖ ≤ M := fun y hy =>
    (hM3 y hy).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  -- Choose T₀ large enough so the G-left terms are < (2 * π) * (ε / 2) = π * ε
  let T₀ : ℝ := max 1 (max (4 * M / (Real.pi * ε) + 1)
    ((Real.log (4 * R * M / (Real.pi * ε) + 1) + 1) / δ))
  refine ⟨T₀, fun T hT_ge => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hT_ge)
  have hT : 0 ≤ T := hT_pos.le
  let gT : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * ↑t)
  have hgT_diff : Differentiable ℂ gT := differentiable_laplace_trunc f B hB hf_meas hf_bdd T hT
  have hgT0 : gT 0 = ∫ t in (0 : ℝ)..T, (f t : ℂ) := by simp [gT]
  rw [Complex.dist_eq, ← hgT0, norm_sub_rev]
  let W : ℂ → ℂ := fun z => Complex.exp (↑T * z) * (1 + z ^ 2 / ↑(R ^ 2))
  let H : ℂ → ℂ := fun z => (G z - gT z) * W z
  have hH_diff : ∀ z ∈ Icc (-δ) R ×ℂ Icc (-R) R, DifferentiableAt ℂ H z := by
    intro z hz
    have hGz : DifferentiableAt ℂ G z := hG_diff.differentiableAt (hU_open.mem_nhds (hrect_sub hz))
    have hWz : DifferentiableAt ℂ W z := by
      refine (Complex.differentiable_exp.differentiableAt.comp z (by fun_prop)).mul ?_
      exact (differentiableAt_const _).add ((differentiableAt_pow 2).div_const _)
    exact (hGz.sub (hgT_diff z)).mul hWz
  have hH0 : H 0 = G 0 - gT 0 := by simp [H, W]
  have hcauchy : 2 * ↑Real.pi * I * (G 0 - gT 0) = rectInt (fun z => H z / z) (-δ) R (-R) R := by
    rw [← hH0]; exact rect_cauchy_formula_zero hδ hR H hH_diff
  -- Decompose rectInt (H z / z) (-δ) R (-R) R into:
  -- (1) Right part of (G - gT)*W/z on [0, R] and {R}
  -- (2) Left part of G*W/z on [-δ, 0] and {-δ}
  -- (3) Left part of (-gT)*W/z deformed from [-δ, 0] and {-δ} to [-R, 0] and {-R}
  let F_all : ℂ → ℂ := fun z => H z / z
  let F_G : ℂ → ℂ := fun z => G z * W z / z
  let F_g : ℂ → ℂ := fun z => gT z * W z / z
  have hF_split : ∀ z, F_all z = F_G z - F_g z := fun z => by
    simp only [F_all, F_G, F_g, H]; ring
  have hFg_diff_left : DifferentiableOn ℂ F_g (uIcc (-R) (-δ) ×ℂ uIcc (-R) R) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    intro z hz
    have hz_ne : z ≠ 0 := fun h => by subst h; simp [Complex.mem_reProdIm] at hz; linarith
    have hWz : DifferentiableAt ℂ W z :=
      (Complex.differentiable_exp.differentiableAt.comp z (by fun_prop)).mul
        ((differentiableAt_const _).add ((differentiableAt_pow 2).div_const _))
    exact (((hgT_diff z).mul hWz).div differentiableAt_id hz_ne).differentiableWithinAt
  have hFg_rect0 : rectInt F_g (-R) (-δ) (-R) R = 0 :=
    rectInt_eq_zero_of_diffOn F_g (-R) (-δ) (-R) R hFg_diff_left
  -- Integrability helpers for splitting horizontal integrals
  have hcont_Fall : ContinuousOn F_all (Icc (-δ) R ×ℂ Icc (-R) R \ {0}) := by
    intro z ⟨hz, hz0⟩
    exact ((hH_diff z hz).continuousAt.div continuousAt_id hz0).continuousWithinAt
  have hint_bot_L : IntervalIntegrable (fun x : ℝ => F_all (↑x + ↑(-R) * I)) volume (-δ) 0 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact hcont_Fall.comp (by fun_prop) fun x hx =>
      ⟨by simp [Complex.mem_reProdIm, hx.1, hx.2.trans hR.le, hR.le],
       fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
  have hint_bot_R : IntervalIntegrable (fun x : ℝ => F_all (↑x + ↑(-R) * I)) volume 0 R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hR.le]
    exact hcont_Fall.comp (by fun_prop) fun x hx =>
      ⟨by simp [Complex.mem_reProdIm, le_trans (neg_nonpos.mpr hδ.le) hx.1, hx.2, hR.le],
       fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
  have hint_top_L : IntervalIntegrable (fun x : ℝ => F_all (↑x + ↑R * I)) volume (-δ) 0 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact hcont_Fall.comp (by fun_prop) fun x hx =>
      ⟨by simp [Complex.mem_reProdIm, hx.1, hx.2.trans hR.le, hR.le],
       fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
  have hint_top_R : IntervalIntegrable (fun x : ℝ => F_all (↑x + ↑R * I)) volume 0 R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hR.le]
    exact hcont_Fall.comp (by fun_prop) fun x hx =>
      ⟨by simp [Complex.mem_reProdIm, le_trans (neg_nonpos.mpr hδ.le) hx.1, hx.2, hR.le],
       fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
  have hcont_FG : ContinuousOn F_G (Icc (-δ) 0 ×ℂ Icc (-R) R \ {0}) := by
    intro z ⟨hz, hz0⟩
    have hz' : z ∈ Icc (-δ) R ×ℂ Icc (-R) R := ⟨⟨hz.1.1, hz.1.2.trans hR.le⟩, hz.2⟩
    have hGz : DifferentiableAt ℂ G z := hG_diff.differentiableAt (hU_open.mem_nhds (hrect_sub hz'))
    have hWz : DifferentiableAt ℂ W z :=
      (Complex.differentiable_exp.differentiableAt.comp z (by fun_prop)).mul
        ((differentiableAt_const _).add ((differentiableAt_pow 2).div_const _))
    exact ((hGz.mul hWz).continuousAt.div continuousAt_id hz0).continuousWithinAt
  have hcont_Fg : ContinuousOn F_g ({0}ᶜ : Set ℂ) := by
    intro z hz0
    have hWz : DifferentiableAt ℂ W z :=
      (Complex.differentiable_exp.differentiableAt.comp z (by fun_prop)).mul
        ((differentiableAt_const _).add ((differentiableAt_pow 2).div_const _))
    exact (((hgT_diff z).mul hWz).continuousAt.div continuousAt_id hz0).continuousWithinAt
  have hint_FG_bot : IntervalIntegrable (fun x : ℝ => F_G (↑x + ↑(-R) * I)) volume (-δ) 0 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact hcont_FG.comp (by fun_prop) fun x hx =>
      ⟨by simp [Complex.mem_reProdIm, hx.1, hx.2, hR.le],
       fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
  have hint_FG_top : IntervalIntegrable (fun x : ℝ => F_G (↑x + ↑R * I)) volume (-δ) 0 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact hcont_FG.comp (by fun_prop) fun x hx =>
      ⟨by simp [Complex.mem_reProdIm, hx.1, hx.2, hR.le],
       fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
  have hint_FG_left : IntervalIntegrable (fun y : ℝ => F_G (↑(-δ) + ↑y * I)) volume (-R) R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact hcont_FG.comp (by fun_prop) fun y hy =>
      ⟨by simp [Complex.mem_reProdIm, hδ.le, hy.1, hy.2],
       fun h => by have := congr_arg Complex.re h; simp at this; linarith⟩
  have hint_Fg_bot : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => F_g (↑x + ↑(-R) * I)) volume a b :=
    fun a b => ContinuousOn.intervalIntegrable <|
      hcont_Fg.comp (by fun_prop) fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hint_Fg_top : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => F_g (↑x + ↑R * I)) volume a b :=
    fun a b => ContinuousOn.intervalIntegrable <|
      hcont_Fg.comp (by fun_prop) fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hint_Fg_left : IntervalIntegrable (fun y : ℝ => F_g (↑(-δ) + ↑y * I)) volume (-R) R :=
    ContinuousOn.intervalIntegrable <|
      hcont_Fg.comp (by fun_prop) fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  -- Rewrite rectInt F_all (-δ) R (-R) R
  have hdecomp : rectInt F_all (-δ) R (-R) R =
      ((∫ x in (0 : ℝ)..R, F_all (↑x + ↑(-R) * I)) - (∫ x in (0 : ℝ)..R, F_all (↑x + ↑R * I)) +
        I * ∫ y in (-R)..R, F_all (↑R + ↑y * I)) +
      ((∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑(-R) * I)) - (∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑R * I)) -
        I * ∫ y in (-R)..R, F_G (↑(-δ) + ↑y * I)) -
      ((∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑(-R) * I)) - (∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑R * I)) -
        I * ∫ y in (-R)..R, F_g (↑(-R) + ↑y * I)) := by
    have h1 : ∫ x in (-δ)..R, F_all (↑x + ↑(-R) * I) =
        (∫ x in (-δ)..(0 : ℝ), F_all (↑x + ↑(-R) * I)) + (∫ x in (0 : ℝ)..R, F_all (↑x + ↑(-R) * I)) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_bot_L hint_bot_R).symm
    have h2 : ∫ x in (-δ)..R, F_all (↑x + ↑R * I) =
        (∫ x in (-δ)..(0 : ℝ), F_all (↑x + ↑R * I)) + (∫ x in (0 : ℝ)..R, F_all (↑x + ↑R * I)) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_top_L hint_top_R).symm
    have h3 : ∫ x in (-δ)..(0 : ℝ), F_all (↑x + ↑(-R) * I) =
        (∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑(-R) * I)) - (∫ x in (-δ)..(0 : ℝ), F_g (↑x + ↑(-R) * I)) := by
      simp_rw [hF_split]; exact intervalIntegral.integral_sub hint_FG_bot (hint_Fg_bot _ _)
    have h4 : ∫ x in (-δ)..(0 : ℝ), F_all (↑x + ↑R * I) =
        (∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑R * I)) - (∫ x in (-δ)..(0 : ℝ), F_g (↑x + ↑R * I)) := by
      simp_rw [hF_split]; exact intervalIntegral.integral_sub hint_FG_top (hint_Fg_top _ _)
    have h5 : ∫ y in (-R)..R, F_all (↑(-δ) + ↑y * I) =
        (∫ y in (-R)..R, F_G (↑(-δ) + ↑y * I)) - (∫ y in (-R)..R, F_g (↑(-δ) + ↑y * I)) := by
      simp_rw [hF_split]; exact intervalIntegral.integral_sub hint_FG_left hint_Fg_left
    have h6 : ∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑(-R) * I) =
        (∫ x in (-R)..(-δ), F_g (↑x + ↑(-R) * I)) + (∫ x in (-δ)..(0 : ℝ), F_g (↑x + ↑(-R) * I)) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint_Fg_bot _ _) (hint_Fg_bot _ _)).symm
    have h7 : ∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑R * I) =
        (∫ x in (-R)..(-δ), F_g (↑x + ↑R * I)) + (∫ x in (-δ)..(0 : ℝ), F_g (↑x + ↑R * I)) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint_Fg_top _ _) (hint_Fg_top _ _)).symm
    unfold rectInt at hFg_rect0 ⊢
    rw [h1, h2, h3, h4, h5, h6, h7]
    linear_combination hFg_rect0
  -- Bound the 3 right-part integrals
  have hb_R_bot : ‖∫ x in (0 : ℝ)..R, F_all (↑x + ↑(-R) * I)‖ ≤ 3 * B / R := by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) ?_) ?_
    · intro x hx
      rw [uIoc_of_le hR.le] at hx
      have hx_pos : 0 < x := hx.1
      have hre : (↑x + ↑(-R) * I : ℂ).re = x := by simp
      have htail : ‖G (↑x + ↑(-R) * I) - gT (↑x + ↑(-R) * I)‖ ≤ B * Real.exp (-x * T) / x := by
        rw [hG_eq _ (by rwa [hre])]
        have h := tail_laplace_bound f B hB hf_meas hf_bdd hT (z := ↑x + ↑(-R) * I) (by rwa [hre])
        rw [hre] at h; exact h
      have hexp : ‖Complex.exp (↑T * (↑x + ↑(-R) * I))‖ = Real.exp (T * x) := by
        rw [Complex.norm_exp]; simp
      have hwt := weight_div_norm_horiz hR (by rw [abs_of_pos hx_pos]; exact hx.2) (-R) (Or.inr rfl)
      rw [abs_of_pos hx_pos] at hwt
      have hnorm : ‖F_all (↑x + ↑(-R) * I)‖ =
          ‖G (↑x + ↑(-R) * I) - gT (↑x + ↑(-R) * I)‖ *
          ‖Complex.exp (↑T * (↑x + ↑(-R) * I))‖ *
          ‖(1 + (↑x + ↑(-R) * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑x + ↑(-R) * I)‖ := by
        simp only [F_all, H, W, mul_div_assoc, norm_mul, mul_assoc]
      rw [hnorm, hexp]
      calc ‖G (↑x + ↑(-R) * I) - gT (↑x + ↑(-R) * I)‖ * Real.exp (T * x) *
              ‖(1 + (↑x + ↑(-R) * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑x + ↑(-R) * I)‖
          ≤ (B * Real.exp (-x * T) / x) * Real.exp (T * x) * (3 * x / R ^ 2) := by gcongr
        _ = 3 * B / R ^ 2 := by
            have h1 : Real.exp (-x * T) * Real.exp (T * x) = 1 := by
              rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
            calc (B * Real.exp (-x * T) / x) * Real.exp (T * x) * (3 * x / R ^ 2)
                = B * (Real.exp (-x * T) * Real.exp (T * x)) * (3 / R ^ 2) * (x / x) := by ring
              _ = 3 * B / R ^ 2 := by rw [h1, div_self hx_pos.ne']; ring
    · rw [sub_zero, abs_of_pos hR]; field_simp [hR.ne']; linarith
  have hb_R_top : ‖∫ x in (0 : ℝ)..R, F_all (↑x + ↑R * I)‖ ≤ 3 * B / R := by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) ?_) ?_
    · intro x hx
      rw [uIoc_of_le hR.le] at hx
      have hx_pos : 0 < x := hx.1
      have hre : (↑x + ↑R * I : ℂ).re = x := by simp
      have htail : ‖G (↑x + ↑R * I) - gT (↑x + ↑R * I)‖ ≤ B * Real.exp (-x * T) / x := by
        rw [hG_eq _ (by rwa [hre])]
        have h := tail_laplace_bound f B hB hf_meas hf_bdd hT (z := ↑x + ↑R * I) (by rwa [hre])
        rw [hre] at h; exact h
      have hexp : ‖Complex.exp (↑T * (↑x + ↑R * I))‖ = Real.exp (T * x) := by
        rw [Complex.norm_exp]; simp
      have hwt := weight_div_norm_horiz hR (by rw [abs_of_pos hx_pos]; exact hx.2) R (Or.inl rfl)
      rw [abs_of_pos hx_pos] at hwt
      have hnorm : ‖F_all (↑x + ↑R * I)‖ =
          ‖G (↑x + ↑R * I) - gT (↑x + ↑R * I)‖ *
          ‖Complex.exp (↑T * (↑x + ↑R * I))‖ *
          ‖(1 + (↑x + ↑R * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑x + ↑R * I)‖ := by
        simp only [F_all, H, W, mul_div_assoc, norm_mul, mul_assoc]
      rw [hnorm, hexp]
      calc ‖G (↑x + ↑R * I) - gT (↑x + ↑R * I)‖ * Real.exp (T * x) *
              ‖(1 + (↑x + ↑R * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑x + ↑R * I)‖
          ≤ (B * Real.exp (-x * T) / x) * Real.exp (T * x) * (3 * x / R ^ 2) := by gcongr
        _ = 3 * B / R ^ 2 := by
            have h1 : Real.exp (-x * T) * Real.exp (T * x) = 1 := by
              rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
            calc (B * Real.exp (-x * T) / x) * Real.exp (T * x) * (3 * x / R ^ 2)
                = B * (Real.exp (-x * T) * Real.exp (T * x)) * (3 / R ^ 2) * (x / x) := by ring
              _ = 3 * B / R ^ 2 := by rw [h1, div_self hx_pos.ne']; ring
    · rw [sub_zero, abs_of_pos hR]; field_simp [hR.ne']; linarith
  have hb_R_vert : ‖I * ∫ y in (-R)..R, F_all (↑R + ↑y * I)‖ ≤ 6 * B / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) ?_) ?_
    · intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      have hre : (↑R + ↑y * I : ℂ).re = R := by simp
      have htail : ‖G (↑R + ↑y * I) - gT (↑R + ↑y * I)‖ ≤ B * Real.exp (-R * T) / R := by
        rw [hG_eq _ (by rwa [hre])]
        have h := tail_laplace_bound f B hB hf_meas hf_bdd hT (z := ↑R + ↑y * I) (by rwa [hre])
        rw [hre] at h; exact h
      have hexp : ‖Complex.exp (↑T * (↑R + ↑y * I))‖ = Real.exp (T * R) := by
        rw [Complex.norm_exp]; simp
      have hwt := weight_div_norm_vert hR (abs_le.mpr ⟨hy.1.le, hy.2⟩) R (Or.inl rfl)
      have hnorm : ‖F_all (↑R + ↑y * I)‖ =
          ‖G (↑R + ↑y * I) - gT (↑R + ↑y * I)‖ *
          ‖Complex.exp (↑T * (↑R + ↑y * I))‖ *
          ‖(1 + (↑R + ↑y * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑R + ↑y * I)‖ := by
        simp only [F_all, H, W, mul_div_assoc, norm_mul, mul_assoc]
      rw [hnorm, hexp]
      calc ‖G (↑R + ↑y * I) - gT (↑R + ↑y * I)‖ * Real.exp (T * R) *
              ‖(1 + (↑R + ↑y * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑R + ↑y * I)‖
          ≤ (B * Real.exp (-R * T) / R) * Real.exp (T * R) * (3 / R) := by gcongr
        _ = 3 * B / R ^ 2 := by
            have h1 : Real.exp (-R * T) * Real.exp (T * R) = 1 := by
              rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
            calc (B * Real.exp (-R * T) / R) * Real.exp (T * R) * (3 / R)
                = B * (Real.exp (-R * T) * Real.exp (T * R)) * (3 / R ^ 2) := by ring
              _ = 3 * B / R ^ 2 := by rw [h1]; ring
    · rw [sub_neg_eq_add, abs_of_pos (by linarith : 0 < R + R)]; field_simp [hR.ne']; linarith
  -- Bound the 3 left-part integrals for gT
  have hb_g_bot : ‖∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑(-R) * I)‖ ≤ 3 * B / R := by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) ?_) ?_
    · intro x hx
      rw [uIoc_of_le (by linarith)] at hx
      by_cases hx0 : x = 0
      · subst hx0
        have h1 : 1 + (↑(0 : ℝ) + ↑(-R) * I : ℂ) ^ 2 / ↑(R ^ 2) = 0 := by
          have hR2 : (↑(R ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : R ^ 2 ≠ 0)
          field_simp; ring_nf; simp [Complex.I_sq]
        dsimp only [F_g, W]; rw [h1, mul_zero, mul_zero, zero_div, norm_zero]; positivity
      · have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
        have hnx_pos : 0 < -x := neg_pos.mpr hx_neg
        have hre : (↑x + ↑(-R) * I : ℂ).re = x := by simp
        have htrunc : ‖gT (↑x + ↑(-R) * I)‖ ≤ B * Real.exp (-x * T) / (-x) := by
          have h := trunc_laplace_bound f B hB hf_meas hf_bdd hT (z := ↑x + ↑(-R) * I) (by rwa [hre])
          rw [hre] at h; exact h
        have hexp : ‖Complex.exp (↑T * (↑x + ↑(-R) * I))‖ = Real.exp (T * x) := by
          rw [Complex.norm_exp]; simp
        have hwt := weight_div_norm_horiz hR (by rw [abs_of_neg hx_neg]; linarith [hx.1]) (-R) (Or.inr rfl)
        rw [abs_of_neg hx_neg] at hwt
        have hnorm : ‖F_g (↑x + ↑(-R) * I)‖ =
            ‖gT (↑x + ↑(-R) * I)‖ *
            ‖Complex.exp (↑T * (↑x + ↑(-R) * I))‖ *
            ‖(1 + (↑x + ↑(-R) * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑x + ↑(-R) * I)‖ := by
          simp only [F_g, W, mul_div_assoc, norm_mul, mul_assoc]
        rw [hnorm, hexp]
        calc ‖gT (↑x + ↑(-R) * I)‖ * Real.exp (T * x) *
                ‖(1 + (↑x + ↑(-R) * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑x + ↑(-R) * I)‖
            ≤ (B * Real.exp (-x * T) / (-x)) * Real.exp (T * x) * (3 * (-x) / R ^ 2) := by gcongr
          _ = 3 * B / R ^ 2 := by
              have h1 : Real.exp (-x * T) * Real.exp (T * x) = 1 := by
                rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
              have hnx : -x ≠ 0 := by linarith
              calc (B * Real.exp (-x * T) / (-x)) * Real.exp (T * x) * (3 * (-x) / R ^ 2)
                  = B * (Real.exp (-x * T) * Real.exp (T * x)) * (3 / R ^ 2) * ((-x) / (-x)) := by ring
                _ = 3 * B / R ^ 2 := by rw [h1, div_self hnx]; ring
    · simp [abs_of_pos hR]; field_simp [hR.ne']; linarith
  have hb_g_top : ‖∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑R * I)‖ ≤ 3 * B / R := by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) ?_) ?_
    · intro x hx
      rw [uIoc_of_le (by linarith)] at hx
      by_cases hx0 : x = 0
      · subst hx0
        have h1 : 1 + (↑(0 : ℝ) + ↑R * I : ℂ) ^ 2 / ↑(R ^ 2) = 0 := by
          have hR2 : (↑(R ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : R ^ 2 ≠ 0)
          field_simp; ring_nf; simp [Complex.I_sq]
        dsimp only [F_g, W]; rw [h1, mul_zero, mul_zero, zero_div, norm_zero]; positivity
      · have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
        have hnx_pos : 0 < -x := neg_pos.mpr hx_neg
        have hre : (↑x + ↑R * I : ℂ).re = x := by simp
        have htrunc : ‖gT (↑x + ↑R * I)‖ ≤ B * Real.exp (-x * T) / (-x) := by
          have h := trunc_laplace_bound f B hB hf_meas hf_bdd hT (z := ↑x + ↑R * I) (by rwa [hre])
          rw [hre] at h; exact h
        have hexp : ‖Complex.exp (↑T * (↑x + ↑R * I))‖ = Real.exp (T * x) := by
          rw [Complex.norm_exp]; simp
        have hwt := weight_div_norm_horiz hR (by rw [abs_of_neg hx_neg]; linarith [hx.1]) R (Or.inl rfl)
        rw [abs_of_neg hx_neg] at hwt
        have hnorm : ‖F_g (↑x + ↑R * I)‖ =
            ‖gT (↑x + ↑R * I)‖ *
            ‖Complex.exp (↑T * (↑x + ↑R * I))‖ *
            ‖(1 + (↑x + ↑R * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑x + ↑R * I)‖ := by
          simp only [F_g, W, mul_div_assoc, norm_mul, mul_assoc]
        rw [hnorm, hexp]
        calc ‖gT (↑x + ↑R * I)‖ * Real.exp (T * x) *
                ‖(1 + (↑x + ↑R * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑x + ↑R * I)‖
            ≤ (B * Real.exp (-x * T) / (-x)) * Real.exp (T * x) * (3 * (-x) / R ^ 2) := by gcongr
          _ = 3 * B / R ^ 2 := by
              have h1 : Real.exp (-x * T) * Real.exp (T * x) = 1 := by
                rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
              have hnx : -x ≠ 0 := by linarith
              calc (B * Real.exp (-x * T) / (-x)) * Real.exp (T * x) * (3 * (-x) / R ^ 2)
                  = B * (Real.exp (-x * T) * Real.exp (T * x)) * (3 / R ^ 2) * ((-x) / (-x)) := by ring
                _ = 3 * B / R ^ 2 := by rw [h1, div_self hnx]; ring
    · simp [abs_of_pos hR]; field_simp [hR.ne']; linarith
  have hb_g_vert : ‖I * ∫ y in (-R)..R, F_g (↑(-R) + ↑y * I)‖ ≤ 6 * B / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) ?_) ?_
    · intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      have hre : (↑(-R) + ↑y * I : ℂ).re = -R := by simp
      have htrunc : ‖gT (↑(-R) + ↑y * I)‖ ≤ B * Real.exp (R * T) / R := by
        have h := trunc_laplace_bound f B hB hf_meas hf_bdd hT (z := ↑(-R) + ↑y * I) (by rw [hre]; linarith)
        rw [hre, neg_neg] at h
        exact h
      have hexp : ‖Complex.exp (↑T * (↑(-R) + ↑y * I))‖ = Real.exp (-(T * R)) := by
        rw [Complex.norm_exp]; simp
      have hwt := weight_div_norm_vert hR (abs_le.mpr ⟨hy.1.le, hy.2⟩) (-R) (Or.inr rfl)
      have hnorm : ‖F_g (↑(-R) + ↑y * I)‖ =
          ‖gT (↑(-R) + ↑y * I)‖ *
          ‖Complex.exp (↑T * (↑(-R) + ↑y * I))‖ *
          ‖(1 + (↑(-R) + ↑y * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑(-R) + ↑y * I)‖ := by
        simp only [F_g, W, mul_div_assoc, norm_mul, mul_assoc]
      rw [hnorm, hexp]
      calc ‖gT (↑(-R) + ↑y * I)‖ * Real.exp (-(T * R)) *
              ‖(1 + (↑(-R) + ↑y * I : ℂ) ^ 2 / ↑(R ^ 2)) / (↑(-R) + ↑y * I)‖
          ≤ (B * Real.exp (R * T) / R) * Real.exp (-(T * R)) * (3 / R) := by gcongr
        _ = 3 * B / R ^ 2 := by
            have h1 : Real.exp (R * T) * Real.exp (-(T * R)) = 1 := by
              rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
            calc (B * Real.exp (R * T) / R) * Real.exp (-(T * R)) * (3 / R)
                = B * (Real.exp (R * T) * Real.exp (-(T * R))) * (3 / R ^ 2) := by ring
              _ = 3 * B / R ^ 2 := by rw [h1]; ring
    · rw [sub_neg_eq_add, abs_of_pos (by linarith : 0 < R + R)]; field_simp [hR.ne']; linarith
  -- Bound the 3 left-part integrals for G
  have hint_exp_horiz : ∫ x in (-δ)..(0 : ℝ), M * Real.exp (T * x) ≤ M / T := by
    rw [intervalIntegral.integral_const_mul]
    have hd : ∀ x ∈ uIcc (-δ) 0,
        HasDerivAt (fun s => Real.exp (T * s) / T) (Real.exp (T * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun s => T * s) T x := by simpa using (hasDerivAt_id x).const_mul T
      have h2 := h1.exp.div_const T
      have heq : Real.exp (T * x) * T / T = Real.exp (T * x) := by field_simp [hT_pos.ne']
      rwa [heq] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s => Real.exp (T * s)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]
    have : 0 ≤ Real.exp (T * -δ) := Real.exp_nonneg _
    rw [← sub_div]
    calc M * ((1 - Real.exp (T * -δ)) / T) ≤ M * (1 / T) := by gcongr; linarith
      _ = M / T := by ring
  have hb_G_bot : ‖∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑(-R) * I)‖ ≤ M / T := by
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by linarith)) ?_
    refine le_trans (intervalIntegral.integral_mono_on (by linarith) hint_FG_bot.norm
      ((continuous_const.mul (by fun_prop)).intervalIntegrable _ _) fun x hx => ?_) hint_exp_horiz
    have hnorm : ‖F_G (↑x + ↑(-R) * I)‖ =
        ‖φ (↑x + ↑(-R) * I)‖ * Real.exp (T * x) := by
      have : F_G (↑x + ↑(-R) * I) = φ (↑x + ↑(-R) * I) * Complex.exp (↑T * (↑x + ↑(-R) * I)) := by
        simp only [F_G, φ, W]; ring
      rw [this, norm_mul, Complex.norm_exp]; simp
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (hM1' x hx) (Real.exp_nonneg _)
  have hb_G_top : ‖∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑R * I)‖ ≤ M / T := by
    refine le_trans (intervalIntegral.norm_integral_le_integral_norm (by linarith)) ?_
    refine le_trans (intervalIntegral.integral_mono_on (by linarith) hint_FG_top.norm
      ((continuous_const.mul (by fun_prop)).intervalIntegrable _ _) fun x hx => ?_) hint_exp_horiz
    have hnorm : ‖F_G (↑x + ↑R * I)‖ =
        ‖φ (↑x + ↑R * I)‖ * Real.exp (T * x) := by
      have : F_G (↑x + ↑R * I) = φ (↑x + ↑R * I) * Complex.exp (↑T * (↑x + ↑R * I)) := by
        simp only [F_G, φ, W]; ring
      rw [this, norm_mul, Complex.norm_exp]; simp
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (hM2' x hx) (Real.exp_nonneg _)
  have hb_G_vert : ‖I * ∫ y in (-R)..R, F_G (↑(-δ) + ↑y * I)‖ ≤ 2 * R * M * Real.exp (-T * δ) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Real.exp (-T * δ)) ?_) ?_
    · intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      have hnorm : ‖F_G (↑(-δ) + ↑y * I)‖ =
          ‖φ (↑(-δ) + ↑y * I)‖ * Real.exp (-T * δ) := by
        have : F_G (↑(-δ) + ↑y * I) = φ (↑(-δ) + ↑y * I) * Complex.exp (↑T * (↑(-δ) + ↑y * I)) := by
          simp only [F_G, φ, W]; ring
        rw [this, norm_mul, Complex.norm_exp]; simp [mul_neg]
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right (hM3' y ⟨hy.1.le, hy.2⟩) (Real.exp_nonneg _)
    · rw [sub_neg_eq_add, abs_of_pos (by linarith : 0 < R + R)]; ring_nf; rfl
  -- Combine all bounds!
  have htotal : ‖rectInt F_all (-δ) R (-R) R‖ ≤
      24 * B / R + 2 * M / T + 2 * R * M * Real.exp (-T * δ) := by
    rw [hdecomp]
    have htri1 : ‖((∫ x in (0 : ℝ)..R, F_all (↑x + ↑(-R) * I)) - (∫ x in (0 : ℝ)..R, F_all (↑x + ↑R * I)) +
        I * ∫ y in (-R)..R, F_all (↑R + ↑y * I))‖ ≤ 12 * B / R := by
      calc _ ≤ ‖(∫ x in (0 : ℝ)..R, F_all (↑x + ↑(-R) * I)) - (∫ x in (0 : ℝ)..R, F_all (↑x + ↑R * I))‖ +
                ‖I * ∫ y in (-R)..R, F_all (↑R + ↑y * I)‖ := norm_add_le _ _
        _ ≤ (‖∫ x in (0 : ℝ)..R, F_all (↑x + ↑(-R) * I)‖ + ‖∫ x in (0 : ℝ)..R, F_all (↑x + ↑R * I)‖) +
                ‖I * ∫ y in (-R)..R, F_all (↑R + ↑y * I)‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ (3 * B / R + 3 * B / R) + 6 * B / R := by gcongr
        _ = 12 * B / R := by ring
    have htri2 : ‖((∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑(-R) * I)) - (∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑R * I)) -
        I * ∫ y in (-R)..R, F_G (↑(-δ) + ↑y * I))‖ ≤ 2 * M / T + 2 * R * M * Real.exp (-T * δ) := by
      calc _ ≤ ‖(∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑(-R) * I)) - (∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑R * I))‖ +
                ‖I * ∫ y in (-R)..R, F_G (↑(-δ) + ↑y * I)‖ := norm_sub_le _ _
        _ ≤ (‖∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑(-R) * I)‖ + ‖∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑R * I)‖) +
                ‖I * ∫ y in (-R)..R, F_G (↑(-δ) + ↑y * I)‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ (M / T + M / T) + 2 * R * M * Real.exp (-T * δ) := by gcongr
        _ = 2 * M / T + 2 * R * M * Real.exp (-T * δ) := by ring
    have htri3 : ‖((∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑(-R) * I)) - (∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑R * I)) -
        I * ∫ y in (-R)..R, F_g (↑(-R) + ↑y * I))‖ ≤ 12 * B / R := by
      calc _ ≤ ‖(∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑(-R) * I)) - (∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑R * I))‖ +
                ‖I * ∫ y in (-R)..R, F_g (↑(-R) + ↑y * I)‖ := norm_sub_le _ _
        _ ≤ (‖∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑(-R) * I)‖ + ‖∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑R * I)‖) +
                ‖I * ∫ y in (-R)..R, F_g (↑(-R) + ↑y * I)‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ (3 * B / R + 3 * B / R) + 6 * B / R := by gcongr
        _ = 12 * B / R := by ring
    calc _ ≤ ‖((∫ x in (0 : ℝ)..R, F_all (↑x + ↑(-R) * I)) - (∫ x in (0 : ℝ)..R, F_all (↑x + ↑R * I)) +
                I * ∫ y in (-R)..R, F_all (↑R + ↑y * I)) +
              ((∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑(-R) * I)) - (∫ x in (-δ)..(0 : ℝ), F_G (↑x + ↑R * I)) -
                I * ∫ y in (-R)..R, F_G (↑(-δ) + ↑y * I))‖ +
              ‖((∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑(-R) * I)) - (∫ x in (-R)..(0 : ℝ), F_g (↑x + ↑R * I)) -
                I * ∫ y in (-R)..R, F_g (↑(-R) + ↑y * I))‖ := norm_sub_le _ _
      _ ≤ (12 * B / R + (2 * M / T + 2 * R * M * Real.exp (-T * δ))) + 12 * B / R := by
            gcongr; exact (norm_add_le _ _).trans (add_le_add htri1 htri2)
      _ = 24 * B / R + 2 * M / T + 2 * R * M * Real.exp (-T * δ) := by ring
  have h2pi_eq : ‖2 * ↑Real.pi * I * (G 0 - gT 0)‖ = 2 * Real.pi * ‖G 0 - gT 0‖ := by
    simp [abs_of_pos Real.pi_pos]
  have hMT : 2 * M / T < Real.pi * ε / 2 := by
    have h1 : 4 * M / (Real.pi * ε) < T :=
      lt_of_lt_of_le (by linarith) (((le_max_left _ _).trans (le_max_right _ _)).trans hT_ge)
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_iff₀ (by positivity)] at h1 ⊢
    nlinarith
  have hMexp : 2 * R * M * Real.exp (-T * δ) < Real.pi * ε / 2 := by
    have h1 : Real.log (4 * R * M / (Real.pi * ε) + 1) < T * δ := by
      have hge : (Real.log (4 * R * M / (Real.pi * ε) + 1) + 1) / δ ≤ T :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hT_ge
      have := (div_le_iff₀ hδ).mp hge
      linarith
    have hpos : 0 < 4 * R * M / (Real.pi * ε) + 1 := by positivity
    have h2 : 4 * R * M / (Real.pi * ε) + 1 < Real.exp (T * δ) := by
      rwa [← Real.log_lt_iff_lt_exp hpos]
    have h3 : 4 * R * M / (Real.pi * ε) < Real.exp (T * δ) := by linarith
    rw [show -T * δ = -(T * δ) by ring, Real.exp_neg]
    have hexp_pos : 0 < Real.exp (T * δ) := Real.exp_pos _
    rw [← div_eq_mul_inv, div_lt_iff₀ hexp_pos]
    have h4 := (div_lt_iff₀ (by positivity : 0 < Real.pi * ε)).mp h3
    nlinarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfinal : 2 * Real.pi * ‖G 0 - gT 0‖ < 2 * Real.pi * ε := by
    calc 2 * Real.pi * ‖G 0 - gT 0‖
        = ‖rectInt F_all (-δ) R (-R) R‖ := by rw [← h2pi_eq, hcauchy]
      _ ≤ 24 * B / R + 2 * M / T + 2 * R * M * Real.exp (-T * δ) := htotal
      _ < Real.pi * ε + Real.pi * ε / 2 + Real.pi * ε / 2 := by
          have hRb : 24 * B / R < Real.pi * ε := by
            have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi * R)).mp hR_bound
            rw [div_lt_iff₀ hR]; linarith
          linarith
      _ = 2 * Real.pi * ε := by ring
  nlinarith

-- ============================================================================
-- Section 2: Prime Number Theorem via Newman's Tauberian Theorem
-- ============================================================================

noncomputable def G_pnt (z : ℂ) : ℂ :=
  (z + 1)⁻¹ * (-deriv (DirichletCharacter.LFunctionTrivChar₁ 1) (z + 1) /
    DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1)) - (z + 1)⁻¹

lemma differentiableOn_G_pnt :
    ∃ U : Set ℂ, IsOpen U ∧ {z : ℂ | 0 ≤ z.re} ⊆ U ∧ DifferentiableOn ℂ G_pnt U := by
  let F := DirichletCharacter.LFunctionTrivChar₁ 1
  let U : Set ℂ := {z : ℂ | F (z + 1) ≠ 0 ∧ z + 1 ≠ 0}
  have hF_diff : Differentiable ℂ F := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage (hF_diff.continuous.comp (continuous_id.add continuous_const))).inter
      (isOpen_ne.preimage (continuous_id.add continuous_const))
  have hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    change 0 ≤ z.re at hz
    have hre : 1 ≤ (z + 1).re := by simp; linarith
    refine ⟨?_, fun h => by have := congr_arg Complex.re h; simp at this; linarith⟩
    by_cases h1 : z + 1 = 1
    · rw [h1]; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
    · dsimp only [F, DirichletCharacter.LFunctionTrivChar₁]
      rw [Function.update_of_ne h1, mul_ne_zero_iff]
      refine ⟨sub_ne_zero.mpr h1, ?_⟩
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h1]
      simp [riemannZeta_ne_zero_of_one_le_re hre]
  have hG_diff : DifferentiableOn ℂ G_pnt U := by
    intro z hz
    have hdF : Differentiable ℂ (deriv F) := hF_diff.deriv
    have h1 : DifferentiableAt ℂ (fun w => (w + 1)⁻¹) z :=
      (differentiableAt_id.add (differentiableAt_const _)).inv hz.2
    have h2 : DifferentiableAt ℂ (fun w => -deriv F (w + 1) / F (w + 1)) z :=
      ((hdF (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const _))).neg.div
        ((hF_diff (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const _))) hz.1
    exact ((h1.mul h2).sub h1).differentiableWithinAt
  exact ⟨U, hU_open, hU_sub, hG_diff⟩

lemma G_pnt_eq_LSeries {z : ℂ} (hz : 0 < z.re) :
    G_pnt z = (z + 1)⁻¹ * LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (z + 1) - z⁻¹ := by
  have hs_re : 1 < (z + 1).re := by simp; linarith
  have hs_ne1 : z + 1 ≠ 1 := fun h => by have := congr_arg Complex.re h; simp at this; linarith
  have hz_ne0 : z ≠ 0 := fun h => by subst h; simp at hz
  have hs_ne0 : z + 1 ≠ 0 := fun h => by have := congr_arg Complex.re h; simp at this; linarith
  have hzeta_ne : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
  have htriv : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  have hF_val : DirichletCharacter.LFunctionTrivChar₁ 1 (z + 1) = z * riemannZeta (z + 1) := by
    dsimp only [DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_of_ne hs_ne1, htriv]; ring
  have hF_deriv : deriv (DirichletCharacter.LFunctionTrivChar₁ 1) (z + 1) =
      z * deriv riemannZeta (z + 1) + riemannZeta (z + 1) := by
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs_ne1, htriv]; ring
  rw [G_pnt, hF_val, hF_deriv, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re]
  field_simp [hz_ne0, hs_ne0, hzeta_ne]
  ring

lemma laplace_psi {z : ℂ} (hz : 0 < z.re) :
    G_pnt z = ∫ t in Ioi (0 : ℝ),
      (((Real.exp (-t) * ψ (Real.exp t) - 1 : ℝ) : ℂ)) * Complex.exp (-z * ↑t) := by
  let s : ℂ := z + 1
  have hs_re : 1 < s.re := by simp [s]; linarith
  have hs_ne : s ≠ 0 := fun h => by have := congr_arg Complex.re h; simp at this; linarith
  have hz_ne : z ≠ 0 := fun h => by subst h; simp at hz
  -- Integrability of exp(-t) * ψ(exp t) * exp(-z*t) = ψ(exp t) * exp(-s*t)
  have hpsi_bdd : ∀ t ≥ 0, |Real.exp (-t) * ψ (Real.exp t)| ≤ Real.log 4 + 4 := by
    intro t _
    rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Chebyshev.psi_nonneg _))]
    calc Real.exp (-t) * ψ (Real.exp t)
        ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) :=
          mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = Real.log 4 + 4 := by rw [← mul_assoc, mul_comm (Real.exp (-t)), mul_assoc,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hpsi_meas : Measurable (fun t : ℝ => ψ (Real.exp t)) :=
    Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable
  have hint_exp : IntegrableOn (fun t : ℝ => (Real.log 4 + 4) * Real.exp (-z.re * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul _
  have hint1 : IntegrableOn (fun t : ℝ => (↑(Real.exp (-t) * ψ (Real.exp t)) : ℂ) * Complex.exp (-z * ↑t))
      (Ioi 0) volume := by
    refine hint_exp.mono'
      (((Complex.continuous_ofReal.measurable.comp
        ((Real.continuous_exp.measurable.comp measurable_neg).mul hpsi_meas)).mul
        (by fun_prop)).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      mul_zero, sub_zero]
    rw [← abs_mul]
    exact mul_le_mul_of_nonneg_right (hpsi_bdd t ht.le) (Real.exp_nonneg _)
  have hint2 : IntegrableOn (fun t : ℝ => Complex.exp (-z * ↑t)) (Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).mono' (by fun_prop) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => ?_
    simp [Complex.norm_exp]
  have hint_one : ∫ t in Ioi (0 : ℝ), Complex.exp (-z * ↑t) = z⁻¹ := by
    have h := integral_exp_mul_complex_Ioi (a := -z) (by simp; linarith) 0
    simpa [neg_mul, mul_comm z] using h
  have hsub : (∫ t in Ioi (0 : ℝ),
      (((Real.exp (-t) * ψ (Real.exp t) - 1 : ℝ) : ℂ)) * Complex.exp (-z * ↑t)) =
      (∫ t in Ioi (0 : ℝ), (↑(Real.exp (-t) * ψ (Real.exp t)) : ℂ) * Complex.exp (-z * ↑t)) - z⁻¹ := by
    have hfun : (fun t : ℝ => (((Real.exp (-t) * ψ (Real.exp t) - 1 : ℝ) : ℂ)) * Complex.exp (-z * ↑t)) =
        fun t => (↑(Real.exp (-t) * ψ (Real.exp t)) : ℂ) * Complex.exp (-z * ↑t) - Complex.exp (-z * ↑t) := by
      ext t; push_cast; ring
    rw [hfun, integral_sub hint1 hint2, hint_one]
  rw [hsub, G_pnt_eq_LSeries hz]
  congr 1
  -- Show ∫ t in Ioi 0, ψ(exp t) * exp(-s*t) = s⁻¹ * L Λ s
  have hfun_s : (fun t : ℝ => (↑(Real.exp (-t) * ψ (Real.exp t)) : ℂ) * Complex.exp (-z * ↑t)) =
      fun t => (↑(ψ (Real.exp t)) : ℂ) * Complex.exp (-s * ↑t) := by
    ext t
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, mul_assoc, mul_comm (Complex.exp _),
      mul_assoc, ← Complex.exp_add]
    congr 2; simp only [s]; ring
  rw [hfun_s]
  -- Approximate ∫_{Ioi 0} by ∫_{Ioc 0 (log (N+1))} as N → ∞
  have hlim_int : Tendsto (fun N : ℕ => ∫ t in Ioc (0 : ℝ) (Real.log (N + 1 : ℕ)),
      (↑(ψ (Real.exp t)) : ℂ) * Complex.exp (-s * ↑t)) atTop
      (nhds (∫ t in Ioi (0 : ℝ), (↑(ψ (Real.exp t)) : ℂ) * Complex.exp (-s * ↑t))) := by
    have hlim_r := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (f := fun t => (↑(ψ (Real.exp t)) : ℂ) * Complex.exp (-s * ↑t))
      (by rwa [← hfun_s]) tendsto_id
    have hlog_top : Tendsto (fun N : ℕ => Real.log ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine (hlim_r.comp hlog_top).congr' ?_
    filter_upwards with N
    simp only [Function.comp_apply, id_eq]
    rw [intervalIntegral.integral_of_le (Real.log_nonneg (by norm_cast; omega))]
  -- Compute ∫_{0}^{log(N+1)} ψ(exp t) exp(-s*t) dt by splitting into [log n, log(n+1)]
  have hstep : ∀ N : ℕ, ∫ t in Ioc (0 : ℝ) (Real.log (N + 1 : ℕ)),
      (↑(ψ (Real.exp t)) : ℂ) * Complex.exp (-s * ↑t) =
      s⁻¹ * ((∑ n ∈ Icc 1 N, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) / (n : ℂ) ^ s) -
        (↑(ψ N) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s)) := by
    intro N
    induction N with
    | zero =>
      simp [Chebyshev.psi_eq_zero_of_lt_two]
    | succ N ih =>
      have hle1 : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
      have hle2 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N + 2 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by norm_cast; omega)
      have hIoc_union : Ioc (0 : ℝ) (Real.log ((N + 2 : ℕ) : ℝ)) =
          Ioc 0 (Real.log ((N + 1 : ℕ) : ℝ)) ∪
          Ioc (Real.log ((N + 1 : ℕ) : ℝ)) (Real.log ((N + 2 : ℕ) : ℝ)) :=
        (Ioc_union_Ioc_eq_Ioc hle1 hle2).symm
      have hint_s : IntegrableOn (fun t : ℝ => (↑(ψ (Real.exp t)) : ℂ) * Complex.exp (-s * ↑t))
          (Ioi 0) volume := by rwa [← hfun_s]
      rw [show N + 1 + 1 = N + 2 by omega, hIoc_union,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_s.mono_set Ioc_subset_Ioi_self)
          (hint_s.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hle1))), ih]
      -- On (log(N+1), log(N+2)), ψ(exp t) = ψ(N+1)
      have hconst : ∫ t in Ioc (Real.log ((N + 1 : ℕ) : ℝ)) (Real.log ((N + 2 : ℕ) : ℝ)),
          (↑(ψ (Real.exp t)) : ℂ) * Complex.exp (-s * ↑t) =
          (↑(ψ (N + 1 : ℕ)) : ℂ) * (s⁻¹ * (((N + 1 : ℕ) : ℂ) ^ (-s) - ((N + 2 : ℕ) : ℂ) ^ (-s))) := by
        have hae : ∀ᵐ t ∂(volume.restrict (Ioc (Real.log ((N + 1 : ℕ) : ℝ)) (Real.log ((N + 2 : ℕ) : ℝ)))),
            (↑(ψ (Real.exp t)) : ℂ) * Complex.exp (-s * ↑t) =
            (↑(ψ (N + 1 : ℕ)) : ℂ) * Complex.exp (-s * ↑t) := by
          have hmem : Ioo (Real.log ((N + 1 : ℕ) : ℝ)) (Real.log ((N + 2 : ℕ) : ℝ)) ∈
              ae (volume.restrict (Ioc (Real.log ((N + 1 : ℕ) : ℝ)) (Real.log ((N + 2 : ℕ) : ℝ)))) := by
            rw [mem_ae_iff, Measure.restrict_apply' measurableSet_Ioc]
            have : (Ioo (Real.log ((N + 1 : ℕ) : ℝ)) (Real.log ((N + 2 : ℕ) : ℝ)))ᶜ ∩
                Ioc (Real.log ((N + 1 : ℕ) : ℝ)) (Real.log ((N + 2 : ℕ) : ℝ)) ⊆
                {Real.log ((N + 2 : ℕ) : ℝ)} := by
              intro x ⟨hx1, hx2⟩; simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hx1
              rcases hx1 with h | h
              · linarith [hx2.1]
              · exact le_antisymm hx2.2 h
            exact measure_mono_null this (measure_singleton _)
          filter_upwards [hmem] with t ht
          have hfloor : ⌊Real.exp t⌋₊ = N + 1 := by
            rw [Nat.floor_eq_iff (Real.exp_nonneg _)]
            constructor
            · have := Real.exp_lt_exp.mpr ht.1
              rw [Real.exp_log (by positivity)] at this
              exact this.le
            · have := Real.exp_lt_exp.mpr ht.2
              rw [Real.exp_log (by positivity)] at this
              exact_mod_cast this
          rw [Chebyshev.psi_eq_psi_coe_floor (Real.exp t), hfloor]
        rw [MeasureTheory.integral_congr_ae hae,
          integral_const_mul, ← intervalIntegral.integral_of_le hle2]
        congr 1
        have hd : ∀ t ∈ uIcc (Real.log ((N + 1 : ℕ) : ℝ)) (Real.log ((N + 2 : ℕ) : ℝ)),
            HasDerivAt (fun u : ℝ => -(s⁻¹ * Complex.exp (-s * ↑u))) (Complex.exp (-s * ↑t)) t := by
          intro t _
          have h1 : HasDerivAt (fun u : ℝ => -s * (u : ℂ)) (-s) t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
          have h2 := ((h1.cexp).const_mul s⁻¹).fun_neg
          have heq : -(s⁻¹ * (Complex.exp (-s * ↑t) * -s)) = Complex.exp (-s * ↑t) := by
            field_simp [hs_ne]
          rwa [heq] at h2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun u : ℝ => Complex.exp (-s * ↑u)).intervalIntegrable _ _)]
        have hcpow : ∀ k : ℕ, 0 < k →
            Complex.exp (-s * ↑(Real.log (k : ℝ))) = (k : ℂ) ^ (-s) := by
          intro k hk
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hk.ne'),
            ← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
          ring_nf
        rw [hcpow (N + 1) (by omega), hcpow (N + 2) (by omega)]
        ring
      rw [hconst]
      have hpsi_succ : ψ ((N + 1 : ℕ) : ℝ) = ψ (N : ℝ) + ArithmeticFunction.vonMangoldt (N + 1) := by
        simp only [Chebyshev.psi, Nat.floor_natCast]
        rw [show Finset.Ioc 0 (N + 1) = insert (N + 1) (Finset.Ioc 0 N) by ext k; simp; omega,
          Finset.sum_insert (by simp), add_comm]
      have hsum_succ : ∑ n ∈ Finset.Icc 1 (N + 1), (↑(ArithmeticFunction.vonMangoldt n) : ℂ) / (n : ℂ) ^ s =
          (∑ n ∈ Finset.Icc 1 N, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) / (n : ℂ) ^ s) +
          (↑(ArithmeticFunction.vonMangoldt (N + 1)) : ℂ) / ((N + 1 : ℕ) : ℂ) ^ s := by
        rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by ext k; simp; omega,
          Finset.sum_insert (by simp), add_comm]
      rw [hsum_succ, hpsi_succ, Complex.ofReal_add, Complex.cpow_neg]
      simp only [div_eq_mul_inv]
      ring
  -- Show RHS of hstep tends to s⁻¹ * L Λ s
  have hlim_rhs : Tendsto (fun N : ℕ =>
      s⁻¹ * ((∑ n ∈ Icc 1 N, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) / (n : ℂ) ^ s) -
        (↑(ψ N) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s))) atTop
      (nhds (s⁻¹ * LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s)) := by
    have hsum_lim : Tendsto (fun N : ℕ =>
        ∑ n ∈ Icc 1 N, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) / (n : ℂ) ^ s) atTop
        (nhds (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s)) := by
      have hs_summ : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
        ArithmeticFunction.LSeriesSummable_vonMangoldt hs_re
      have h1 := hs_summ.hasSum.tendsto_sum_nat
      refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
      simp only [Function.comp_apply]
      rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by ext k; simp; omega,
        Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by simp at hn; omega
      simp [LSeries.term_of_ne_zero hn0]
    have hrem_lim : Tendsto (fun N : ℕ => (↑(ψ N) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ N : ℕ, ‖(↑(ψ N) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
          (Real.log 4 + 4) * ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
        intro N
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg _),
          Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
        calc ψ N * ((N + 1 : ℕ) : ℝ) ^ (-s.re)
            ≤ ((Real.log 4 + 4) * (N : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)) (by positivity)
          _ ≤ ((Real.log 4 + 4) * ((N + 1 : ℕ) : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) := by
              gcongr; norm_cast; omega
          _ = (Real.log 4 + 4) * (((N + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re)) := by
              rw [Real.rpow_one]; ring
          _ = (Real.log 4 + 4) * ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
              rw [← Real.rpow_add (by positivity), sub_eq_add_neg]
      refine squeeze_zero (fun N => norm_nonneg _) hbound ?_
      have h0 : Tendsto (fun x : ℝ => (Real.log 4 + 4) * x ^ (1 - s.re)) atTop (nhds 0) := by
        simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hs_re)).const_mul (Real.log 4 + 4)
      convert h0.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) using 1
      ext N; simp [sub_eq_add_neg]
    simpa using (hsum_lim.sub hrem_lim).const_mul s⁻¹
  exact tendsto_nhds_unique hlim_rhs (hlim_int.congr hstep)

lemma tendsto_psi_div : Tendsto (fun x : ℝ => ψ x / x) atTop (nhds 1) := by
  let f : ℝ → ℝ := fun t => Real.exp (-t) * ψ (Real.exp t) - 1
  have hf_meas : Measurable f :=
    ((Real.continuous_exp.measurable.comp measurable_neg).mul
      (Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable)).sub measurable_const
  let B : ℝ := Real.log 4 + 5
  have hB : 0 ≤ B := by positivity
  have hf_bdd : ∀ t ≥ 0, |f t| ≤ B := by
    intro t _
    have h1 : 0 ≤ Real.exp (-t) * ψ (Real.exp t) :=
      mul_nonneg (Real.exp_nonneg _) (Chebyshev.psi_nonneg _)
    have h2 : Real.exp (-t) * ψ (Real.exp t) ≤ Real.log 4 + 4 := by
      calc Real.exp (-t) * ψ (Real.exp t)
          ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) :=
            mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ = Real.log 4 + 4 := by rw [← mul_assoc, mul_comm (Real.exp (-t)), mul_assoc,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [abs_le]; constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  obtain ⟨U, hU_open, hU_sub, hG_diff⟩ := differentiableOn_G_pnt
  have hlim_c : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (f t : ℂ)) atTop (nhds (G_pnt 0)) :=
    newman_tauberian f B hB hf_meas hf_bdd U hU_open hU_sub G_pnt hG_diff (fun z hz => laplace_psi hz)
  have hlim_r : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (nhds (G_pnt 0).re) := by
    have h := (Complex.continuous_re.tendsto (G_pnt 0)).comp hlim_c
    refine h.congr fun T => ?_
    simp [intervalIntegral.integral_ofReal]
  -- Deduce Cauchy property of ∫_a^b f t dt as a, b → ∞
  have hcauchy : ∀ δ > 0, ∃ T₀ : ℝ, ∀ a b : ℝ, T₀ ≤ a → a ≤ b → |∫ t in a..b, f t| < δ := by
    intro δ hδ
    rw [Metric.tendsto_atTop] at hlim_r
    obtain ⟨T₀, hT₀⟩ := hlim_r (δ / 2) (by positivity)
    refine ⟨max 0 T₀, fun a b ha hab => ?_⟩
    have ha0 : 0 ≤ a := (le_max_left _ _).trans ha
    have hb0 : 0 ≤ b := ha0.trans hab
    have hint_ab : ∀ u v : ℝ, 0 ≤ u → u ≤ v → IntervalIntegrable f volume u v := fun u v hu huv => by
      refine IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const
        hf_meas.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
      rw [uIoc_of_le huv] at ht
      simpa [Real.norm_eq_abs] using hf_bdd t (hu.trans ht.1.le)
    have hsub : ∫ t in a..b, f t = (∫ t in (0 : ℝ)..b, f t) - (∫ t in (0 : ℝ)..a, f t) := by
      have := intervalIntegral.integral_add_adjacent_intervals (hint_ab 0 a le_rfl ha0) (hint_ab a b ha0 hab)
      linarith
    rw [hsub]
    have h1 := hT₀ b ((le_max_right _ _).trans (ha.trans hab))
    have h2 := hT₀ a ((le_max_right _ _).trans ha)
    rw [Real.dist_eq] at h1 h2
    calc |(∫ t in (0 : ℝ)..b, f t) - (∫ t in (0 : ℝ)..a, f t)|
        = |((∫ t in (0 : ℝ)..b, f t) - (G_pnt 0).re) - ((∫ t in (0 : ℝ)..a, f t) - (G_pnt 0).re)| := by ring_nf
      _ ≤ |(∫ t in (0 : ℝ)..b, f t) - (G_pnt 0).re| + |(∫ t in (0 : ℝ)..a, f t) - (G_pnt 0).re| := abs_sub _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := by ring
  -- Tauberian step: monotone ψ implies ψ(x)/x → 1
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le : η ≤ 1 / 2 := min_le_right _ _
  have hη_lt1 : η < 1 := by linarith
  -- Upper bound: if ψ(x) ≥ (1 + η) x, then ∫_{log x}^{log((1+η)x)} f(t) dt ≥ η - log(1+η) > 0
  have hc1_pos : 0 < η - Real.log (1 + η) := by
    have := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + η) (by linarith)
    linarith
  have hc2_pos : 0 < -η - Real.log (1 - η) := by
    have := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - η) (by linarith)
    linarith
  let c : ℝ := min (η - Real.log (1 + η)) (-η - Real.log (1 - η))
  have hc_pos : 0 < c := lt_min hc1_pos hc2_pos
  obtain ⟨T₀, hT₀⟩ := hcauchy c hc_pos
  refine ⟨max 2 (Real.exp (max 0 T₀) / (1 - η)), fun x hx => ?_⟩
  have hx_ge2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx : max 0 T₀ ≤ Real.log ((1 - η) * x) := by
    have h1 : Real.exp (max 0 T₀) ≤ (1 - η) * x := by
      have := (le_max_right 2 _).trans hx
      rw [div_le_iff₀ (by linarith)] at this
      linarith
    rwa [Real.le_log_iff_exp_le (by nlinarith)]
  have hlogx0 : T₀ ≤ Real.log ((1 - η) * x) := (le_max_right _ _).trans hlogx
  have hlogx_ge : T₀ ≤ Real.log x := hlogx0.trans (Real.log_le_log (by nlinarith) (by nlinarith))
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- Lower bound: ψ(x) / x > 1 - ε
    by_contra hle
    push Not at hle
    have hpsi_le : ψ x ≤ (1 - η) * x := by
      have : ψ x / x ≤ 1 - η := by linarith [min_le_left (ε / 2) (1 / 2)]
      rwa [div_le_iff₀ hx_pos] at this
    let a : ℝ := Real.log ((1 - η) * x)
    let b : ℝ := Real.log x
    have hab : a ≤ b := Real.log_le_log (by nlinarith) (by nlinarith)
    have ha0 : 0 ≤ a := (le_max_left _ _).trans hlogx
    have hint_f : IntervalIntegrable f volume a b := by
      refine IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const
        hf_meas.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
      rw [uIoc_of_le hab] at ht
      simpa [Real.norm_eq_abs] using hf_bdd t (ha0.trans ht.1.le)
    have hle_int : ∫ t in a..b, f t ≤ ∫ t in a..b, (Real.exp (-t) * ((1 - η) * x) - 1) := by
      refine intervalIntegral.integral_mono_on hab hint_f
        ((by fun_prop : Continuous fun t => Real.exp (-t) * ((1 - η) * x) - 1).intervalIntegrable a b) ?_
      intro t ht
      have hxt : Real.exp t ≤ x := by
        calc Real.exp t ≤ Real.exp b := Real.exp_le_exp.mpr ht.2
          _ = x := Real.exp_log hx_pos
      have hpm : ψ (Real.exp t) ≤ (1 - η) * x := (Chebyshev.psi_mono hxt).trans hpsi_le
      dsimp only [f]
      gcongr
    have hcalc : ∫ t in a..b, (Real.exp (-t) * ((1 - η) * x) - 1) = η + Real.log (1 - η) := by
      have hd : ∀ t ∈ uIcc a b,
          HasDerivAt (fun s => -Real.exp (-s) * ((1 - η) * x) - s) (Real.exp (-t) * ((1 - η) * x) - 1) t := by
        intro t _
        have h0 : HasDerivAt (fun s : ℝ => -s) (-1) t := hasDerivAt_neg t
        have h1 : HasDerivAt (fun s : ℝ => -Real.exp (-s)) (Real.exp (-t)) t := by
          have h := h0.exp.fun_neg
          simpa using h
        exact (h1.mul_const ((1 - η) * x)).fun_sub (hasDerivAt_id t)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t => Real.exp (-t) * ((1 - η) * x) - 1).intervalIntegrable a b)]
      have hea : Real.exp (-a) = ((1 - η) * x)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (by nlinarith)]
      have heb : Real.exp (-b) = x⁻¹ := by rw [Real.exp_neg, Real.exp_log hx_pos]
      rw [hea, heb]
      have hba : b - a = -Real.log (1 - η) := by
        simp only [a, b]; rw [Real.log_mul (by linarith) hx_pos.ne']; ring
      have h1 : x⁻¹ * ((1 - η) * x) = 1 - η := by field_simp [hx_pos.ne']
      have h2 : ((1 - η) * x)⁻¹ * ((1 - η) * x) = 1 := inv_mul_cancel₀ (by nlinarith)
      linarith
    have hsmall := hT₀ a b hlogx0 hab
    rw [abs_lt] at hsmall
    linarith [min_le_right (η - Real.log (1 + η)) (-η - Real.log (1 - η))]
  · -- Upper bound: ψ(x) / x < 1 + ε
    by_contra hge
    push Not at hge
    have hpsi_ge : (1 + η) * x ≤ ψ x := by
      have : 1 + η ≤ ψ x / x := by linarith [min_le_left (ε / 2) (1 / 2)]
      rwa [le_div_iff₀ hx_pos] at this
    let a : ℝ := Real.log x
    let b : ℝ := Real.log ((1 + η) * x)
    have hab : a ≤ b := Real.log_le_log hx_pos (by nlinarith)
    have hint_f : IntervalIntegrable f volume a b := by
      refine IntervalIntegrable.mono_fun' (g := fun _ => B) intervalIntegrable_const
        hf_meas.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => ?_
      rw [uIoc_of_le hab] at ht
      simpa [Real.norm_eq_abs] using hf_bdd t (hlogx_nonneg.trans ht.1.le)
    have hge_int : ∫ t in a..b, (Real.exp (-t) * ((1 + η) * x) - 1) ≤ ∫ t in a..b, f t := by
      refine intervalIntegral.integral_mono_on hab
        ((by fun_prop : Continuous fun t => Real.exp (-t) * ((1 + η) * x) - 1).intervalIntegrable a b) hint_f ?_
      intro t ht
      have hxt : x ≤ Real.exp t := by
        calc x = Real.exp a := (Real.exp_log hx_pos).symm
          _ ≤ Real.exp t := Real.exp_le_exp.mpr ht.1
      have hpm : (1 + η) * x ≤ ψ (Real.exp t) := hpsi_ge.trans (Chebyshev.psi_mono hxt)
      dsimp only [f]
      gcongr
    have hcalc : ∫ t in a..b, (Real.exp (-t) * ((1 + η) * x) - 1) = η - Real.log (1 + η) := by
      have hd : ∀ t ∈ uIcc a b,
          HasDerivAt (fun s => -Real.exp (-s) * ((1 + η) * x) - s) (Real.exp (-t) * ((1 + η) * x) - 1) t := by
        intro t _
        have h0 : HasDerivAt (fun s : ℝ => -s) (-1) t := hasDerivAt_neg t
        have h1 : HasDerivAt (fun s : ℝ => -Real.exp (-s)) (Real.exp (-t)) t := by
          have h := h0.exp.fun_neg
          simpa using h
        exact (h1.mul_const ((1 + η) * x)).fun_sub (hasDerivAt_id t)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t => Real.exp (-t) * ((1 + η) * x) - 1).intervalIntegrable a b)]
      have hea : Real.exp (-a) = x⁻¹ := by rw [Real.exp_neg, Real.exp_log hx_pos]
      have heb : Real.exp (-b) = ((1 + η) * x)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (by nlinarith)]
      rw [hea, heb]
      have hba : b - a = Real.log (1 + η) := by
        simp only [a, b]; rw [Real.log_mul (by linarith) hx_pos.ne']; ring
      have h1 : x⁻¹ * ((1 + η) * x) = 1 + η := by field_simp [hx_pos.ne']
      have h2 : ((1 + η) * x)⁻¹ * ((1 + η) * x) = 1 := inv_mul_cancel₀ (by nlinarith)
      linarith
    have hsmall := hT₀ a b hlogx_ge hab
    rw [abs_lt] at hsmall
    linarith [min_le_left (η - Real.log (1 + η)) (-η - Real.log (1 - η))]

lemma tendsto_theta_div : Tendsto (fun x : ℝ => θ x / x) atTop (nhds 1) := by
  have hdiff : Tendsto (fun x : ℝ => (θ x - ψ x) / x) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ x : ℝ in atTop, ‖(θ x - ψ x) / x‖ ≤ 2 * (Real.log x / Real.sqrt x) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_div, abs_sub_comm, abs_of_pos (by linarith : 0 < x)]
      calc |ψ x - θ x| / x ≤ (2 * Real.sqrt x * Real.log x) / x := by
            gcongr; exact Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
        _ = 2 * (Real.log x / Real.sqrt x) := by
            have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
            have hpos : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
            field_simp [hpos]; rw [sq, hsq]; ring
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
    have hlog_sq : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have : (fun x : ℝ => 2 * (Real.log x / Real.sqrt x)) =ᶠ[atTop]
        (fun x : ℝ => 2 * (Real.log x / x ^ (1 / 2 : ℝ))) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.sqrt_eq_rpow]
    have h2 : Tendsto (fun x : ℝ => 2 * (Real.log x / x ^ (1 / 2 : ℝ))) atTop (nhds 0) := by
      simpa using hlog_sq.const_mul 2
    exact h2.congr' this.symm
  have hsum := tendsto_psi_div.add hdiff
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp [hx.ne']
  ring

lemma tendsto_primeCounting_div :
    Tendsto (fun n : ℕ => (π n : ℝ) / ((n : ℝ) / Real.log n)) atTop (nhds 1) := by
  have hreal : Tendsto (fun x : ℝ => (π ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (nhds 1) := by
    have h1 : Tendsto (fun x : ℝ => ((π ⌊x⌋₊ : ℝ) - θ x / Real.log x) / (x / Real.log x))
        atTop (nhds 0) := by
      have hO := Chebyshev.primeCounting_sub_theta_div_log_isBigO
      have ho : (fun x : ℝ => (π ⌊x⌋₊ : ℝ) - θ x / Real.log x) =o[atTop] (fun x : ℝ => x / Real.log x) := by
        refine hO.trans_isLittleO ?_
        rw [Asymptotics.isLittleO_iff_tendsto' ?_]
        · refine (Real.tendsto_log_atTop.inv_tendsto_atTop).congr' ?_
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
          have hlog : Real.log x ≠ 0 := (Real.log_pos hx).ne'
          have hx0 : x ≠ 0 := by linarith
          simp only [Pi.inv_apply]
          field_simp [hlog, hx0]
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx h
          have : 0 < Real.log x := Real.log_pos hx
          exact absurd h (by positivity)
      exact ho.tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => (θ x / Real.log x) / (x / Real.log x)) atTop (nhds 1) := by
      refine tendsto_theta_div.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      field_simp [this]
    have h3 := h1.add h2
    rw [zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
    ring
  refine (hreal.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp

-- ============================================================================
-- Section 3: Twin Prime Upper Bound via Selberg Sieve
-- ============================================================================

def twinCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun n => n.Prime ∧ (n + 2).Prime).card

noncomputable def nu2 (d : ℕ) : ℝ :=
  (2 : ℝ) ^ d.primeFactors.card / (d : ℝ)

noncomputable def g2 (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)

lemma g2_pos {d : ℕ} (hd : Odd d) : 0 < g2 d := by
  refine Finset.prod_pos fun p hp => ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hp_ge3 : 3 ≤ p := by
    have h2 : p ≠ 2 := fun h => by
      subst h; exact Nat.not_even_iff_odd.mpr hd (even_iff_two_dvd.mpr hp_dvd)
    have := hp_prime.two_le; omega
  have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
  exact div_pos zero_lt_two (sub_pos.mpr this)

lemma g2_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    g2 (a * b) = g2 a * g2 b := by
  simp only [g2]
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]

lemma nu2_pos {d : ℕ} (hd : d ≠ 0) : 0 < nu2 d := by
  unfold nu2; positivity

lemma nu2_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    nu2 (a * b) = nu2 a * nu2 b := by
  simp only [nu2]
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hab.disjoint_primeFactors,
    pow_add, Nat.cast_mul, mul_div_mul_comm]

lemma nu2_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    nu2 (Nat.lcm a b) = nu2 a * nu2 b / nu2 (Nat.gcd a b) := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hg0 : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha0
  have hl0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  have hmul : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
  -- For squarefree a, b: primeFactors (lcm a b) = primeFactors a ∪ primeFactors b
  -- and primeFactors (gcd a b) = primeFactors a ∩ primeFactors b
  have hpf_union : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq, hl0, ha0, hb0, not_false_eq_true,
      and_true]
    exact ⟨fun ⟨hp, hd⟩ => (hp.dvd_mul.mp (hd.trans (by rw [← hmul]; exact dvd_mul_left _ _))).imp
      (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩),
      fun h => h.elim (fun ⟨hp, hd⟩ => ⟨hp, hd.trans (Nat.dvd_lcm_left a b)⟩)
        (fun ⟨hp, hd⟩ => ⟨hp, hd.trans (Nat.dvd_lcm_right a b)⟩)⟩
  have hpf_inter : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_inter, ne_eq, hg0, ha0, hb0, not_false_eq_true,
      and_true]
    exact ⟨fun ⟨hp, hd⟩ => ⟨⟨hp, hd.trans (Nat.gcd_dvd_left a b)⟩, ⟨hp, hd.trans (Nat.gcd_dvd_right a b)⟩⟩,
      fun ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩ => ⟨hp, Nat.dvd_gcd h1 h2⟩⟩
  have hcard : (Nat.lcm a b).primeFactors.card + (Nat.gcd a b).primeFactors.card =
      a.primeFactors.card + b.primeFactors.card := by
    rw [hpf_union, hpf_inter, Finset.card_union_add_card_inter]
  have hnu_pos : nu2 (Nat.gcd a b) ≠ 0 := (nu2_pos hg0).ne'
  rw [eq_div_iff hnu_pos]
  simp only [nu2]
  rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, hcard]
  congr 1
  exact_mod_cast (mul_comm _ _).trans hmul

lemma inv_nu2_eq_sum_inv_g2 {d : ℕ} (hd_sq : Squarefree d) (hd_odd : Odd d) :
    (nu2 d)⁻¹ = ∑ l ∈ d.divisors, (g2 l)⁻¹ := by
  have hd0 : d ≠ 0 := hd_sq.ne_zero
  have hprod : (nu2 d)⁻¹ = ∏ p ∈ d.primeFactors, (1 + ((2 : ℝ) / ((p : ℝ) - 2))⁻¹) := by
    have h1 : (nu2 d)⁻¹ = ∏ p ∈ d.primeFactors, ((p : ℝ) / 2) := by
      unfold nu2
      rw [inv_div, Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hd_sq]
    rw [h1]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_ge3 : 3 ≤ p := by
      have h2 : p ≠ 2 := fun h => by
        subst h; exact Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr hp_dvd)
      have := hp_prime.two_le; omega
    field_simp; ring
  rw [hprod, Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powerset] at hs
    rw [Nat.mem_divisors]
    refine ⟨?_, hd0⟩
    rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hs
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_powerset] at hs₁ hs₂
    have hpf : ∀ s ⊆ d.primeFactors, (∏ p ∈ s, p).primeFactors = s := fun s hs => by
      have hsq : Squarefree (∏ p ∈ s, p) := by
        refine Squarefree.squarefree_of_dvd ?_ hd_sq
        rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hs
      ext p
      simp only [Nat.mem_primeFactors, ne_eq, hsq.ne_zero, not_false_eq_true, and_true]
      refine ⟨fun ⟨hp, hdvd⟩ => ?_, fun h => ⟨Nat.prime_of_mem_primeFactors (hs h), Finset.dvd_prod_of_mem _ h⟩⟩
      obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      have hq_prime := Nat.prime_of_mem_primeFactors (hs hq)
      rwa [(Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq]
    rw [← hpf s₁ hs₁, ← hpf s₂ hs₂, heq]
  · intro l hl
    rw [Nat.mem_divisors] at hl
    refine ⟨l.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hl.1 hd0), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree (hd_sq.squarefree_of_dvd hl.1)
  · intro s hs
    rw [Finset.mem_powerset] at hs
    have hsq : Squarefree (∏ p ∈ s, p) := by
      refine Squarefree.squarefree_of_dvd ?_ hd_sq
      rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hs
    have hpf : (∏ p ∈ s, p).primeFactors = s := by
      ext p
      simp only [Nat.mem_primeFactors, ne_eq, hsq.ne_zero, not_false_eq_true, and_true]
      refine ⟨fun ⟨hp, hdvd⟩ => ?_, fun h => ⟨Nat.prime_of_mem_primeFactors (hs h), Finset.dvd_prod_of_mem _ h⟩⟩
      obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hs hq))).mp hpq]
    simp only [g2, hpf, Finset.prod_inv_distrib]

lemma g2_div_nu2_eq_sum_g2 {d : ℕ} (hd_sq : Squarefree d) (hd_odd : Odd d) :
    g2 d / nu2 d = ∑ m ∈ d.divisors, g2 m := by
  have hd0 : d ≠ 0 := hd_sq.ne_zero
  have hprod : g2 d / nu2 d = ∏ p ∈ d.primeFactors, (1 + (2 : ℝ) / ((p : ℝ) - 2)) := by
    have h1 : g2 d / nu2 d = ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 2)) := by
      unfold g2 nu2
      have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd_sq]
      rw [div_div_eq_mul_div, ← Finset.prod_const, hd_prod, mul_div_assoc,
        ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => by ring
    rw [h1]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_ge3 : 3 ≤ p := by
      have h2 : p ≠ 2 := fun h => by
        subst h; exact Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr hp_dvd)
      have := hp_prime.two_le; omega
    have : (p : ℝ) - 2 ≠ 0 := by
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
      linarith
    field_simp; ring
  rw [hprod, Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powerset] at hs
    rw [Nat.mem_divisors]
    refine ⟨?_, hd0⟩
    rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hs
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_powerset] at hs₁ hs₂
    have hpf : ∀ s ⊆ d.primeFactors, (∏ p ∈ s, p).primeFactors = s := fun s hs => by
      have hsq : Squarefree (∏ p ∈ s, p) := by
        refine Squarefree.squarefree_of_dvd ?_ hd_sq
        rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hs
      ext p
      simp only [Nat.mem_primeFactors, ne_eq, hsq.ne_zero, not_false_eq_true, and_true]
      refine ⟨fun ⟨hp, hdvd⟩ => ?_, fun h => ⟨Nat.prime_of_mem_primeFactors (hs h), Finset.dvd_prod_of_mem _ h⟩⟩
      obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hs hq))).mp hpq]
    rw [← hpf s₁ hs₁, ← hpf s₂ hs₂, heq]
  · intro m hm
    rw [Nat.mem_divisors] at hm
    refine ⟨m.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hm.1 hd0), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree (hd_sq.squarefree_of_dvd hm.1)
  · intro s hs
    rw [Finset.mem_powerset] at hs
    have hsq : Squarefree (∏ p ∈ s, p) := by
      refine Squarefree.squarefree_of_dvd ?_ hd_sq
      rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hs
    have hpf : (∏ p ∈ s, p).primeFactors = s := by
      ext p
      simp only [Nat.mem_primeFactors, ne_eq, hsq.ne_zero, not_false_eq_true, and_true]
      refine ⟨fun ⟨hp, hdvd⟩ => ?_, fun h => ⟨Nat.prime_of_mem_primeFactors (hs h), Finset.dvd_prod_of_mem _ h⟩⟩
      obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hs hq))).mp hpq]
    simp only [g2, hpf]

-- Counting solutions to d | n*(n+2) in Finset.Icc 1 N for odd squarefree d
lemma card_dvd_mul_add_two_mod (d : ℕ) (hd_sq : Squarefree d) (hd_odd : Odd d) :
    ((Finset.range d).filter fun r => d ∣ r * (r + 2)).card = 2 ^ d.primeFactors.card := by
  have hd0 : d ≠ 0 := hd_sq.ne_zero
  -- Induction on primeFactors.card via peeling off a prime factor
  induction hn : d.primeFactors.card generalizing d with
  | zero =>
    have hd1 : d = 1 := by
      rw [← Nat.prod_primeFactors_of_squarefree hd_sq, Finset.card_eq_zero.mp hn, Finset.prod_empty]
    subst hd1; decide
  | succ k ih =>
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < d.primeFactors.card)
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    let m := d / p
    have hpm : p * m = d := Nat.mul_div_cancel' hp_dvd
    have hm_sq : Squarefree m := hd_sq.squarefree_of_dvd (by rw [← hpm]; exact dvd_mul_left _ _)
    have hm_odd : Odd m := by
      have := hpm ▸ hd_odd
      exact (Nat.odd_mul.mp this).2
    have hcop : Nat.Coprime p m := by
      rw [Nat.Prime.coprime_iff_not_dvd hp_prime]
      intro hdiv
      have hp2 : p * p ∣ d := by rw [← hpm]; exact mul_dvd_mul_left p hdiv
      exact hp_prime.ne_one (Nat.isUnit_iff.mp (hd_sq p hp2))
    have hpf_m : m.primeFactors.card = k := by
      have h1 : d.primeFactors = insert p m.primeFactors := by
        rw [← hpm, Nat.primeFactors_mul hp_prime.ne_zero hm_sq.ne_zero, hp_prime.primeFactors]
        simp
      have hp_not : p ∉ m.primeFactors := by
        rw [Nat.mem_primeFactors]; rintro ⟨_, hdiv, _⟩
        exact (Nat.Prime.coprime_iff_not_dvd hp_prime).mp hcop hdiv
      rw [h1, Finset.card_insert_of_notMem hp_not] at hn
      omega
    have hcard_p : ((Finset.range p).filter fun r => p ∣ r * (r + 2)).card = 2 := by
      have hp_ge3 : 3 ≤ p := by
        have h2 : p ≠ 2 := fun h => by
          subst h; exact Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr hp_dvd)
        have := hp_prime.two_le; omega
      have hset : (Finset.range p).filter (fun r => p ∣ r * (r + 2)) = {0, p - 2} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hr, hdvd⟩
          rcases hp_prime.dvd_mul.mp hdvd with h | h
          · left; exact Nat.eq_zero_of_dvd_of_lt h hr
          · right
            have hlt : r + 2 < 2 * p := by omega
            have hle : p ≤ r + 2 := Nat.le_of_dvd (by omega) h
            obtain ⟨q, hq⟩ := h
            have hq1 : q = 1 := by nlinarith
            rw [hq1, mul_one] at hq
            omega
        · rintro (rfl | rfl)
          · exact ⟨hp_prime.pos, by simp⟩
          · refine ⟨by omega, ?_⟩
            rw [Nat.sub_add_cancel (by omega : 2 ≤ p)]
            exact dvd_mul_left p (p - 2)
      rw [hset, Finset.card_pair (by omega)]
    -- Bijection via CRT: r ↦ (r % p, r % m)
    have hbij : ((Finset.range d).filter fun r => d ∣ r * (r + 2)).card =
        ((Finset.range p).filter fun r => p ∣ r * (r + 2)).card *
        ((Finset.range m).filter fun r => m ∣ r * (r + 2)).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun r _ => (r % p, r % m)) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hr ⊢
        refine ⟨⟨Nat.mod_lt r hp_prime.pos, ?_⟩, ⟨Nat.mod_lt r (Nat.pos_of_ne_zero hm_sq.ne_zero), ?_⟩⟩
        · have h1 : p ∣ r * (r + 2) := (by rw [← hpm]; exact dvd_mul_right _ _ : p ∣ d).trans hr.2
          have hmod : (r % p) * (r % p + 2) ≡ r * (r + 2) [MOD p] :=
            (Nat.mod_modEq r p).mul ((Nat.mod_modEq r p).add_right 2)
          exact (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mpr h1
        · have h1 : m ∣ r * (r + 2) := (by rw [← hpm]; exact dvd_mul_left _ _ : m ∣ d).trans hr.2
          have hmod : (r % m) * (r % m + 2) ≡ r * (r + 2) [MOD m] :=
            (Nat.mod_modEq r m).mul ((Nat.mod_modEq r m).add_right 2)
          exact (Nat.ModEq.dvd_iff hmod (dvd_refl m)).mpr h1
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_filter, Finset.mem_range, Prod.mk.injEq] at hr₁ hr₂ heq
        have hmod : r₁ ≡ r₂ [MOD d] := by
          rw [← hpm]; exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.1, heq.2⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at hmod
        exact hmod
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hab
        let r := (Nat.chineseRemainder hcop a b).val % d
        refine ⟨r, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hd0), ?_⟩
          rw [← hpm]
          refine hcop.mul_dvd_of_dvd_of_dvd ?_ ?_
          · have hrp : r ≡ a [MOD p] := by
              have h1 : r ≡ (Nat.chineseRemainder hcop a b).val [MOD p] :=
                (Nat.mod_modEq _ d).of_dvd (by rw [← hpm]; exact dvd_mul_right _ _)
              exact h1.trans (Nat.chineseRemainder hcop a b).property.1
            exact (Nat.ModEq.dvd_iff (hrp.mul (hrp.add_right 2)) (dvd_refl p)).mpr hab.1.2
          · have hrm : r ≡ b [MOD m] := by
              have h1 : r ≡ (Nat.chineseRemainder hcop a b).val [MOD m] :=
                (Nat.mod_modEq _ d).of_dvd (by rw [← hpm]; exact dvd_mul_left _ _)
              exact h1.trans (Nat.chineseRemainder hcop a b).property.2
            exact (Nat.ModEq.dvd_iff (hrm.mul (hrm.add_right 2)) (dvd_refl m)).mpr hab.2.2
        · ext
          · have hrp : r ≡ a [MOD p] :=
              ((Nat.mod_modEq _ d).of_dvd (by rw [← hpm]; exact dvd_mul_right _ _)).trans
                (Nat.chineseRemainder hcop a b).property.1
            simpa [Nat.ModEq, Nat.mod_eq_of_lt hab.1.1] using hrp
          · have hrm : r ≡ b [MOD m] :=
              ((Nat.mod_modEq _ d).of_dvd (by rw [← hpm]; exact dvd_mul_left _ _)).trans
                (Nat.chineseRemainder hcop a b).property.2
            simpa [Nat.ModEq, Nat.mod_eq_of_lt hab.2.1] using hrm
    rw [hbij, hcard_p, ih m hm_sq hm_odd hm_sq.ne_zero hpf_m, pow_succ']

lemma card_dvd_mul_add_two_approx (N d : ℕ) (hd_sq : Squarefree d) (hd_odd : Odd d) :
    |(((Finset.Icc 1 N).filter fun n => d ∣ n * (n + 2)).card : ℝ) - (N : ℝ) * nu2 d| ≤
      (2 : ℝ) ^ d.primeFactors.card := by
  have hd0 : d ≠ 0 := hd_sq.ne_zero
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  let q := N / d
  let rem := N % d
  have hN : N = q * d + rem := (Nat.div_add_mod' N d).symm
  have hrem_lt : rem < d := Nat.mod_lt N hd_pos
  -- Count on each full block Finset.Icc (k*d + 1) ((k+1)*d) equals 2^ω(d)
  have hblock : ∀ k : ℕ, ((Finset.Icc (k * d + 1) ((k + 1) * d)).filter fun n => d ∣ n * (n + 2)).card =
      2 ^ d.primeFactors.card := by
    intro k
    rw [← card_dvd_mul_add_two_mod d hd_sq hd_odd]
    refine Finset.card_bij (fun n _ => n % d) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
      refine ⟨Nat.mod_lt n hd_pos, ?_⟩
      exact (Nat.ModEq.dvd_iff ((Nat.mod_modEq n d).mul ((Nat.mod_modEq n d).add_right 2))
        (dvd_refl d)).mpr hn.2
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      have hkd : (k + 1) * d = k * d + d := by ring
      have hmod : n₁ ≡ n₂ [MOD d] := heq
      have hsub : n₁ ≤ n₂ ∨ n₂ ≤ n₁ := le_total n₁ n₂
      rcases hsub with hle | hle
      · have hdvd : d ∣ n₂ - n₁ := (Nat.modEq_iff_dvd' hle).mp hmod
        have hlt : n₂ - n₁ < d := by omega
        have := Nat.eq_zero_of_dvd_of_lt hdvd hlt; omega
      · have hdvd : d ∣ n₁ - n₂ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
        have hlt : n₁ - n₂ < d := by omega
        have := Nat.eq_zero_of_dvd_of_lt hdvd hlt; omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have hkd : (k + 1) * d = k * d + d := by ring
      let n := if r = 0 then (k + 1) * d else k * d + r
      refine ⟨n, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨by dsimp only [n]; split_ifs <;> omega, ?_⟩
        have hnr : n ≡ r [MOD d] := by
          dsimp only [n]; split_ifs with hr0
          · subst hr0; exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d (k + 1))
          · simpa [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left] using (Nat.mod_eq_of_lt hr.1).symm ▸ rfl
        exact (Nat.ModEq.dvd_iff (hnr.mul (hnr.add_right 2)) (dvd_refl d)).mpr hr.2
      · dsimp only [n]; split_ifs with hr0
        · subst hr0; exact Nat.mul_mod_left (k + 1) d
        · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr.1]
  have hfull : ((Finset.Icc 1 (q * d)).filter fun n => d ∣ n * (n + 2)).card = q * 2 ^ d.primeFactors.card := by
    induction q with
    | zero => simp
    | succ q ih =>
      have hqd : (q + 1) * d = q * d + d := by ring
      have hsplit : Finset.Icc 1 ((q + 1) * d) = Finset.Icc 1 (q * d) ∪ Finset.Icc (q * d + 1) ((q + 1) * d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (q * d)) (Finset.Icc (q * d + 1) ((q + 1) * d)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
        ih, hblock q, add_mul, one_mul]
  have htail_le : ((Finset.Icc (q * d + 1) N).filter fun n => d ∣ n * (n + 2)).card ≤ 2 ^ d.primeFactors.card := by
    have hqd : (q + 1) * d = q * d + d := by ring
    calc ((Finset.Icc (q * d + 1) N).filter fun n => d ∣ n * (n + 2)).card
        ≤ ((Finset.Icc (q * d + 1) ((q + 1) * d)).filter fun n => d ∣ n * (n + 2)).card := by
          refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
          intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
      _ = 2 ^ d.primeFactors.card := hblock q
  have hN_split : ((Finset.Icc 1 N).filter fun n => d ∣ n * (n + 2)).card =
      q * 2 ^ d.primeFactors.card + ((Finset.Icc (q * d + 1) N).filter fun n => d ∣ n * (n + 2)).card := by
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 (q * d) ∪ Finset.Icc (q * d + 1) N := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (q * d)) (Finset.Icc (q * d + 1) N) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
      hfull]
  rw [hN_split]
  have hN_real : (N : ℝ) * nu2 d = (q : ℝ) * (2 : ℝ) ^ d.primeFactors.card +
      ((rem : ℝ) / (d : ℝ)) * (2 : ℝ) ^ d.primeFactors.card := by
    unfold nu2
    have hNc : (N : ℝ) = (q : ℝ) * (d : ℝ) + (rem : ℝ) := by exact_mod_cast hN
    rw [hNc]; field_simp [Nat.cast_ne_zero.mpr hd0]
  rw [hN_real, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hdiff : ((q : ℝ) * 2 ^ d.primeFactors.card +
      (((Finset.Icc (q * d + 1) N).filter fun n => d ∣ n * (n + 2)).card : ℝ)) -
      ((q : ℝ) * 2 ^ d.primeFactors.card + (rem : ℝ) / (d : ℝ) * 2 ^ d.primeFactors.card) =
      (((Finset.Icc (q * d + 1) N).filter fun n => d ∣ n * (n + 2)).card : ℝ) -
      (rem : ℝ) / (d : ℝ) * 2 ^ d.primeFactors.card := by ring
  rw [hdiff, abs_le]
  have hrem_le1 : (rem : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hd_pos)]; exact_mod_cast hrem_lt.le
  have h1 : (0 : ℝ) ≤ (rem : ℝ) / (d : ℝ) * 2 ^ d.primeFactors.card := by positivity
  have h2 : (rem : ℝ) / (d : ℝ) * 2 ^ d.primeFactors.card ≤ 2 ^ d.primeFactors.card := by
    calc (rem : ℝ) / (d : ℝ) * 2 ^ d.primeFactors.card
        ≤ 1 * 2 ^ d.primeFactors.card := by gcongr
      _ = 2 ^ d.primeFactors.card := one_mul _
  have h3 : (((Finset.Icc (q * d + 1) N).filter fun n => d ∣ n * (n + 2)).card : ℝ) ≤ 2 ^ d.primeFactors.card := by
    exact_mod_cast htail_le
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((Finset.Icc (q * d + 1) N).filter fun n => d ∣ n * (n + 2)).card]

-- Lower bound on G(y) = ∑_{d ≤ y, d odd sqfree} g2 d ≥ (∑_{a ≤ √y, a odd} 1/a)^2
def oddSqfree (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter fun d => Odd d ∧ Squarefree d

noncomputable def G_selberg (y : ℕ) : ℝ :=
  ∑ d ∈ oddSqfree y, g2 d

set_option maxHeartbeats 800000 in
lemma G_selberg_ge_sq_sum (y : ℕ) :
    (∑ a ∈ (Finset.Icc 1 (Nat.sqrt y)).filter Odd, (a : ℝ)⁻¹) ^ 2 ≤ G_selberg y := by
  let S := (Finset.Icc 1 (Nat.sqrt y)).filter Odd
  have hsq : (∑ a ∈ S, (a : ℝ)⁻¹) ^ 2 = ∑ ab ∈ S ×ˢ S, ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹ := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ab _ => by push_cast; rw [mul_inv]
  rw [hsq]
  -- Group pairs (a, b) ∈ S × S by rad(a * b) = ∏ p ∈ (a * b).primeFactors, p
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hrad_mem : ∀ ab ∈ S ×ˢ S, rad (ab.1 * ab.2) ∈ oddSqfree y := by
    intro ⟨a, b⟩ hab
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hab
    have hab_pos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
    have hrad_dvd : rad (a * b) ∣ a * b := Nat.prod_primeFactors_dvd (a * b)
    have hrad_pos : 0 < rad (a * b) := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hab_pos.ne' hrad_dvd)
    have hrad_le : rad (a * b) ≤ y :=
      (Nat.le_of_dvd hab_pos hrad_dvd).trans
        ((Nat.mul_le_mul hab.1.1.2 hab.2.1.2).trans (Nat.sqrt_le y))
    have hrad_odd : Odd (rad (a * b)) := by
      have hab_odd : Odd (a * b) := hab.1.2.mul hab.2.2
      exact Odd.of_dvd_nat hab_odd hrad_dvd
    have hrad_sq : Squarefree (rad (a * b)) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have h1 : p ∣ ∏ q ∈ (a * b).primeFactors, q := (dvd_mul_left p p).trans hdvd
      have hpmem : p ∈ (a * b).primeFactors := by
        obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h1
        rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hpq]
      dsimp only [rad] at hdvd
      rw [← Finset.mul_prod_erase _ _ hpmem] at hdvd
      have h2 : p ∣ ∏ q ∈ (a * b).primeFactors.erase p, q :=
        (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
      obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h2
      have hqp := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))).mp hpq
      exact (Finset.ne_of_mem_erase hq) hqp.symm
    simp only [oddSqfree, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hrad_pos, hrad_le⟩, hrad_odd, hrad_sq⟩
  rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
  unfold G_selberg
  refine Finset.sum_le_sum fun d hd => ?_
  simp only [oddSqfree, Finset.mem_filter, Finset.mem_Icc] at hd
  have hd_pos : 0 < d := hd.1.1
  -- For fixed odd squarefree d, show ∑_{a,b ∈ S, rad(ab)=d} 1/(ab) ≤ g2 d
  let M := y + 1
  let E : Finset (ℕ × ℕ) := (Finset.range M ×ˢ Finset.range M).filter fun ef => 1 ≤ ef.1 + ef.2
  let T := d.primeFactors.pi fun _ => E
  let φ : ℕ × ℕ → ∀ p, p ∈ d.primeFactors → ℕ × ℕ :=
    fun ab p _ => (ab.1.factorization p, ab.2.factorization p)
  have hfiber_le : ∑ ab ∈ (S ×ˢ S).filter (fun ab => rad (ab.1 * ab.2) = d), ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹ ≤
      ∏ p ∈ d.primeFactors, ∑ ef ∈ E, ((p : ℝ) ^ (ef.1 + ef.2))⁻¹ := by
    rw [Finset.prod_sum]
    have hmap : ∀ ab ∈ (S ×ˢ S).filter (fun ab => rad (ab.1 * ab.2) = d), φ ab ∈ T := by
      intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product, S, Finset.mem_Icc] at hab
      rw [Finset.mem_pi]
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have ha_pos : 0 < a := by omega
      have hb_pos : 0 < b := by omega
      have hab_pos : 0 < a * b := Nat.mul_pos ha_pos hb_pos
      have hpf_eq : (a * b).primeFactors = d.primeFactors := by
        rw [← hab.2]
        ext q
        simp only [rad, Nat.mem_primeFactors, ne_eq, hab_pos.ne', not_false_eq_true, and_true]
        have hrad_ne : (∏ r ∈ (a * b).primeFactors, r) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero
        simp only [hrad_ne, not_false_eq_true, and_true]
        refine ⟨fun ⟨hq, hdvd⟩ => ⟨hq, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hab_pos.ne'⟩)⟩,
          fun ⟨hq, hdvd⟩ => ?_⟩
        obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
        rw [(Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr)).mp hqr]
        exact ⟨Nat.prime_of_mem_primeFactors hr, Nat.dvd_of_mem_primeFactors hr⟩
      have hp_in_ab : p ∈ (a * b).primeFactors := hpf_eq.symm ▸ hp
      have hfac_pos : 1 ≤ (a * b).factorization p := by
        have := Nat.Prime.factorization_pos_of_dvd hp_prime hab_pos.ne' (Nat.dvd_of_mem_primeFactors hp_in_ab)
        omega
      have hfac_add : (a * b).factorization p = a.factorization p + b.factorization p := by
        rw [Nat.factorization_mul ha_pos.ne' hb_pos.ne', Finsupp.coe_add, Pi.add_apply]
      have ha_lt : a.factorization p < M := by
        have h1 : a.factorization p < a := Nat.factorization_lt p ha_pos.ne'
        have h2 : a ≤ y := hab.1.1.1.2.trans (Nat.sqrt_le_self y)
        omega
      have hb_lt : b.factorization p < M := by
        have h1 : b.factorization p < b := Nat.factorization_lt p hb_pos.ne'
        have h2 : b ≤ y := hab.1.2.1.2.trans (Nat.sqrt_le_self y)
        omega
      simp only [E, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨ha_lt, hb_lt⟩, by omega⟩
    have hinj : Set.InjOn φ ↑((S ×ˢ S).filter (fun ab => rad (ab.1 * ab.2) = d)) := by
      intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, S, Finset.mem_Icc] at h₁ h₂
      have ha₁ : a₁ ≠ 0 := by omega
      have hb₁ : b₁ ≠ 0 := by omega
      have ha₂ : a₂ ≠ 0 := by omega
      have hb₂ : b₂ ≠ 0 := by omega
      have hsub : ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → rad (a * b) = d →
          a.primeFactors ⊆ d.primeFactors ∧ b.primeFactors ⊆ d.primeFactors := by
        intro a b ha hb hrad
        have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
        have hpf : (a * b).primeFactors = d.primeFactors := by
          rw [← hrad]
          ext q
          have hrad_ne : (∏ r ∈ (a * b).primeFactors, r) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero
          simp only [rad, Nat.mem_primeFactors, ne_eq, hab0, hrad_ne, not_false_eq_true, and_true]
          refine ⟨fun ⟨hq, hdvd⟩ => ⟨hq, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hab0⟩)⟩,
            fun ⟨hq, hdvd⟩ => ?_⟩
          obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
          rw [(Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr)).mp hqr]
          exact ⟨Nat.prime_of_mem_primeFactors hr, Nat.dvd_of_mem_primeFactors hr⟩
        rw [Nat.primeFactors_mul ha hb] at hpf
        exact ⟨hpf ▸ Finset.subset_union_left, hpf ▸ Finset.subset_union_right⟩
      have hsub1 := hsub a₁ b₁ ha₁ hb₁ h₁.2
      have hsub2 := hsub a₂ b₂ ha₂ hb₂ h₂.2
      have hfeq : ∀ p, a₁.factorization p = a₂.factorization p ∧ b₁.factorization p = b₂.factorization p := by
        intro p
        by_cases hp : p ∈ d.primeFactors
        · have := congr_fun (congr_fun heq p) hp
          simp only [φ, Prod.mk.injEq] at this
          exact this
        · have ha10 : a₁.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp fun h => hp (hsub1.1 (Nat.support_factorization a₁ ▸ h))
          have ha20 : a₂.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp fun h => hp (hsub2.1 (Nat.support_factorization a₂ ▸ h))
          have hb10 : b₁.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp fun h => hp (hsub1.2 (Nat.support_factorization b₁ ▸ h))
          have hb20 : b₂.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp fun h => hp (hsub2.2 (Nat.support_factorization b₂ ▸ h))
          exact ⟨ha10.trans ha20.symm, hb10.trans hb20.symm⟩
      ext
      · exact Nat.eq_of_factorization_eq ha₁ ha₂ fun p => (hfeq p).1
      · exact Nat.eq_of_factorization_eq hb₁ hb₂ fun p => (hfeq p).2
    have hval : ∀ ab ∈ (S ×ˢ S).filter (fun ab => rad (ab.1 * ab.2) = d),
        ∏ p ∈ d.primeFactors.attach, ((p.1 : ℝ) ^ ((φ ab p.1 p.2).1 + (φ ab p.1 p.2).2))⁻¹ =
        ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹ := by
      intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product, S, Finset.mem_Icc] at hab
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
      have hpf : (a * b).primeFactors = d.primeFactors := by
        rw [← hab.2]
        ext q
        have hrad_ne : (∏ r ∈ (a * b).primeFactors, r) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero
        simp only [rad, Nat.mem_primeFactors, ne_eq, hab0, hrad_ne, not_false_eq_true, and_true]
        refine ⟨fun ⟨hq, hdvd⟩ => ⟨hq, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hdvd, hab0⟩)⟩,
          fun ⟨hq, hdvd⟩ => ?_⟩
        obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
        rw [(Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hr)).mp hqr]
        exact ⟨Nat.prime_of_mem_primeFactors hr, Nat.dvd_of_mem_primeFactors hr⟩
      rw [Finset.prod_inv_distrib]
      congr 1
      have hprod_nat : ∏ p ∈ d.primeFactors.attach, p.1 ^ (a.factorization p.1 + b.factorization p.1) = a * b := by
        rw [Finset.prod_attach d.primeFactors (fun p => p ^ (a.factorization p + b.factorization p))]
        rw [← hpf]
        have h1 : ∀ p ∈ (a * b).primeFactors,
            p ^ (a.factorization p + b.factorization p) = p ^ ((a * b).factorization p) := fun p _ => by
          rw [Nat.factorization_mul ha0 hb0, Finsupp.coe_add, Pi.add_apply]
        rw [Finset.prod_congr rfl h1, ← Nat.support_factorization (a * b)]
        exact Nat.prod_factorization_pow_eq_self hab0
      simpa [φ] using congr_arg (Nat.cast : ℕ → ℝ) hprod_nat
    calc ∑ ab ∈ (S ×ˢ S).filter (fun ab => rad (ab.1 * ab.2) = d), ((ab.1 * ab.2 : ℕ) : ℝ)⁻¹
        = ∑ ab ∈ (S ×ˢ S).filter (fun ab => rad (ab.1 * ab.2) = d),
            ∏ p ∈ d.primeFactors.attach, ((p.1 : ℝ) ^ ((φ ab p.1 p.2).1 + (φ ab p.1 p.2).2))⁻¹ :=
          Finset.sum_congr rfl fun ab hab => (hval ab hab).symm
      _ = ∑ g ∈ ((S ×ˢ S).filter (fun ab => rad (ab.1 * ab.2) = d)).image φ,
            ∏ p ∈ d.primeFactors.attach, ((p.1 : ℝ) ^ ((g p.1 p.2).1 + (g p.1 p.2).2))⁻¹ :=
          (Finset.sum_image (f := fun g => ∏ p ∈ d.primeFactors.attach,
            ((p.1 : ℝ) ^ ((g p.1 p.2).1 + (g p.1 p.2).2))⁻¹) (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ g ∈ T, ∏ p ∈ d.primeFactors.attach, ((p.1 : ℝ) ^ ((g p.1 p.2).1 + (g p.1 p.2).2))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  refine hfiber_le.trans ?_
  unfold g2
  refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hp_ge3 : 3 ≤ p := by
    have h2 : p ≠ 2 := fun h => by
      subst h; exact Nat.not_even_iff_odd.mpr hd.2.1 (even_iff_two_dvd.mpr hp_dvd)
    have := hp_prime.two_le; omega
  have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge3
  have hE_eq : E = (Finset.range M ×ˢ Finset.range M).erase (0, 0) := by
    ext ⟨e, f⟩
    simp only [E, Finset.mem_filter, Finset.mem_erase, Finset.mem_product, Finset.mem_range,
      ne_eq, Prod.mk.injEq]
    omega
  have h00_mem : (0, 0) ∈ Finset.range M ×ˢ Finset.range M := by
    simp [M]
  have hsum_eq : ∑ ef ∈ E, ((p : ℝ) ^ (ef.1 + ef.2))⁻¹ =
      (∑ e ∈ Finset.range M, ((p : ℝ)⁻¹) ^ e) ^ 2 - 1 := by
    rw [hE_eq, Finset.sum_erase_eq_sub h00_mem]
    simp only [add_zero, pow_zero, inv_one, sub_left_inj]
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨e, f⟩ _ => by rw [pow_add, mul_inv, inv_pow, inv_pow]
  have hgeom : ∑ e ∈ Finset.range M, ((p : ℝ)⁻¹) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rw [geom_sum_eq h1.ne]
    have hden_neg : (p : ℝ)⁻¹ - 1 < 0 := by linarith
    have hnum_le : ((p : ℝ)⁻¹) ^ M - 1 ≥ -1 := by linarith [pow_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)) M]
    rw [div_le_iff_of_neg hden_neg]
    have : (p : ℝ) / ((p : ℝ) - 1) * ((p : ℝ)⁻¹ - 1) = -1 := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  rw [hsum_eq]
  have hpos_sum : 0 ≤ ∑ e ∈ Finset.range M, ((p : ℝ)⁻¹) ^ e :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc (∑ e ∈ Finset.range M, ((p : ℝ)⁻¹) ^ e) ^ 2 - 1
      ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 := by nlinarith
    _ ≤ 2 / ((p : ℝ) - 2) := by
        have h1 : 0 < (p : ℝ) - 1 := by linarith
        have h2 : 0 < (p : ℝ) - 2 := by linarith
        rw [div_pow, sub_le_iff_le_add]
        rw [div_le_iff₀ (sq_pos_of_pos h1)]
        have h3 : (2 / ((p : ℝ) - 2) + 1) * ((p : ℝ) - 1) ^ 2 - (p : ℝ) ^ 2 =
            (p : ℝ) / ((p : ℝ) - 2) := by field_simp [h2.ne']; ring
        have h4 : 0 < (p : ℝ) / ((p : ℝ) - 2) := div_pos (by linarith) h2
        linarith

lemma sum_odd_inv_ge (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * Real.log (m : ℝ) ≤ ∑ a ∈ (Finset.Icc 1 m).filter Odd, (a : ℝ)⁻¹ := by
  have hfull : Real.log (m : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ := by
    have h1 : ∀ k : ℕ, 1 ≤ k → Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← Real.log_div (by positivity) hk_pos.ne']
      calc Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ))
          ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = (k : ℝ)⁻¹ := by push_cast; field_simp [hk_pos.ne']; ring
    have hstrong : ∀ n : ℕ, Real.log ((n + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hsum : ∑ k ∈ Finset.Icc 1 (n + 1), (k : ℝ)⁻¹ =
            (∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹) + ((n + 1 : ℕ) : ℝ)⁻¹ := by
          rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by ext x; simp; omega,
            Finset.sum_insert (by simp), add_comm]
        rw [hsum]
        have := h1 (n + 1) (by omega)
        linarith
    exact (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by norm_cast; omega)).trans (hstrong m)
  -- Wait: hfull above gives log(n+1) ≤ ∑_{k=1}^n 1/k, which is even stronger!
  -- Now compare ∑_{k=1}^m 1/k with 2 * ∑_{a ≤ m, a odd} 1/a:
  -- For each k ∈ [1, m], if k is odd then k = a; if k is even then k = 2j ≥ 2, and k - 1 is odd with 1/k ≤ 1/(k-1)!
  have h2 : ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ ≤ 2 * ∑ a ∈ (Finset.Icc 1 m).filter Odd, (a : ℝ)⁻¹ := by
    have hsplit : ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ =
        (∑ k ∈ (Finset.Icc 1 m).filter Odd, (k : ℝ)⁻¹) + (∑ k ∈ (Finset.Icc 1 m).filter (fun k => ¬ Odd k), (k : ℝ)⁻¹) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) Odd (fun k => (k : ℝ)⁻¹)).symm
    rw [hsplit, two_mul]
    refine add_le_add le_rfl ?_
    -- Map even k ∈ [1, m] to odd k - 1 ∈ [1, m]
    have hmap : ∀ k ∈ (Finset.Icc 1 m).filter (fun k => ¬ Odd k), k - 1 ∈ (Finset.Icc 1 m).filter Odd := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hev : Even k := Nat.not_odd_iff_even.mp hk.2
      obtain ⟨j, hj⟩ := hev
      have hj1 : 1 ≤ j := by omega
      exact ⟨⟨by omega, by omega⟩, ⟨j - 1, by omega⟩⟩
    have hinj : Set.InjOn (fun k : ℕ => k - 1) ↑((Finset.Icc 1 m).filter (fun k => ¬ Odd k)) := by
      intro k₁ h₁ k₂ h₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂
      have he1 : Even k₁ := Nat.not_odd_iff_even.mp h₁.2
      have he2 : Even k₂ := Nat.not_odd_iff_even.mp h₂.2
      obtain ⟨j₁, hj₁⟩ := he1
      obtain ⟨j₂, hj₂⟩ := he2
      omega
    calc ∑ k ∈ (Finset.Icc 1 m).filter (fun k => ¬ Odd k), (k : ℝ)⁻¹
        ≤ ∑ k ∈ (Finset.Icc 1 m).filter (fun k => ¬ Odd k), ((k - 1 : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk
          have hev : Even k := Nat.not_odd_iff_even.mp hk.2
          obtain ⟨j, hj⟩ := hev
          have hk2 : 2 ≤ k := by omega
          exact inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : k - 1 ≤ k))
      _ = ∑ a ∈ ((Finset.Icc 1 m).filter (fun k => ¬ Odd k)).image (fun k : ℕ => k - 1), (a : ℝ)⁻¹ :=
          (Finset.sum_image (f := fun a : ℕ => (a : ℝ)⁻¹) (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ a ∈ (Finset.Icc 1 m).filter Odd, (a : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            (fun _ _ _ => by positivity)
  linarith

-- Main Selberg sieve upper bound on twinCount N
set_option maxHeartbeats 800000 in
lemma twinCount_selberg_le (N y : ℕ) (hy : 1 ≤ y) :
    (twinCount N : ℝ) ≤ (y : ℝ) + (N : ℝ) / G_selberg y + (y : ℝ) ^ 4 := by
  let D := oddSqfree y
  have h1_mem : 1 ∈ D := by
    simp [D, oddSqfree, hy]
  have hG_pos : 0 < G_selberg y := by
    unfold G_selberg
    have h1 : 0 < g2 1 := g2_pos odd_one
    have h2 : g2 1 ≤ ∑ d ∈ D, g2 d :=
      Finset.single_le_sum (fun d hd => (g2_pos (Finset.mem_filter.mp hd).2.1).le) h1_mem
    linarith
  -- Define Selberg optimal weights λ(d) for d ∈ D
  let lam : ℕ → ℝ := fun d =>
    if d ∈ D then
      ((μ d : ℤ) : ℝ) / nu2 d * (1 / G_selberg y) *
        ∑ l ∈ D.filter (fun l => d ∣ l), g2 l
    else 0
  have hlam1 : lam 1 = 1 := by
    simp only [lam, if_pos h1_mem, ArithmeticFunction.moebius_apply_one, Int.cast_one]
    have hnu1 : nu2 1 = 1 := by simp [nu2]
    have hfilt : D.filter (fun l => 1 ∣ l) = D := by
      ext l; simp
    rw [hnu1, hfilt]
    dsimp only [D]
    unfold G_selberg
    have hG_ne : (∑ d ∈ oddSqfree y, g2 d) ≠ 0 := hG_pos.ne'
    field_simp [hG_ne]
  have hlam_abs : ∀ d ∈ D, |lam d| ≤ 1 := by
    intro d hd
    have hd_props := (Finset.mem_filter.mp hd)
    have hd_odd : Odd d := hd_props.2.1
    have hd_sq : Squarefree d := hd_props.2.2
    have hd_le : d ≤ y := (Finset.mem_Icc.mp hd_props.1).2
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd_props.1).1
    have hmu_abs : |((μ d : ℤ) : ℝ)| ≤ 1 := by
      have : μ d = 1 ∨ μ d = -1 ∨ μ d = 0 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sq]
        rcases Nat.even_or_odd (ArithmeticFunction.cardFactors d) with ⟨k, hk⟩ | ⟨k, hk⟩
        · left; rw [hk, ← two_mul, pow_mul]; norm_num
        · right; left; rw [hk, pow_add, pow_mul]; norm_num
      rcases this with h | h | h <;> simp [h]
    have hsum_le : (g2 d / nu2 d) * ∑ k ∈ (oddSqfree (y / d)).filter (fun k => Nat.Coprime k d), g2 k ≤
        G_selberg y := by
      rw [g2_div_nu2_eq_sum_g2 hd_sq hd_odd, Finset.sum_mul_sum, ← Finset.sum_product']
      let K := (oddSqfree (y / d)).filter (fun k => Nat.Coprime k d)
      have hmap : ∀ mk ∈ d.divisors ×ˢ K, mk.1 * mk.2 ∈ D := by
        intro ⟨m, k⟩ hmk
        simp only [Finset.mem_product, Nat.mem_divisors, K, Finset.mem_filter, oddSqfree,
          Finset.mem_Icc] at hmk
        have hm_pos : 0 < m := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_sq.ne_zero hmk.1.1)
        have hm_le : m ≤ d := Nat.le_of_dvd hd_pos hmk.1.1
        have hmk_le : m * k ≤ y :=
          (Nat.mul_le_mul hm_le hmk.2.1.1.2).trans (Nat.mul_div_le y d)
        have hm_odd : Odd m := Odd.of_dvd_nat hd_odd hmk.1.1
        have hm_sq : Squarefree m := hd_sq.squarefree_of_dvd hmk.1.1
        have hcop_mk : Nat.Coprime m k := (hmk.2.2.coprime_dvd_right hmk.1.1).symm
        simp only [D, oddSqfree, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos hm_pos hmk.2.1.1.1, hmk_le⟩, hm_odd.mul hmk.2.1.2.1,
          (Nat.squarefree_mul hcop_mk).mpr ⟨hm_sq, hmk.2.1.2.2⟩⟩
      have hinj : Set.InjOn (fun mk : ℕ × ℕ => mk.1 * mk.2) ↑(d.divisors ×ˢ K) := by
        intro ⟨m₁, k₁⟩ h₁ ⟨m₂, k₂⟩ h₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, K, Finset.mem_filter,
          oddSqfree, Finset.mem_Icc] at h₁ h₂
        have hm1 : m₁ = Nat.gcd (m₁ * k₁) d := by
          rw [Nat.Coprime.gcd_mul_right_cancel m₁ h₁.2.2, Nat.gcd_eq_left h₁.1.1]
        have hm2 : m₂ = Nat.gcd (m₂ * k₂) d := by
          rw [Nat.Coprime.gcd_mul_right_cancel m₂ h₂.2.2, Nat.gcd_eq_left h₂.1.1]
        have hmeq : m₁ = m₂ := by rw [hm1, hm2, heq]
        have hm1_pos : 0 < m₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd_sq.ne_zero h₁.1.1)
        have hkeq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left hm1_pos (hmeq ▸ heq)
        exact Prod.ext hmeq hkeq
      calc ∑ mk ∈ d.divisors ×ˢ K, g2 mk.1 * g2 mk.2
          = ∑ mk ∈ d.divisors ×ˢ K, g2 (mk.1 * mk.2) := by
            refine Finset.sum_congr rfl fun ⟨m, k⟩ hmk => ?_
            simp only [Finset.mem_product, Nat.mem_divisors, K, Finset.mem_filter, oddSqfree,
              Finset.mem_Icc] at hmk
            have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hd_sq.ne_zero hmk.1.1
            have hk0 : k ≠ 0 := by omega
            exact (g2_mul_coprime hm0 hk0 (hmk.2.2.coprime_dvd_right hmk.1.1).symm).symm
        _ = ∑ r ∈ (d.divisors ×ˢ K).image (fun mk => mk.1 * mk.2), g2 r :=
            (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ r ∈ D, g2 r :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
              (fun r hr _ => (g2_pos (Finset.mem_filter.mp hr).2.1).le)
    have hfilt_eq : ∑ l ∈ D.filter (fun l => d ∣ l), g2 l =
        g2 d * ∑ k ∈ (oddSqfree (y / d)).filter (fun k => Nat.Coprime k d), g2 k := by
      rw [Finset.mul_sum]
      refine (Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_).symm
      · intro k hk
        simp only [Finset.mem_filter, oddSqfree, Finset.mem_Icc, D] at hk ⊢
        refine ⟨⟨⟨Nat.mul_pos hd_pos hk.1.1.1, (Nat.mul_le_mul_left d hk.1.1.2).trans (Nat.mul_div_le y d)⟩,
          hd_odd.mul hk.1.2.1, (Nat.squarefree_mul hk.2.symm).mpr ⟨hd_sq, hk.1.2.2⟩⟩, dvd_mul_right d k⟩
      · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos heq
      · intro l hl
        simp only [Finset.mem_filter, D, oddSqfree, Finset.mem_Icc] at hl
        refine ⟨l / d, ?_, Nat.mul_div_cancel' hl.2⟩
        have hld : d * (l / d) = l := Nat.mul_div_cancel' hl.2
        have hkd_pos : 0 < l / d := Nat.div_pos (Nat.le_of_dvd hl.1.1.1 hl.2) hd_pos
        have hkd_le : l / d ≤ y / d := Nat.div_le_div_right hl.1.1.2
        have hkd_odd : Odd (l / d) := (Nat.odd_mul.mp (hld.symm ▸ hl.1.2.1)).2
        have hkd_sq : Squarefree (l / d) := hl.1.2.2.squarefree_of_dvd ⟨d, by rw [mul_comm, hld]⟩
        have hkd_cop : Nat.Coprime (l / d) d :=
          ((Nat.squarefree_mul_iff.mp (hld.symm ▸ hl.1.2.2)).1).symm
        simp only [Finset.mem_filter, oddSqfree, Finset.mem_Icc]
        exact ⟨⟨⟨hkd_pos, hkd_le⟩, hkd_odd, hkd_sq⟩, hkd_cop⟩
      · intro k hk
        simp only [Finset.mem_filter, oddSqfree, Finset.mem_Icc] at hk
        exact (g2_mul_coprime hd_sq.ne_zero (by omega) hk.2.symm).symm
    have hlam_eq : lam d = ((μ d : ℤ) : ℝ) *
        ((g2 d / nu2 d * ∑ k ∈ (oddSqfree (y / d)).filter (fun k => Nat.Coprime k d), g2 k) / G_selberg y) := by
      simp only [lam, if_pos hd, hfilt_eq]; ring
    rw [hlam_eq, abs_mul]
    have hnonneg : 0 ≤ (g2 d / nu2 d * ∑ k ∈ (oddSqfree (y / d)).filter (fun k => Nat.Coprime k d), g2 k) / G_selberg y := by
      have h1 : 0 ≤ g2 d := (g2_pos hd_odd).le
      have h2 : 0 ≤ nu2 d := (nu2_pos hd_sq.ne_zero).le
      have h3 : 0 ≤ ∑ k ∈ (oddSqfree (y / d)).filter (fun k => Nat.Coprime k d), g2 k :=
        Finset.sum_nonneg fun k hk => (g2_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.1).le
      positivity
    rw [abs_of_nonneg hnonneg]
    calc |((μ d : ℤ) : ℝ)| *
            ((g2 d / nu2 d * ∑ k ∈ (oddSqfree (y / d)).filter (fun k => Nat.Coprime k d), g2 k) / G_selberg y)
        ≤ 1 * 1 := mul_le_mul hmu_abs ((div_le_one hG_pos).mpr hsum_le) hnonneg zero_le_one
      _ = 1 := one_mul 1
  -- Bound twinCount N: split into n ≤ y and n > y
  have htwin_split : (twinCount N : ℝ) ≤ (y : ℝ) +
      ∑ n ∈ Finset.Icc 1 N, (∑ d ∈ D.filter (fun d => d ∣ n * (n + 2)), lam d) ^ 2 := by
    have hcard_le : twinCount N ≤ y + ((Finset.Icc 1 N).filter fun n => y < n ∧ n.Prime ∧ (n + 2).Prime).card := by
      unfold twinCount
      have hsub : ((Finset.Icc 1 N).filter fun n => n.Prime ∧ (n + 2).Prime) ⊆
          (Finset.Icc 1 y) ∪ ((Finset.Icc 1 N).filter fun n => y < n ∧ n.Prime ∧ (n + 2).Prime) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hn ⊢
        by_cases hny : n ≤ y
        · left; exact ⟨hn.1.1, hny⟩
        · right; exact ⟨hn.1, by omega, hn.2⟩
      calc ((Finset.Icc 1 N).filter fun n => n.Prime ∧ (n + 2).Prime).card
          ≤ (Finset.Icc 1 y).card + ((Finset.Icc 1 N).filter fun n => y < n ∧ n.Prime ∧ (n + 2).Prime).card :=
            (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ = y + _ := by simp
    have hbig_le : (((Finset.Icc 1 N).filter fun n => y < n ∧ n.Prime ∧ (n + 2).Prime).card : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 N, (∑ d ∈ D.filter (fun d => d ∣ n * (n + 2)), lam d) ^ 2 := by
      rw [← Finset.sum_boole]
      refine Finset.sum_le_sum fun n hn => ?_
      split_ifs with h
      · have hfilt1 : D.filter (fun d => d ∣ n * (n + 2)) = {1} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_singleton, D, oddSqfree, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨⟨hd1, hdy⟩, _, _⟩, hdvd⟩
            by_contra hdne1
            obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hdne1
            have hpy : p ≤ y := (Nat.le_of_dvd (by omega) hp_dvd).trans hdy
            have hp_mul : p ∣ n * (n + 2) := hp_dvd.trans hdvd
            rcases hp_prime.dvd_mul.mp hp_mul with hpn | hpn2
            · have := (Nat.prime_dvd_prime_iff_eq hp_prime h.2.1).mp hpn; omega
            · have := (Nat.prime_dvd_prime_iff_eq hp_prime h.2.2).mp hpn2; omega
          · rintro rfl; exact ⟨⟨⟨le_rfl, hy⟩, odd_one, squarefree_one⟩, one_dvd _⟩
        rw [hfilt1, Finset.sum_singleton, hlam1, one_pow]
      · exact sq_nonneg _
    calc (twinCount N : ℝ)
        ≤ (y : ℝ) + (((Finset.Icc 1 N).filter fun n => y < n ∧ n.Prime ∧ (n + 2).Prime).card : ℝ) := by
          exact_mod_cast hcard_le
      _ ≤ (y : ℝ) + ∑ n ∈ Finset.Icc 1 N, (∑ d ∈ D.filter (fun d => d ∣ n * (n + 2)), lam d) ^ 2 := by
          gcongr
  -- Expand ∑_{n ∈ Finset.Icc 1 N} (∑_{d ∈ D, d | n(n+2)} lam d)^2
  have hexpand : ∑ n ∈ Finset.Icc 1 N, (∑ d ∈ D.filter (fun d => d ∣ n * (n + 2)), lam d) ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((Finset.Icc 1 N).filter fun n => Nat.lcm d₁ d₂ ∣ n * (n + 2)).card : ℝ) := by
    have h1 : ∀ n ∈ Finset.Icc 1 N, (∑ d ∈ D.filter (fun d => d ∣ n * (n + 2)), lam d) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, if Nat.lcm d₁ d₂ ∣ n * (n + 2) then lam d₁ * lam d₂ else 0 := by
      intro n _
      rw [sq, Finset.sum_mul_sum]
      simp_rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      split_ifs with h1
      · refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : d₂ ∣ n * (n + 2)
        · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_neg h2, if_neg (fun h => h2 ((Nat.dvd_lcm_right d₁ d₂).trans h))]
      · symm
        refine Finset.sum_eq_zero fun d₂ _ => ?_
        rw [if_neg (fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h))]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Evaluate the main quadratic form: ∑_{d₁, d₂ ∈ D} lam d₁ * lam d₂ * nu2 (lcm d₁ d₂) = 1 / G_selberg y
  have hmain_quad : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * nu2 (Nat.lcm d₁ d₂) = 1 / G_selberg y := by
    have hdiag : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * nu2 (Nat.lcm d₁ d₂) =
        ∑ l ∈ D, (g2 l)⁻¹ * (∑ d ∈ D.filter (fun d => l ∣ d), nu2 d * lam d) ^ 2 := by
      have h1 : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
          lam d₁ * lam d₂ * nu2 (Nat.lcm d₁ d₂) =
          ∑ l ∈ D, if l ∣ Nat.gcd d₁ d₂ then (g2 l)⁻¹ * (nu2 d₁ * lam d₁) * (nu2 d₂ * lam d₂) else 0 := by
        intro d₁ hd₁ d₂ hd₂
        have hsq1 := (Finset.mem_filter.mp hd₁).2.2
        have hsq2 := (Finset.mem_filter.mp hd₂).2.2
        have hodd1 := (Finset.mem_filter.mp hd₁).2.1
        have hg_sq : Squarefree (Nat.gcd d₁ d₂) := hsq1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
        have hg_odd : Odd (Nat.gcd d₁ d₂) := Odd.of_dvd_nat hodd1 (Nat.gcd_dvd_left d₁ d₂)
        rw [nu2_lcm hsq1 hsq2, div_eq_mul_inv, inv_nu2_eq_sum_inv_g2 hg_sq hg_odd]
        have hdiv_eq : (Nat.gcd d₁ d₂).divisors = D.filter (fun l => l ∣ Nat.gcd d₁ d₂) := by
          ext l
          simp only [Nat.mem_divisors, Finset.mem_filter, D, oddSqfree, Finset.mem_Icc]
          have hg0 : Nat.gcd d₁ d₂ ≠ 0 := hg_sq.ne_zero
          have hd1_le : d₁ ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
          have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
          constructor
          · rintro ⟨hl, _⟩
            have hl1 : l ∣ d₁ := hl.trans (Nat.gcd_dvd_left d₁ d₂)
            exact ⟨⟨⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hg0 hl),
              (Nat.le_of_dvd hd1_pos hl1).trans hd1_le⟩,
              Odd.of_dvd_nat hodd1 hl1, hsq1.squarefree_of_dvd hl1⟩, hl⟩
          · rintro ⟨_, hl⟩; exact ⟨hl, hg0⟩
        rw [hdiv_eq, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring
      calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * nu2 (Nat.lcm d₁ d₂)
          = ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ l ∈ D,
              if l ∣ Nat.gcd d₁ d₂ then (g2 l)⁻¹ * (nu2 d₁ * lam d₁) * (nu2 d₂ * lam d₂) else 0 :=
            Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => h1 d₁ hd₁ d₂ hd₂
        _ = ∑ l ∈ D, ∑ d₁ ∈ D, ∑ d₂ ∈ D,
              if l ∣ Nat.gcd d₁ d₂ then (g2 l)⁻¹ * (nu2 d₁ * lam d₁) * (nu2 d₂ * lam d₂) else 0 :=
            (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
        _ = ∑ l ∈ D, (g2 l)⁻¹ * (∑ d ∈ D.filter (fun d => l ∣ d), nu2 d * lam d) ^ 2 := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            simp_rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            by_cases h1 : l ∣ d₁
            · simp only [if_pos h1]
              refine Finset.sum_congr rfl fun d₂ _ => ?_
              by_cases h2 : l ∣ d₂
              · rw [if_pos (Nat.dvd_gcd h1 h2), if_pos h2]; ring
              · rw [if_neg (fun h => h2 (h.trans (Nat.gcd_dvd_right d₁ d₂))), if_neg h2, mul_zero]
            · simp only [if_neg h1]
              refine Finset.sum_eq_zero fun d₂ _ => ?_
              rw [if_neg (fun h => h1 (h.trans (Nat.gcd_dvd_left d₁ d₂)))]
    rw [hdiag]
    -- Compute inner sum ∑_{d ∈ D, l | d} nu2 d * lam d = μ(l) * g2(l) / G_selberg y
    have hinner : ∀ l ∈ D, ∑ d ∈ D.filter (fun d => l ∣ d), nu2 d * lam d =
        ((μ l : ℤ) : ℝ) * g2 l / G_selberg y := by
      intro l hl
      have hl_sq : Squarefree l := (Finset.mem_filter.mp hl).2.2
      have h1 : ∑ d ∈ D.filter (fun d => l ∣ d), nu2 d * lam d =
          (1 / G_selberg y) * ∑ d ∈ D.filter (fun d => l ∣ d),
            ((μ d : ℤ) : ℝ) * ∑ r ∈ D.filter (fun r => d ∣ r), g2 r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
        have hnu0 : nu2 d ≠ 0 := (nu2_pos (Finset.mem_filter.mp hdD).2.2.ne_zero).ne'
        simp only [lam, if_pos hdD]
        field_simp [hnu0]
      rw [h1]
      have hswap : ∑ d ∈ D.filter (fun d => l ∣ d), ((μ d : ℤ) : ℝ) * ∑ r ∈ D.filter (fun r => d ∣ r), g2 r =
          ∑ r ∈ D.filter (fun r => l ∣ r), g2 r *
            ∑ d ∈ D.filter (fun d => l ∣ d ∧ d ∣ r), ((μ d : ℤ) : ℝ) := by
        calc ∑ d ∈ D.filter (fun d => l ∣ d), ((μ d : ℤ) : ℝ) * ∑ r ∈ D.filter (fun r => d ∣ r), g2 r
            = ∑ d ∈ D, ∑ r ∈ D, if l ∣ d ∧ d ∣ r then ((μ d : ℤ) : ℝ) * g2 r else 0 := by
              simp_rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d _ => ?_
              by_cases hld : l ∣ d
              · simp only [if_pos hld]
                refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp_all
              · simp only [if_neg hld]; symm
                refine Finset.sum_eq_zero fun r _ => by simp [hld]
          _ = ∑ r ∈ D, ∑ d ∈ D, if l ∣ d ∧ d ∣ r then ((μ d : ℤ) : ℝ) * g2 r else 0 := Finset.sum_comm
          _ = ∑ r ∈ D.filter (fun r => l ∣ r), g2 r *
                ∑ d ∈ D.filter (fun d => l ∣ d ∧ d ∣ r), ((μ d : ℤ) : ℝ) := by
              simp_rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hlr : l ∣ r
              · simp only [if_pos hlr]
                refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
              · simp only [if_neg hlr]
                refine Finset.sum_eq_zero fun d _ => ?_
                split_ifs with h12
                · exact absurd (h12.1.trans h12.2) hlr
                · rfl
      rw [hswap]
      have hmoeb : ∀ r ∈ D.filter (fun r => l ∣ r),
          ∑ d ∈ D.filter (fun d => l ∣ d ∧ d ∣ r), ((μ d : ℤ) : ℝ) =
          if r = l then ((μ l : ℤ) : ℝ) else 0 := by
        intro r hr
        have hrD : r ∈ D := (Finset.mem_filter.mp hr).1
        have hlr : l ∣ r := (Finset.mem_filter.mp hr).2
        have hr_sq : Squarefree r := (Finset.mem_filter.mp hrD).2.2
        have hr_odd : Odd r := (Finset.mem_filter.mp hrD).2.1
        have hr_le : r ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrD).1).2
        have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrD).1).1
        let q := r / l
        have hlq : l * q = r := Nat.mul_div_cancel' hlr
        have hcop : Nat.Coprime l q := (Nat.squarefree_mul_iff.mp (hlq.symm ▸ hr_sq)).1
        have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hlq; omega
        have hbij : ∑ d ∈ D.filter (fun d => l ∣ d ∧ d ∣ r), ((μ d : ℤ) : ℝ) =
            ((μ l : ℤ) : ℝ) * ∑ k ∈ q.divisors, ((μ k : ℤ) : ℝ) := by
          rw [Finset.mul_sum]
          refine (Finset.sum_bij (fun k _ => l * k) ?_ ?_ ?_ ?_).symm
          · intro k hk
            rw [Nat.mem_divisors] at hk
            have hlk_dvd : l * k ∣ r := by rw [← hlq]; exact mul_dvd_mul_left l hk.1
            have hlk_pos : 0 < l * k := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hr_sq.ne_zero hlk_dvd)
            simp only [Finset.mem_filter, D, oddSqfree, Finset.mem_Icc]
            exact ⟨⟨⟨hlk_pos, (Nat.le_of_dvd hr_pos hlk_dvd).trans hr_le⟩,
              Odd.of_dvd_nat hr_odd hlk_dvd, hr_sq.squarefree_of_dvd hlk_dvd⟩, dvd_mul_right l k, hlk_dvd⟩
          · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl_sq.ne_zero) heq
          · intro d hd
            simp only [Finset.mem_filter] at hd
            refine ⟨d / l, ?_, Nat.mul_div_cancel' hd.2.1⟩
            rw [Nat.mem_divisors]
            refine ⟨?_, hq0⟩
            have h1 : l * (d / l) ∣ l * q := by rw [Nat.mul_div_cancel' hd.2.1, hlq]; exact hd.2.2
            exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hl_sq.ne_zero)).mp h1
          · intro k hk
            rw [Nat.mem_divisors] at hk
            have hcop_lk : Nat.Coprime l k := hcop.coprime_dvd_right hk.1
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_lk, Int.cast_mul]
        rw [hbij]
        have hsum_mu : ∑ k ∈ q.divisors, (μ k : ℤ) = if q = 1 then 1 else 0 := by
          have h := congr_arg (fun f : ArithmeticFunction ℤ => f q) ArithmeticFunction.moebius_mul_coe_zeta
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
          have h2 : ∑ x ∈ q.divisorsAntidiagonal, μ x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
              ∑ k ∈ q.divisors, (μ k : ℤ) := by
            rw [Nat.sum_divisorsAntidiagonal (f := fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hqk : q / k ≠ 0 := fun h0 => by
              have hmul := Nat.mul_div_cancel' (Nat.mem_divisors.mp hk).1
              rw [h0, mul_zero] at hmul
              exact (Nat.mem_divisors.mp hk).2 hmul.symm
            simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hqk]
          exact h2.symm.trans h
        have hsum_mu_r : ∑ k ∈ q.divisors, ((μ k : ℤ) : ℝ) = if q = 1 then 1 else 0 := by
          rw [← Int.cast_sum, hsum_mu]; split_ifs <;> simp
        rw [hsum_mu_r]
        have hq1_iff : q = 1 ↔ r = l := by
          constructor
          · intro h; rw [← hlq, h, mul_one]
          · intro h; rw [h] at hlq; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl_sq.ne_zero) (hlq.trans (mul_one l).symm)
        simp only [hq1_iff]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun r hr => by rw [hmoeb r hr]]
      have hl_in : l ∈ D.filter (fun r => l ∣ r) := Finset.mem_filter.mpr ⟨hl, dvd_refl l⟩
      rw [Finset.sum_eq_single l (fun r _ hne => by simp [hne]) (fun h => absurd hl_in h)]
      simp; ring
    rw [Finset.sum_congr rfl fun l hl => by rw [hinner l hl]]
    have hsq_mu : ∀ l ∈ D, (((μ l : ℤ) : ℝ) * g2 l / G_selberg y) ^ 2 = (g2 l) ^ 2 / (G_selberg y) ^ 2 := by
      intro l hl
      have hl_sq : Squarefree l := (Finset.mem_filter.mp hl).2.2
      have hmu_sq : ((μ l : ℤ) : ℝ) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hl_sq]
        rcases Nat.even_or_odd (ArithmeticFunction.cardFactors l) with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, ← two_mul, pow_mul]; norm_num
        · rw [hk, pow_add, pow_mul]; norm_num
      rw [div_pow, mul_pow, hmu_sq, one_mul]
    rw [Finset.sum_congr rfl fun l hl => by rw [hsq_mu l hl]]
    have hsimp : ∑ l ∈ D, (g2 l)⁻¹ * (g2 l ^ 2 / G_selberg y ^ 2) =
        (∑ l ∈ D, g2 l) / G_selberg y ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hg0 : g2 l ≠ 0 := (g2_pos (Finset.mem_filter.mp hl).2.1).ne'
      field_simp [hg0]
    rw [hsimp]
    change G_selberg y / G_selberg y ^ 2 = 1 / G_selberg y
    field_simp [hG_pos.ne']
  -- Bound error term
  have herr_le : |∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
      ((((Finset.Icc 1 N).filter fun n => Nat.lcm d₁ d₂ ∣ n * (n + 2)).card : ℝ) - (N : ℝ) * nu2 (Nat.lcm d₁ d₂))| ≤
      (y : ℝ) ^ 4 := by
    have hD_card : (D.card : ℝ) ≤ (y : ℝ) := by
      have : D.card ≤ (Finset.Icc 1 y).card := Finset.card_le_card (Finset.filter_subset _ _)
      simp only [Nat.card_Icc, add_tsub_cancel_right] at this
      exact_mod_cast this
    calc _ ≤ ∑ d₁ ∈ D, |∑ d₂ ∈ D, lam d₁ * lam d₂ *
              ((((Finset.Icc 1 N).filter fun n => Nat.lcm d₁ d₂ ∣ n * (n + 2)).card : ℝ) - (N : ℝ) * nu2 (Nat.lcm d₁ d₂))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, |lam d₁ * lam d₂ *
              ((((Finset.Icc 1 N).filter fun n => Nat.lcm d₁ d₂ ∣ n * (n + 2)).card : ℝ) - (N : ℝ) * nu2 (Nat.lcm d₁ d₂))| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, (y : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
            have h1 := hlam_abs d₁ hd₁
            have h2 := hlam_abs d₂ hd₂
            have hd1_sq := (Finset.mem_filter.mp hd₁).2.2
            have hd2_sq := (Finset.mem_filter.mp hd₂).2.2
            have hd1_odd := (Finset.mem_filter.mp hd₁).2.1
            have hd2_odd := (Finset.mem_filter.mp hd₂).2.1
            have hd1_le : d₁ ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
            have hd2_le : d₂ ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).2
            have hlcm_sq : Squarefree (Nat.lcm d₁ d₂) := by
              rw [Nat.squarefree_iff_prime_squarefree]
              intro p hp hdvd
              have hdiv_mul : p * p ∣ d₁ * d₂ := hdvd.trans (Nat.lcm_dvd_mul d₁ d₂)
              rcases hp.dvd_mul.mp ((dvd_mul_left p p).trans hdiv_mul) with h1 | h2
              · by_cases h2 : p ∣ d₂
                · have hcop1 : ¬ (p * p ∣ d₁) := fun h => hp.ne_one (Nat.isUnit_iff.mp (hd1_sq p h))
                  have hcop2 : ¬ (p * p ∣ d₂) := fun h => hp.ne_one (Nat.isUnit_iff.mp (hd2_sq p h))
                  have hfac : (Nat.lcm d₁ d₂).factorization p = max (d₁.factorization p) (d₂.factorization p) :=
                    Nat.factorization_lcm hd1_sq.ne_zero hd2_sq.ne_zero ▸ rfl
                  have hle1 : d₁.factorization p ≤ 1 := by
                    by_contra hgt; push Not at hgt
                    exact hcop1 ((sq p ▸ Nat.Prime.pow_dvd_iff_le_factorization hp hd1_sq.ne_zero).mpr hgt)
                  have hle2 : d₂.factorization p ≤ 1 := by
                    by_contra hgt; push Not at hgt
                    exact hcop2 ((sq p ▸ Nat.Prime.pow_dvd_iff_le_factorization hp hd2_sq.ne_zero).mpr hgt)
                  have hge2 : 2 ≤ (Nat.lcm d₁ d₂).factorization p :=
                    (sq p ▸ Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.lcm_ne_zero hd1_sq.ne_zero hd2_sq.ne_zero)).mp hdvd
                  omega
                · have hcop : Nat.Coprime (p * p) d₂ :=
                    (hp.coprime_iff_not_dvd.mpr h2).mul_left (hp.coprime_iff_not_dvd.mpr h2)
                  exact hp.ne_one (Nat.isUnit_iff.mp (hd1_sq p (hcop.dvd_of_dvd_mul_right hdiv_mul)))
              · by_cases h1 : p ∣ d₁
                · have hcop1 : ¬ (p * p ∣ d₁) := fun h => hp.ne_one (Nat.isUnit_iff.mp (hd1_sq p h))
                  have hcop2 : ¬ (p * p ∣ d₂) := fun h => hp.ne_one (Nat.isUnit_iff.mp (hd2_sq p h))
                  have hfac : (Nat.lcm d₁ d₂).factorization p = max (d₁.factorization p) (d₂.factorization p) :=
                    Nat.factorization_lcm hd1_sq.ne_zero hd2_sq.ne_zero ▸ rfl
                  have hle1 : d₁.factorization p ≤ 1 := by
                    by_contra hgt; push Not at hgt
                    exact hcop1 ((sq p ▸ Nat.Prime.pow_dvd_iff_le_factorization hp hd1_sq.ne_zero).mpr hgt)
                  have hle2 : d₂.factorization p ≤ 1 := by
                    by_contra hgt; push Not at hgt
                    exact hcop2 ((sq p ▸ Nat.Prime.pow_dvd_iff_le_factorization hp hd2_sq.ne_zero).mpr hgt)
                  have hge2 : 2 ≤ (Nat.lcm d₁ d₂).factorization p :=
                    (sq p ▸ Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.lcm_ne_zero hd1_sq.ne_zero hd2_sq.ne_zero)).mp hdvd
                  omega
                · have hcop : Nat.Coprime (p * p) d₁ :=
                    (hp.coprime_iff_not_dvd.mpr h1).mul_left (hp.coprime_iff_not_dvd.mpr h1)
                  exact hp.ne_one (Nat.isUnit_iff.mp (hd2_sq p (hcop.dvd_of_dvd_mul_left hdiv_mul)))
            have hlcm_odd : Odd (Nat.lcm d₁ d₂) :=
              Odd.of_dvd_nat (hd1_odd.mul hd2_odd) (Nat.lcm_dvd_mul d₁ d₂)
            have happrox := card_dvd_mul_add_two_approx N (Nat.lcm d₁ d₂) hlcm_sq hlcm_odd
            have hpow_le : (2 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card ≤ (y : ℝ) ^ 2 := by
              have hle_lcm : 2 ^ (Nat.lcm d₁ d₂).primeFactors.card ≤ Nat.lcm d₁ d₂ := by
                calc 2 ^ (Nat.lcm d₁ d₂).primeFactors.card
                    = ∏ _p ∈ (Nat.lcm d₁ d₂).primeFactors, 2 := by simp
                  _ ≤ ∏ p ∈ (Nat.lcm d₁ d₂).primeFactors, p :=
                      Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
                  _ = Nat.lcm d₁ d₂ := Nat.prod_primeFactors_of_squarefree hlcm_sq
              have hlcm_le : Nat.lcm d₁ d₂ ≤ y ^ 2 := by
                calc Nat.lcm d₁ d₂ ≤ d₁ * d₂ :=
                      Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hd1_sq.ne_zero)
                        (Nat.pos_of_ne_zero hd2_sq.ne_zero)) (Nat.lcm_dvd_mul d₁ d₂)
                  _ ≤ y * y := Nat.mul_le_mul hd1_le hd2_le
                  _ = y ^ 2 := (sq y).symm
              exact_mod_cast hle_lcm.trans hlcm_le
            rw [abs_mul, abs_mul]
            calc |lam d₁| * |lam d₂| *
                    |(((Finset.Icc 1 N).filter fun n => Nat.lcm d₁ d₂ ∣ n * (n + 2)).card : ℝ) - (N : ℝ) * nu2 (Nat.lcm d₁ d₂)|
                ≤ 1 * 1 * (y : ℝ) ^ 2 :=
                  mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
                    (happrox.trans hpow_le) (abs_nonneg _) (by norm_num)
              _ = (y : ℝ) ^ 2 := by ring
      _ = (D.card : ℝ) * ((D.card : ℝ) * (y : ℝ) ^ 2) := by simp [nsmul_eq_mul]
      _ ≤ (y : ℝ) * ((y : ℝ) * (y : ℝ) ^ 2) := by gcongr
      _ = (y : ℝ) ^ 4 := by ring
  -- Combine htwin_split, hexpand, hmain_quad, herr_le
  have hsum_eq : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((Finset.Icc 1 N).filter fun n => Nat.lcm d₁ d₂ ∣ n * (n + 2)).card : ℝ) =
      (N : ℝ) * (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * nu2 (Nat.lcm d₁ d₂)) +
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        ((((Finset.Icc 1 N).filter fun n => Nat.lcm d₁ d₂ ∣ n * (n + 2)).card : ℝ) - (N : ℝ) * nu2 (Nat.lcm d₁ d₂)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => by ring
  rw [hexpand, hsum_eq, hmain_quad] at htwin_split
  have herr_ub := (abs_le.mp herr_le).2
  linarith [show (N : ℝ) * (1 / G_selberg y) = (N : ℝ) / G_selberg y by ring]

lemma tendsto_twinCount_div :
    Tendsto (fun N : ℕ => (twinCount N : ℝ) / ((N : ℝ) / Real.log N)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(twinCount N : ℝ) / ((N : ℝ) / Real.log N)‖ ≤
      ((N : ℝ) ^ (1 / 5 : ℝ) + 1600 * (N : ℝ) / (Real.log N) ^ 2 + (N : ℝ) ^ (4 / 5 : ℝ)) /
        ((N : ℝ) / Real.log N) := by
    filter_upwards [eventually_ge_atTop (1048576 : ℕ)] with N hN
    have hN_real : (1048576 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    let y : ℕ := ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊
    have hy_le : (y : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
    have hN_15_ge : (10 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 5),
        ← Real.rpow_mul (by positivity)]
      norm_num at hN_real ⊢; linarith
    have hy_ge10 : 10 ≤ y := Nat.le_floor hN_15_ge
    have hsqy_ge3 : 3 ≤ Nat.sqrt y := by
      rw [Nat.le_sqrt]; omega
    have hG_lb : ((Real.log (N : ℝ)) / 40) ^ 2 ≤ G_selberg y := by
      have h1 : (1 / 2 : ℝ) * Real.log (Nat.sqrt y : ℝ) ≤
          ∑ a ∈ (Finset.Icc 1 (Nat.sqrt y)).filter Odd, (a : ℝ)⁻¹ := sum_odd_inv_ge (Nat.sqrt y) (by omega)
      have h2 := G_selberg_ge_sq_sum y
      have hsq_lb : (N : ℝ) ^ (1 / 10 : ℝ) / 2 ≤ (Nat.sqrt y : ℝ) := by
        have hsq_succ : (y : ℝ) < ((Nat.sqrt y + 1 : ℕ) : ℝ) ^ 2 := by
          rw [sq]; exact_mod_cast Nat.lt_succ_sqrt y
        have hy_lb : (N : ℝ) ^ (1 / 5 : ℝ) / 2 ≤ (y : ℝ) := by
          have := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 5 : ℝ))
          linarith
        have hsq_ge : (N : ℝ) ^ (1 / 5 : ℝ) / 2 < ((Nat.sqrt y : ℝ) + 1) ^ 2 := by
          exact_mod_cast lt_of_le_of_lt hy_lb hsq_succ
        have hsq3 : (3 : ℝ) ≤ (Nat.sqrt y : ℝ) := by exact_mod_cast hsqy_ge3
        have hsq_sq : (N : ℝ) ^ (1 / 5 : ℝ) / 4 ≤ (Nat.sqrt y : ℝ) ^ 2 := by nlinarith
        have hpow : ((N : ℝ) ^ (1 / 10 : ℝ) / 2) ^ 2 = (N : ℝ) ^ (1 / 5 : ℝ) / 4 := by
          rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rw [← hpow] at hsq_sq
        nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ N) (1 / 10 : ℝ)]
      have hlog_lb : Real.log (N : ℝ) / 20 ≤ Real.log (Nat.sqrt y : ℝ) := by
        have h10 : Real.log ((N : ℝ) ^ (1 / 10 : ℝ) / 2) ≤ Real.log (Nat.sqrt y : ℝ) :=
          Real.log_le_log (by positivity) hsq_lb
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by positivity)] at h10
        have h20 : 20 * Real.log 2 ≤ Real.log (N : ℝ) := by
          have hpow2 : Real.log ((2 : ℝ) ^ 20) = 20 * Real.log 2 := by rw [Real.log_pow]; norm_num
          rw [← hpow2]
          exact Real.log_le_log (by positivity) (by norm_num; linarith)
        linarith
      have hnn : 0 ≤ (1 / 2 : ℝ) * Real.log (Nat.sqrt y : ℝ) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.sqrt y)))
      calc (Real.log (N : ℝ) / 40) ^ 2
          ≤ ((1 / 2 : ℝ) * Real.log (Nat.sqrt y : ℝ)) ^ 2 := by nlinarith
        _ ≤ (∑ a ∈ (Finset.Icc 1 (Nat.sqrt y)).filter Odd, (a : ℝ)⁻¹) ^ 2 := by nlinarith
        _ ≤ G_selberg y := h2
    have hselb := twinCount_selberg_le N y (by omega)
    have hN_G : (N : ℝ) / G_selberg y ≤ 1600 * (N : ℝ) / (Real.log N) ^ 2 := by
      have hG_pos : 0 < (Real.log (N : ℝ) / 40) ^ 2 := by positivity
      calc (N : ℝ) / G_selberg y ≤ (N : ℝ) / ((Real.log (N : ℝ) / 40) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) hG_pos hG_lb
        _ = 1600 * (N : ℝ) / (Real.log N) ^ 2 := by ring
    have hy4 : (y : ℝ) ^ 4 ≤ (N : ℝ) ^ (4 / 5 : ℝ) := by
      calc (y : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 5 : ℝ)) ^ 4 := by gcongr
        _ = (N : ℝ) ^ (4 / 5 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 5 : ℝ) / ((N : ℝ) / Real.log N)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x ^ (4 / 5 : ℝ)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).tendsto_div_nhds_zero
    refine (h0.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [Function.comp_apply]
    rw [div_div_eq_mul_div, mul_comm ((N : ℝ) ^ (1 / 5 : ℝ))]
    have hpow : (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [div_eq_div_iff (by positivity) hNpos.ne']
    calc Real.log (N : ℝ) * (N : ℝ)
        = Real.log (N : ℝ) * ((N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ)) := by rw [hpow]
      _ = Real.log (N : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) := by ring
  have h2 : Tendsto (fun N : ℕ => (1600 * (N : ℝ) / (Real.log N) ^ 2) / ((N : ℝ) / Real.log N))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => 1600 * (Real.log x)⁻¹) atTop (nhds 0) := by
      simpa using Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul 1600
    refine (h0.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    simp only [Function.comp_apply]
    field_simp [hNpos.ne', hlogpos.ne']
  have h3 : Tendsto (fun N : ℕ => (N : ℝ) ^ (4 / 5 : ℝ) / ((N : ℝ) / Real.log N)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 5 : ℝ)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).tendsto_div_nhds_zero
    refine (h0.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [Function.comp_apply]
    rw [div_div_eq_mul_div, mul_comm ((N : ℝ) ^ (4 / 5 : ℝ))]
    have hpow : (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [div_eq_div_iff (by positivity) hNpos.ne']
    calc Real.log (N : ℝ) * (N : ℝ)
        = Real.log (N : ℝ) * ((N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ)) := by rw [hpow]
      _ = Real.log (N : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) := by ring
  have hsum := (h1.add h2).add h3
  rw [add_zero, add_zero] at hsum
  refine hsum.congr fun N => by ring

-- ============================================================================
-- Section 4: Counting A136799 Terms and Asymptotic Inversion to a(n) ~ n log n
-- ============================================================================

lemma isTerm_iff (m : ℕ) :
    IsTerm m ↔ 4 ≤ m ∧ (m + 1).Prime ∧ ¬ (m - 1).Prime := by
  unfold IsTerm
  constructor
  · rintro ⟨hm1, hm_notp, hm2, hm1_notp, hp⟩
    have hm4 : 4 ≤ m := by
      have : m ≠ 3 := by
        intro h; subst h; norm_num at hp
      omega
    exact ⟨hm4, hp, hm1_notp⟩
  · rintro ⟨hm4, hp, hm1_notp⟩
    refine ⟨by omega, ?_, by omega, hm1_notp, hp⟩
    have hodd : Odd (m + 1) := hp.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := hodd
    have hm_even : 2 ∣ m := ⟨k, by omega⟩
    intro hmp
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hmp).mp hm_even
    omega

open scoped Classical in
noncomputable def termCount (x : ℕ) : ℕ :=
  Nat.count IsTerm (x + 1)

lemma termCount_eq' (x : ℕ) (hx : 4 ≤ x) :
    termCount x + twinCount (x - 1) + 2 = π (x + 1) := by
  classical
  have htc : termCount x = ((Finset.Icc 4 x).filter fun m => (m + 1).Prime ∧ ¬ (m - 1).Prime).card := by
    unfold termCount
    rw [Nat.count_eq_card_filter_range]
    congr 1; ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, isTerm_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, by omega⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨by omega, h1, h3, h4⟩
  have hbij1 : ((Finset.Icc 4 x).filter fun m => (m + 1).Prime ∧ ¬ (m - 1).Prime).card =
      ((Finset.Icc 5 (x + 1)).filter fun p => p.Prime ∧ ¬ (p - 2).Prime).card := by
    refine Finset.card_bij (fun m _ => m + 1) ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨by omega, by omega⟩, hm.2.1, by simpa [show m + 1 - 2 = m - 1 by omega] using hm.2.2⟩
    · intro m₁ _ m₂ _ h; omega
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      refine ⟨p - 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by simpa [show p - 1 + 1 = p by omega] using hp.2.1,
        by simpa [show p - 1 - 1 = p - 2 by omega] using hp.2.2⟩
  have hbij2 : ((Finset.Icc 5 (x + 1)).filter fun p => p.Prime ∧ (p - 2).Prime).card =
      ((Finset.Icc 3 (x - 1)).filter fun n => n.Prime ∧ (n + 2).Prime).card := by
    refine Finset.card_bij (fun p _ => p - 2) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, hp.2.2, by simpa [show p - 2 + 2 = p by omega] using hp.2.1⟩
    · intro p₁ h₁ p₂ h₂ h; simp only [Finset.mem_filter, Finset.mem_Icc] at h₁ h₂; omega
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      refine ⟨n + 2, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hn.2.2, by simpa using hn.2.1⟩
  have htwin_eq : twinCount (x - 1) = ((Finset.Icc 3 (x - 1)).filter fun n => n.Prime ∧ (n + 2).Prime).card := by
    unfold twinCount
    congr 1; ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hnx⟩, hnp, hn2p⟩
      have hn3 : 3 ≤ n := by
        by_contra hlt
        have : n = 1 ∨ n = 2 := by omega
        rcases this with rfl | rfl
        · norm_num at hnp
        · norm_num at hn2p
      exact ⟨⟨hn3, hnx⟩, hnp, hn2p⟩
    · rintro ⟨⟨hn3, hnx⟩, hnp, hn2p⟩; exact ⟨⟨by omega, hnx⟩, hnp, hn2p⟩
  have hpi : π (x + 1) = 2 + ((Finset.Icc 5 (x + 1)).filter Nat.Prime).card := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hsplit : (x + 1).primesLE = {2, 3} ∪ (Finset.Icc 5 (x + 1)).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hple, hp⟩
        by_cases h5 : 5 ≤ p
        · right; exact ⟨⟨h5, hple⟩, hp⟩
        · left
          have h2 : 2 ≤ p := hp.two_le
          have h4 : p ≠ 4 := fun h => by subst h; norm_num at hp
          omega
      · rintro ((rfl | rfl) | ⟨⟨h5, hple⟩, hp⟩)
        · exact ⟨by omega, Nat.prime_two⟩
        · exact ⟨by omega, Nat.prime_three⟩
        · exact ⟨hple, hp⟩
    have hdisj : Disjoint ({2, 3} : Finset ℕ) ((Finset.Icc 5 (x + 1)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc] at h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj]; simp
  have hpart : ((Finset.Icc 5 (x + 1)).filter Nat.Prime).card =
      ((Finset.Icc 5 (x + 1)).filter fun p => p.Prime ∧ ¬ (p - 2).Prime).card +
      ((Finset.Icc 5 (x + 1)).filter fun p => p.Prime ∧ (p - 2).Prime).card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.Icc 5 (x + 1)).filter Nat.Prime)
      (p := fun p => (p - 2).Prime)
    simp only [Finset.filter_filter] at h; omega
  omega

lemma tendsto_termCount_div :
    Tendsto (fun x : ℕ => (termCount x : ℝ) / ((x : ℝ) / Real.log x)) atTop (nhds 1) := by
  have hratio_add : Tendsto (fun x : ℕ => (((x + 1 : ℕ) : ℝ) / Real.log (x + 1 : ℕ)) / ((x : ℝ) / Real.log x))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun x : ℕ => ((x + 1 : ℕ) : ℝ) / (x : ℝ)) atTop (nhds 1) := by
      have : Tendsto (fun x : ℕ => 1 + ((x : ℝ))⁻¹) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add tendsto_natCast_atTop_atTop.inv_tendsto_atTop
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with x hx
      have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hx0]
    have h2 : Tendsto (fun x : ℕ => Real.log (x : ℝ) / Real.log ((x + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
      have hdiff : Tendsto (fun x : ℕ => (Real.log ((x + 1 : ℕ) : ℝ) - Real.log (x : ℝ)) / Real.log ((x + 1 : ℕ) : ℝ))
          atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
          (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).inv_tendsto_atTop
        filter_upwards [eventually_ge_atTop 2] with x hx
        have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog_pos : 0 < Real.log ((x + 1 : ℕ) : ℝ) := Real.log_pos (by norm_cast; omega)
        have hle : Real.log ((x + 1 : ℕ) : ℝ) - Real.log (x : ℝ) ≤ 1 := by
          rw [← Real.log_div (by positivity) hxpos.ne']
          calc Real.log (((x + 1 : ℕ) : ℝ) / (x : ℝ)) ≤ ((x + 1 : ℕ) : ℝ) / (x : ℝ) - 1 :=
                Real.log_le_sub_one_of_pos (by positivity)
            _ ≤ 1 := by push_cast; rw [div_sub_one hxpos.ne', add_sub_cancel_left, div_le_one hxpos]; norm_cast; omega
        have hnn : 0 ≤ Real.log ((x + 1 : ℕ) : ℝ) - Real.log (x : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log hxpos (by norm_cast; omega))
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hlog_pos.le), inv_eq_one_div]
        exact div_le_div_of_nonneg_right hle hlog_pos.le
      have := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hdiff
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with x hx
      have hlog_ne : Real.log ((x + 1 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by norm_cast; omega)).ne'
      field_simp [hlog_ne]; ring
    have hmul := h1.mul h2
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog1 : Real.log (x : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < x))).ne'
    have hlog2 : Real.log ((x + 1 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by norm_cast; omega)).ne'
    field_simp [hx0, hlog1, hlog2]
  have hpi_lim : Tendsto (fun x : ℕ => (π (x + 1) : ℝ) / ((x : ℝ) / Real.log x)) atTop (nhds 1) := by
    have h1 := (tendsto_primeCounting_div.comp (tendsto_add_atTop_nat 1)).mul hratio_add
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    simp only [Function.comp_apply]
    have hne : ((x + 1 : ℕ) : ℝ) / Real.log ((x + 1 : ℕ) : ℝ) ≠ 0 :=
      div_ne_zero (by positivity) (Real.log_pos (by norm_cast; omega)).ne'
    exact div_mul_div_cancel₀ hne
  have htwin_lim : Tendsto (fun x : ℕ => (twinCount (x - 1) : ℝ) / ((x : ℝ) / Real.log x)) atTop (nhds 0) := by
    have hsub : Tendsto (fun x : ℕ => x - 1) atTop atTop := tendsto_sub_atTop_nat 1
    have h1 := tendsto_twinCount_div.comp hsub
    have hratio_sub : Tendsto (fun x : ℕ => (((x - 1 : ℕ) : ℝ) / Real.log (x - 1 : ℕ)) / ((x : ℝ) / Real.log x))
        atTop (nhds 1) := by
      have := (hratio_add.comp hsub).inv₀ one_ne_zero
      rw [inv_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with x hx
      simp only [Function.comp_apply, show x - 1 + 1 = x by omega, inv_div]
    have hmul := h1.mul hratio_sub
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with x hx
    simp only [Function.comp_apply]
    have hne : ((x - 1 : ℕ) : ℝ) / Real.log ((x - 1 : ℕ) : ℝ) ≠ 0 :=
      div_ne_zero (by exact_mod_cast (by omega : x - 1 ≠ 0))
        (Real.log_pos (by exact_mod_cast (by omega : 1 < x - 1))).ne'
    exact div_mul_div_cancel₀ hne
  have hconst_lim : Tendsto (fun x : ℕ => (2 : ℝ) / ((x : ℝ) / Real.log x)) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => 2 * (Real.log x / x)) atTop (nhds 0) := by
      simpa using ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; rw [Real.rpow_one])).const_mul 2
    refine (h0.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    simp only [Function.comp_apply]; field_simp
  have hall := (hpi_lim.sub htwin_lim).sub hconst_lim
  rw [sub_zero, sub_zero] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with x hx
  have heq : (termCount x : ℝ) = (π (x + 1) : ℝ) - (twinCount (x - 1) : ℝ) - 2 := by
    have := termCount_eq' x hx
    have hcast : (termCount x : ℝ) + (twinCount (x - 1) : ℝ) + 2 = (π (x + 1) : ℝ) := by exact_mod_cast this
    linarith
  rw [heq]; ring

lemma infinite_isTerm : Set.Infinite {m : ℕ | IsTerm m} := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hle : ∀ x : ℕ, termCount x ≤ B + 1 := by
    intro x
    unfold termCount
    rw [Nat.count_eq_card_filter_range]
    calc ((Finset.range (x + 1)).filter IsTerm).card
        ≤ (Finset.range (B + 1)).card := by
          refine Finset.card_le_card fun m hm => ?_
          rw [Finset.mem_filter] at hm
          rw [Finset.mem_range]
          have : m ≤ B := hB hm.2
          omega
      _ = B + 1 := Finset.card_range _
  have hzero : Tendsto (fun x : ℕ => (termCount x : ℝ) / ((x : ℝ) / Real.log x)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : ∀ᶠ x : ℕ in atTop, ‖(termCount x : ℝ) / ((x : ℝ) / Real.log x)‖ ≤
        ((B + 1 : ℕ) : ℝ) * (Real.log x / x) := by
      filter_upwards [eventually_ge_atTop 2] with x hx
      have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_div_eq_mul_div, ← mul_div_assoc]
      gcongr; exact_mod_cast hle x
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb ?_
    have h0 : Tendsto (fun x : ℝ => ((B + 1 : ℕ) : ℝ) * (Real.log x / x)) atTop (nhds 0) := by
      simpa using ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; rw [Real.rpow_one])).const_mul _
    exact h0.comp tendsto_natCast_atTop_atTop
  have := tendsto_nhds_unique tendsto_termCount_div hzero
  norm_num at this

lemma main_proof :
    Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop (nhds 1) := by
  classical
  have ha_strict : StrictMono a := Nat.nth_strictMono infinite_isTerm
  have ha_top : Tendsto a atTop atTop := ha_strict.tendsto_atTop
  have htc_a : ∀ n : ℕ, termCount (a n) = n + 1 := by
    intro n
    unfold termCount a
    rw [Nat.count_succ, Nat.count_nth_of_infinite infinite_isTerm,
      if_pos (Nat.nth_mem_of_infinite infinite_isTerm n)]
  -- Step 1: (n + 1) / (a n / log (a n)) → 1
  have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / ((a n : ℝ) / Real.log (a n : ℝ))) atTop (nhds 1) := by
    refine (tendsto_termCount_div.comp ha_top).congr fun n => ?_
    simp only [Function.comp_apply, htc_a n]
  -- Step 2: (a n) / ((n + 1) * log (a n)) → 1
  have h2 : Tendsto (fun n : ℕ => (a n : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log (a n : ℝ))) atTop (nhds 1) := by
    have hinv := h1.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [ha_top.eventually_ge_atTop 2] with n hn
    have hlog : Real.log (a n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < a n))).ne'
    field_simp [hlog]
  -- Step 3: log (a n) / log n → 1
  have hlog_ratio : Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.log (n : ℝ)) atTop (nhds 1) := by
    have h3 : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ (a n : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log (a n : ℝ)) ∧
        (a n : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log (a n : ℝ)) ≤ 2 := by
      have hmem : Set.Icc (1 / 2 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
      exact h2.eventually hmem
    have hlog_le : ∀ᶠ n : ℕ in atTop,
        1 ≤ Real.log (a n : ℝ) / Real.log (n : ℝ) ∧
        Real.log (a n : ℝ) / Real.log (n : ℝ) ≤
          (Real.log 2 + Real.log ((n + 1 : ℕ) : ℝ) + Real.log (Real.log (16 * ((n + 1 : ℕ) : ℝ) ^ 2))) /
            Real.log (n : ℝ) := by
      filter_upwards [h3, ha_top.eventually_ge_atTop 10, eventually_ge_atTop 2] with n ⟨hlo, hhi⟩ ha10 hn2
      have ha_pos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hloga_pos : 0 < Real.log (a n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a n))
      have hloga_ge2 : 2 ≤ Real.log (a n : ℝ) := by
        have h1 : (Real.exp 2 : ℝ) < 10 := by
          have := Real.exp_one_lt_d9
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos 1]
        have h2 : Real.exp 2 ≤ (a n : ℝ) := h1.le.trans (by exact_mod_cast ha10)
        rwa [Real.le_log_iff_exp_le ha_pos]
      have hlo' : (n : ℝ) ≤ (a n : ℝ) := by
        have h1 : (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ) * Real.log (a n : ℝ)) ≤ (a n : ℝ) :=
          (le_div_iff₀ (by positivity)).mp hlo
        have h2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
        nlinarith
      have hhi1 : (a n : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) * Real.log (a n : ℝ) := by
        have := (div_le_iff₀ (by positivity)).mp hhi; linarith
      have hhi_sq : (a n : ℝ) ≤ 16 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        have hlog_le_2sq : Real.log (a n : ℝ) ≤ 2 * Real.sqrt (a n : ℝ) := by
          have := Real.log_le_rpow_div (x := (a n : ℝ)) ha_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
          rw [Real.sqrt_eq_rpow]; linarith
        have hsq_pos : 0 < Real.sqrt (a n : ℝ) := Real.sqrt_pos.mpr ha_pos
        have hsq_eq : Real.sqrt (a n : ℝ) * Real.sqrt (a n : ℝ) = (a n : ℝ) := Real.mul_self_sqrt ha_pos.le
        have h4 : Real.sqrt (a n : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) := by nlinarith
        nlinarith
      have hlog_hi : Real.log (a n : ℝ) ≤
          Real.log 2 + Real.log ((n + 1 : ℕ) : ℝ) + Real.log (Real.log (16 * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
        calc Real.log (a n : ℝ)
            ≤ Real.log (2 * ((n + 1 : ℕ) : ℝ) * Real.log (a n : ℝ)) := Real.log_le_log ha_pos hhi1
          _ = Real.log 2 + Real.log ((n + 1 : ℕ) : ℝ) + Real.log (Real.log (a n : ℝ)) := by
              rw [Real.log_mul (by positivity) hloga_pos.ne', Real.log_mul (by norm_num) (by positivity)]
          _ ≤ Real.log 2 + Real.log ((n + 1 : ℕ) : ℝ) + Real.log (Real.log (16 * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
              gcongr
      refine ⟨(one_le_div hlogn_pos).mpr (Real.log_le_log hn_pos hlo'),
        div_le_div_of_nonneg_right hlog_hi hlogn_pos.le⟩
    have hub_lim : Tendsto (fun n : ℕ =>
        (Real.log 2 + Real.log ((n + 1 : ℕ) : ℝ) + Real.log (Real.log (16 * ((n + 1 : ℕ) : ℝ) ^ 2))) /
          Real.log (n : ℝ)) atTop (nhds 1) := by
      have ha_lim : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_mul (Real.log 2)
      have hb_lim : Tendsto (fun n : ℕ => Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (nhds 1) := by
        have hdiff : Tendsto (fun n : ℕ => (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ))
            atTop (nhds 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
          filter_upwards [eventually_ge_atTop 2] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hle : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 := by
            rw [← Real.log_div (by positivity) hn_pos.ne']
            calc Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 :=
                  Real.log_le_sub_one_of_pos (by positivity)
              _ ≤ 1 := by push_cast; rw [div_sub_one hn_pos.ne', add_sub_cancel_left, div_le_one hn_pos]; norm_cast; omega
          have hnn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
            sub_nonneg.mpr (Real.log_le_log hn_pos (by norm_cast; omega))
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hlog_pos.le), inv_eq_one_div]
          exact div_le_div_of_nonneg_right hle hlog_pos.le
        have := tendsto_const_nhds (x := (1 : ℝ)) |>.add hdiff
        rw [add_zero] at this
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
        field_simp [hlog_ne]; ring
      have hc_lim : Tendsto (fun n : ℕ => Real.log (Real.log (16 * ((n + 1 : ℕ) : ℝ) ^ 2)) / Real.log (n : ℝ))
          atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hsq : ∀ᶠ n : ℕ in atTop,
            ‖Real.log (Real.log (16 * ((n + 1 : ℕ) : ℝ) ^ 2)) / Real.log (n : ℝ)‖ ≤
            Real.log (Real.log 16 + 2 * Real.log ((n + 1 : ℕ) : ℝ)) / Real.log (n : ℝ) := by
          filter_upwards [eventually_ge_atTop 2] with n hn
          have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have h16 : Real.log (16 * ((n + 1 : ℕ) : ℝ) ^ 2) = Real.log 16 + 2 * Real.log ((n + 1 : ℕ) : ℝ) := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
          have hge1 : 1 ≤ Real.log 16 + 2 * Real.log ((n + 1 : ℕ) : ℝ) := by
            have : 1 ≤ Real.log 16 := by
              rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
            linarith [Real.log_nonneg (by norm_cast; omega : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
          rw [h16, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.log_nonneg hge1) hlog_pos.le)]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hsq ?_
        have h0 : Tendsto (fun y : ℝ => Real.log (Real.log 16 + 2 * y) / y) atTop (nhds 0) := by
          have hlog_div : Tendsto (fun u : ℝ => Real.log u / u) atTop (nhds 0) :=
            (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr'
              (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _; rw [Real.rpow_one])
          have hlin : Tendsto (fun y : ℝ => Real.log 16 + 2 * y) atTop atTop :=
            tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop zero_lt_two)
          have hrat : Tendsto (fun y : ℝ => (Real.log 16 + 2 * y) / y) atTop (nhds 2) := by
            have := (tendsto_inv_atTop_zero.const_mul (Real.log 16)).add (tendsto_const_nhds (x := (2 : ℝ)))
            rw [mul_zero, zero_add] at this
            refine this.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
            field_simp [hy.ne']
          have hmul := (hlog_div.comp hlin).mul hrat
          rw [zero_mul] at hmul
          refine hmul.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
          simp only [Function.comp_apply]
          have hpos : Real.log 16 + 2 * y ≠ 0 := by
            have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 16); linarith
          field_simp [hpos, hy.ne']
        have hcomp := (h0.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))).mul hb_lim
        rw [zero_mul] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        simp only [Function.comp_apply]
        have hne : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by norm_cast; omega)).ne'
        field_simp [hne]
      have hsum := (ha_lim.add hb_lim).add hc_lim
      rw [zero_add, add_zero] at hsum
      refine hsum.congr fun n => by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim
      (hlog_le.mono fun _ h => h.1) (hlog_le.mono fun _ h => h.2)
  -- Step 4: (n + 1) / n → 1
  have hnat_ratio : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have : Tendsto (fun n : ℕ => 1 + ((n : ℝ))⁻¹) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hn0]
  -- Combine h2, hlog_ratio, hnat_ratio
  have hfinal := (h2.mul hlog_ratio).mul hnat_ratio
  rw [one_mul, one_mul] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [ha_top.eventually_ge_atTop 2, eventually_ge_atTop 2] with n ha2 hn2
  have hlog_a : Real.log (a n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < a n))).ne'
  have hlog_n : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hlog_a, hlog_n, hn1, hn0]

end OMA.P_oeis_a136799

theorem OMA.solution : type_of% @OMA.S_oeis_a136799.main :=
  OMA.P_oeis_a136799.main_proof
