import OMAStatements.S_mo_57617
import Mathlib
-- Credit: @pankajarm
open MeasureTheory Set Filter Topology

namespace OMA.X57617
open OMA.S_mo_57617

theorem pair_eq (a b : ℝ) :
    (Complex.exp (Complex.I * b) - Complex.exp (Complex.I * a)) *
      (starRingEnd ℂ) (Complex.exp (Complex.I * b) - Complex.exp (Complex.I * a)) =
      ((2 - 2 * Real.cos (a - b) : ℝ) : ℂ) := by
  rw [Complex.mul_conj]
  congr 1
  rw [Complex.normSq_apply]
  have h1 : ∀ x : ℝ, Complex.exp (Complex.I * x) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    intro x
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h1, h1]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [Real.cos_sub]
  have := Real.sin_sq_add_cos_sq a
  have := Real.sin_sq_add_cos_sq b
  nlinarith

theorem ev_pow (a b : ℕ) (x : ℝ) :
    Complex.exp (Complex.I * x) ^ a * (starRingEnd ℂ) (Complex.exp (Complex.I * x)) ^ b =
      Complex.exp (Complex.I * ((((a : ℝ) - (b : ℝ)) * x : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

theorem w_expand {n : ℕ} (θ : Fin n → ℝ) : (eigenangleWeight θ : ℂ) =
    ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i, Complex.exp (Complex.I * (((((σ i : ℕ) : ℝ) - ((τ i : ℕ) : ℝ)) * θ i : ℝ) : ℂ)) := by
  set v : Fin n → ℂ := fun k => Complex.exp (Complex.I * θ k) with hv
  have h1 : (eigenangleWeight θ : ℂ) = (Matrix.vandermonde v).det * (starRingEnd ℂ) (Matrix.vandermonde v).det := by
    rw [Matrix.det_vandermonde, map_prod, ← Finset.prod_mul_distrib]
    unfold eigenangleWeight
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod, ← Finset.prod_mul_distrib]
    rw [Finset.filter_lt_eq_Ioi]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := pair_eq (θ i) (θ j)
    push_cast at this
    rw [hv]; exact this.symm
  rw [h1, ← Matrix.det_transpose, Matrix.det_apply, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod, Matrix.transpose_apply,
    Matrix.vandermonde_apply, map_pow]
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact ev_pow _ _ _

theorem odd_zero (t c : ℝ) : ∫ x in (-Real.pi)..Real.pi, Real.exp (-t * x ^ 2) * Real.sin (c * x) = 0 := by
  have h := intervalIntegral.integral_comp_neg
    (a := -Real.pi) (b := Real.pi) (fun x => Real.exp (-t * x ^ 2) * Real.sin (c * x))
  simp only [neg_neg, even_two, Even.neg_pow, mul_neg, Real.sin_neg] at h
  rw [intervalIntegral.integral_neg] at h
  linarith

theorem one_d (t c : ℝ) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, (Real.exp (-t * x ^ 2) : ℂ) * Complex.exp (Complex.I * (c * x)) =
      ((∫ x in (-Real.pi)..Real.pi, Real.exp (-t * x ^ 2) * Real.cos (c * x) : ℝ) : ℂ) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi]
  have he : ∀ x : ℝ, (Real.exp (-t * x ^ 2) : ℂ) * Complex.exp (Complex.I * (c * x)) =
      ((Real.exp (-t * x ^ 2) * Real.cos (c * x) : ℝ) : ℂ) +
        ((Real.exp (-t * x ^ 2) * Real.sin (c * x) : ℝ) : ℂ) * Complex.I := by
    intro x
    have : Complex.I * ((c:ℂ) * x) = ((c * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  simp_rw [he]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, odd_zero]
  · simp
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
theorem comb {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i, M (σ i) (τ i) =
      (n.factorial : ℝ) * M.det := by
  rw [Finset.sum_comm]
  have key : ∀ τ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i, M (σ i) (τ i) = M.det := by
    intro τ
    rw [Matrix.det_apply]
    rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.coe_mul,
      Function.comp_apply]
    rw [Units.smul_def, zsmul_eq_mul]
    rw [← Equiv.prod_comp τ (fun k => M (π k) k)]
    have : ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    linear_combination (((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i, M (π (τ i)) (τ i)) * this
  simp_rw [key]
  simp [Fintype.card_perm]

theorem box_compact (n : ℕ) : IsCompact (angleBox n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem box_meas (n : ℕ) : MeasurableSet (angleBox n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem box_restrict (n : ℕ) :
    volume.restrict (angleBox n) = Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
  rw [angleBox, volume_pi, Measure.restrict_pi_pi]

noncomputable def Tm (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  ∫ x in (-Real.pi)..Real.pi, Real.exp (-t * x ^ 2) * Real.cos (((i.val : ℝ) - j.val) * x)

theorem A_eq (n : ℕ) (t : ℝ) :
    ((∫ θ in angleBox n, Real.exp (-t * squaredDistance θ) * eigenangleWeight θ : ℝ) : ℂ) =
      ((n.factorial * (Tm n t).det : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  have hpt : ∀ θ : Fin n → ℝ, ((Real.exp (-t * squaredDistance θ) * eigenangleWeight θ : ℝ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i, ((Real.exp (-t * θ i ^ 2) : ℂ) *
          Complex.exp (Complex.I * (((((σ i : ℕ) : ℝ) - ((τ i : ℕ) : ℝ)) * θ i : ℝ) : ℂ))) := by
    intro θ
    rw [Complex.ofReal_mul, w_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib, squaredDistance, Finset.mul_sum, Real.exp_sum]
    push_cast
    ring
  simp_rw [hpt]
  have hint : ∀ (σ τ : Equiv.Perm (Fin n)), Integrable (fun θ : Fin n → ℝ =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i, ((Real.exp (-t * θ i ^ 2) : ℂ) *
          Complex.exp (Complex.I * (((((σ i : ℕ) : ℝ) - ((τ i : ℕ) : ℝ)) * θ i : ℝ) : ℂ))))
        (volume.restrict (angleBox n)) := by
    intro σ τ
    apply ContinuousOn.integrableOn_compact (box_compact n)
    apply Continuous.continuousOn
    fun_prop
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hint σ τ))]
  simp_rw [integral_finsetSum _ (fun τ _ => hint _ τ)]
  simp_rw [integral_const_mul]
  rw [box_restrict]
  have hprod : ∀ σ τ : Equiv.Perm (Fin n), ∫ θ : Fin n → ℝ, ∏ i, ((Real.exp (-t * θ i ^ 2) : ℂ) *
          Complex.exp (Complex.I * (((((σ i : ℕ) : ℝ) - ((τ i : ℕ) : ℝ)) * θ i : ℝ) : ℂ)))
        ∂(Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc (-Real.pi) Real.pi))) =
        ∏ i, ((Tm n t (σ i) (τ i) : ℝ) : ℂ) := by
    intro σ τ
    rw [integral_fintype_prod_eq_prod (fun i x => ((Real.exp (-t * x ^ 2) : ℂ) *
          Complex.exp (Complex.I * (((((σ i : ℕ) : ℝ) - ((τ i : ℕ) : ℝ)) * x : ℝ) : ℂ))))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Tm, ← one_d]
    push_cast
    rfl
  simp_rw [hprod]
  rw [← comb]
  push_cast
  rfl

theorem A_eq_real (n : ℕ) (t : ℝ) :
    (∫ θ in angleBox n, Real.exp (-t * squaredDistance θ) * eigenangleWeight θ) =
      n.factorial * (Tm n t).det := by
  exact_mod_cast A_eq n t

theorem part1 (n : ℕ) (t : ℝ) :
    unitaryMean n (fun θ => Real.exp (-t * squaredDistance θ)) = toeplitzLaplace n t := by
  unfold unitaryMean toeplitzLaplace
  rw [A_eq_real]
  have hM : (fun i j : Fin n => (∫ θ in (-Real.pi)..Real.pi,
      Real.exp (-t * θ ^ 2) * Real.cos (((i.val : ℝ) - j.val) * θ)) / (2 * Real.pi)) =
      (2 * Real.pi)⁻¹ • Tm n t := by
    ext i j
    simp [Tm, div_eq_inv_mul]
  rw [hM, Matrix.det_smul, Fintype.card_fin]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hp : (2 * Real.pi) ^ n ≠ 0 := by positivity
  rw [inv_pow]
  field_simp

theorem u_le (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t * s) ∧ 1 - Real.exp (-t * s) ≤ t * s ∧
    1 - Real.exp (-t * s) ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have : Real.exp (-t * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  · have := Real.add_one_le_exp (-t * s); linarith
  · have := Real.exp_pos (-t * s); linarith

theorem int_val_pos (s : ℝ) (hs : 0 < s)
    (hint : IntegrableOn (fun t : ℝ => (1 - Real.exp (-t * s)) / t ^ (3 / 2 : ℝ)) (Ioi 0)) :
    ∫ t in Ioi (0:ℝ), (1 - Real.exp (-t * s)) / t ^ (3 / 2 : ℝ) = 2 * Real.sqrt Real.pi * Real.sqrt s := by
  have hu : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun t : ℝ => 1 - Real.exp (-t * s)) (s * Real.exp (-x * s)) x := by
    intro x _
    have := ((hasDerivAt_neg x).mul_const s).exp.const_sub 1
    refine this.congr_deriv ?_
    ring
  have hv : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun t : ℝ => -2 * t ^ (-1 / 2 : ℝ)) (x ^ (-3 / 2 : ℝ)) x := by
    intro x hx
    have := (Real.hasDerivAt_rpow_const (p := (-1/2 : ℝ)) (Or.inl (ne_of_gt hx))).const_mul (-2)
    refine this.congr_deriv ?_
    norm_num; ring
  have hcongr : EqOn (fun t : ℝ => (1 - Real.exp (-t * s)) / t ^ (3 / 2 : ℝ))
      (fun t : ℝ => (1 - Real.exp (-t * s)) * t ^ (-3 / 2 : ℝ)) (Ioi 0) := by
    intro t ht
    simp only
    rw [show (-3/2 : ℝ) = -(3/2) by norm_num, Real.rpow_neg (le_of_lt ht), div_eq_mul_inv]
  have hG : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ) * Real.exp (-s * t ^ (1:ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos hs
  have hG' : IntegrableOn (fun t : ℝ => s * Real.exp (-t * s) * (-2 * t ^ (-1 / 2 : ℝ))) (Ioi 0) := by
    have := hG.const_mul (-2 * s)
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]
    ring_nf
  have h1 : IntegrableOn (fun t : ℝ => (1 - Real.exp (-t * s)) * t ^ (-3 / 2 : ℝ)) (Ioi 0) :=
    hint.congr_fun hcongr measurableSet_Ioi
  have hl0 : Tendsto (fun t : ℝ => (1 - Real.exp (-t * s)) * (-2 * t ^ (-1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ => -2 * s * t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous (fun t : ℝ => -2 * s * t ^ (1 / 2 : ℝ)) :=
        continuous_const.mul (Real.continuous_rpow_const (by norm_num))
      have h := this.tendsto 0
      simp only [Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0), mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds ?_ ?_
    · refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_
      obtain ⟨a, b, _⟩ := u_le s t hs.le ht.le
      have hq : 0 < t ^ (1 / 2 : ℝ) := by positivity
      have heq : t ^ (1 / 2 : ℝ) = t * t ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' ht.le (by norm_num)]; norm_num
      have hr : 0 < t ^ (-1 / 2 : ℝ) := by positivity
      rw [heq]
      nlinarith [mul_le_mul_of_nonneg_right b hr.le]
    · refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_
      obtain ⟨a, b, _⟩ := u_le s t hs.le ht.le
      have hr : 0 < t ^ (-1 / 2 : ℝ) := by positivity
      nlinarith
  have hlt : Tendsto (fun t : ℝ => (1 - Real.exp (-t * s)) * (-2 * t ^ (-1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ => -2 * t ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := 1/2) (by norm_num)).const_mul (-2)
      rw [mul_zero] at this
      convert this using 3; norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      obtain ⟨a, _, c⟩ := u_le s t hs.le ht.le
      have hr : 0 < t ^ (-1 / 2 : ℝ) := by positivity
      nlinarith
    · filter_upwards [eventually_gt_atTop 0] with t ht
      obtain ⟨a, b, _⟩ := u_le s t hs.le ht.le
      have hr : 0 < t ^ (-1 / 2 : ℝ) := by positivity
      nlinarith
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv h1 hG' hl0 hlt
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, key]
  have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1/2) (r := s) (by norm_num) hs
  rw [Real.Gamma_one_half_eq] at hval
  have : ∫ t in Ioi (0:ℝ), s * Real.exp (-t * s) * (-2 * t ^ (-1 / 2 : ℝ)) =
      (-2 * s) * ∫ t in Ioi (0:ℝ), t ^ (1 / 2 - 1 : ℝ) * Real.exp (-(s * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    norm_num; ring_nf
  rw [this, hval, Real.div_rpow zero_le_one hs.le, Real.one_rpow, ← Real.sqrt_eq_rpow]
  have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have : Real.sqrt s ≠ 0 := by positivity
  field_simp
  rw [hss]; ring
theorem int_frac (s : ℝ) (hs : 0 ≤ s) :
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-t * s)) / t ^ (3 / 2 : ℝ)) (Ioi 0) := by
  have hsplit : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  have hmeas : ∀ A : Set ℝ, A ⊆ Ioi 0 → MeasurableSet A →
      AEStronglyMeasurable (fun t : ℝ => (1 - Real.exp (-t * s)) / t ^ (3 / 2 : ℝ)) (volume.restrict A) := by
    intro A hA hAm
    apply ContinuousOn.aestronglyMeasurable _ hAm
    intro t ht
    have : 0 < t := hA ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div (by fun_prop)
    · exact Real.continuousAt_rpow_const _ _ (Or.inl this.ne')
    · positivity
  apply IntegrableOn.union
  · have hI : IntegrableOn (fun t : ℝ => s * t ^ (-1 / 2 : ℝ)) (Ioc 0 1) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := (-1/2 : ℝ)) (by norm_num))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
      exact this.const_mul s
    refine hI.mono' (hmeas _ Ioc_subset_Ioi_self measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have h0 : 0 < t := ht.1
    obtain ⟨a, b, _⟩ := u_le s t hs h0.le
    have hp : 0 < t ^ (3 / 2 : ℝ) := by positivity
    have heq : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' h0.le (by norm_num)]; norm_num
    have heq2 : t ^ (-1 / 2 : ℝ) = (t ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg h0.le]; norm_num
    have hq : 0 < t ^ (1 / 2 : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg a hp.le), heq, heq2, div_le_iff₀ (by positivity)]
    calc 1 - Real.exp (-t * s) ≤ t * s := b
      _ = s * (t ^ (1 / 2 : ℝ))⁻¹ * (t * t ^ (1 / 2 : ℝ)) := by field_simp
  · have hI : IntegrableOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hI.mono' (hmeas _ (Ioi_subset_Ioi zero_le_one) measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have h0 : 0 < t := lt_trans zero_lt_one ht
    obtain ⟨a, _, c⟩ := u_le s t hs h0.le
    have hp : 0 < t ^ (3 / 2 : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg a hp.le), show (-3/2 : ℝ) = -(3/2) by norm_num,
      Real.rpow_neg h0.le, div_eq_mul_inv]
    calc (1 - Real.exp (-t * s)) * (t ^ (3 / 2 : ℝ))⁻¹ ≤ 1 * (t ^ (3 / 2 : ℝ))⁻¹ := by gcongr
      _ = _ := one_mul _

theorem S_cont (n : ℕ) : Continuous (fun θ : Fin n → ℝ => squaredDistance θ) := by
  unfold squaredDistance; fun_prop

theorem w_cont (n : ℕ) : Continuous (fun θ : Fin n → ℝ => eigenangleWeight θ) := by
  unfold eigenangleWeight; fun_prop

theorem S_nonneg {n : ℕ} (θ : Fin n → ℝ) : 0 ≤ squaredDistance θ := by
  unfold squaredDistance; positivity

theorem w_nonneg {n : ℕ} (θ : Fin n → ℝ) : 0 ≤ eigenangleWeight θ := by
  unfold eigenangleWeight
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
  linarith [Real.cos_le_one (θ i - θ j)]

theorem cont_int {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) :
    Integrable f (volume.restrict (angleBox n)) :=
  hf.continuousOn.integrableOn_compact (box_compact n)

theorem hasDeriv_box (n : ℕ) (g : (Fin n → ℝ) → ℝ) (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun t => ∫ θ in angleBox n, g θ * Real.exp (-t * squaredDistance θ))
      (∫ θ in angleBox n, g θ * (-squaredDistance θ) * Real.exp (-t * squaredDistance θ)) t := by
  have hS := S_cont n
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := t) (s := Metric.ball t 1)
    (bound := fun θ => |g θ| * |squaredDistance θ| * Real.exp ((|t| + 1) * |squaredDistance θ|))
    (F' := fun x θ => g θ * (-squaredDistance θ) * Real.exp (-x * squaredDistance θ))
    (Metric.ball_mem_nhds t one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x => (cont_int _ (by fun_prop)).aestronglyMeasurable
  · exact cont_int _ (by fun_prop)
  · exact (cont_int _ (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun θ x hx => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, Real.abs_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hx' : |x| ≤ |t| + 1 := by
      have := abs_sub_abs_le_abs_sub x t
      rw [Metric.mem_ball, Real.dist_eq] at hx
      linarith
    calc -x * squaredDistance θ ≤ |-x * squaredDistance θ| := le_abs_self _
      _ = |x| * |squaredDistance θ| := by rw [abs_mul, abs_neg]
      _ ≤ _ := by gcongr
  · exact cont_int _ (by fun_prop)
  · refine Eventually.of_forall fun θ x _ => ?_
    have := (((hasDerivAt_neg x).mul_const (squaredDistance θ)).exp).const_mul (g θ)
    refine this.congr_deriv ?_
    ring

noncomputable def Zc (n : ℕ) : ℝ := (2 * Real.pi) ^ n * (n.factorial : ℝ)

theorem L_eq (n : ℕ) : toeplitzLaplace n = fun t =>
    (∫ θ in angleBox n, (-squaredDistance θ) ^ 0 * eigenangleWeight θ * Real.exp (-t * squaredDistance θ)) / Zc n := by
  funext t
  rw [← part1, unitaryMean, Zc]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [pow_zero, one_mul]
  ring

theorem iter (n m : ℕ) : iteratedDeriv m (toeplitzLaplace n) = fun t =>
    (∫ θ in angleBox n, (-squaredDistance θ) ^ m * eigenangleWeight θ * Real.exp (-t * squaredDistance θ)) / Zc n := by
  induction m with
  | zero => rw [iteratedDeriv_zero]; exact L_eq n
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h := (hasDeriv_box n (fun θ => (-squaredDistance θ) ^ m * eigenangleWeight θ)
      (by have := S_cont n; have := w_cont n; fun_prop) t).div_const (Zc n)
    rw [h.deriv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only
    ring

theorem S_m_le {n : ℕ} (m : ℕ) (θ : Fin n → ℝ) :
    Real.sqrt (squaredDistance θ) ^ (2 * m + 1) = squaredDistance θ ^ m * Real.sqrt (squaredDistance θ) := by
  rw [pow_succ, pow_mul, Real.sq_sqrt (S_nonneg θ)]

theorem int_val (s : ℝ) (hs : 0 ≤ s) :
    ∫ t in Ioi (0:ℝ), (1 - Real.exp (-t * s)) / t ^ (3 / 2 : ℝ) = 2 * Real.sqrt Real.pi * Real.sqrt s := by
  rcases hs.lt_or_eq with h | h
  · exact int_val_pos s h (int_frac s hs)
  · subst h; simp

noncomputable def hF {n : ℕ} (m : ℕ) (θ : Fin n → ℝ) (t : ℝ) : ℝ :=
  squaredDistance θ ^ m * eigenangleWeight θ / Zc n * ((1 - Real.exp (-t * squaredDistance θ)) / t ^ (3 / 2 : ℝ))

theorem Zc_pos (n : ℕ) : 0 < Zc n := by unfold Zc; positivity

theorem odd_eq (n m : ℕ) (t : ℝ) :
    oddMomentIntegrand n m t = ∫ θ in angleBox n, hF m θ t := by
  have hS := S_cont n
  have hw := w_cont n
  unfold oddMomentIntegrand hF
  rw [iter]
  simp only
  have e1 : ∀ θ : Fin n → ℝ, squaredDistance θ ^ m * eigenangleWeight θ / Zc n *
      ((1 - Real.exp (-t * squaredDistance θ)) / t ^ (3 / 2 : ℝ)) =
      ((-1) ^ m * ((-squaredDistance θ) ^ m * eigenangleWeight θ * Real.exp (-0 * squaredDistance θ) -
        (-squaredDistance θ) ^ m * eigenangleWeight θ * Real.exp (-t * squaredDistance θ))) / Zc n /
          t ^ (3 / 2 : ℝ) := by
    intro θ
    have : ((-1 : ℝ) ^ m * (-squaredDistance θ) ^ m) = squaredDistance θ ^ m := by
      rw [← mul_pow]; simp
    simp only [neg_zero, zero_mul, Real.exp_zero]
    rw [← this]
    ring
  simp_rw [e1]
  rw [integral_div, integral_div, integral_const_mul, integral_sub]
  · ring
  · apply cont_int; fun_prop
  · apply cont_int; fun_prop

theorem hF_nonneg {n : ℕ} (m : ℕ) (θ : Fin n → ℝ) (t : ℝ) (ht : 0 < t) : 0 ≤ hF m θ t := by
  unfold hF
  have := (u_le (squaredDistance θ) t (S_nonneg θ) ht.le).1
  have := S_nonneg θ
  have := w_nonneg θ
  have := Zc_pos n
  positivity

theorem hF_inner {n : ℕ} (m : ℕ) (θ : Fin n → ℝ) :
    ∫ t in Ioi (0:ℝ), hF m θ t = squaredDistance θ ^ m * eigenangleWeight θ / Zc n *
      (2 * Real.sqrt Real.pi * Real.sqrt (squaredDistance θ)) := by
  unfold hF
  rw [integral_const_mul, int_val _ (S_nonneg θ)]

theorem hF_int (n m : ℕ) :
    Integrable (Function.uncurry (fun θ t => hF m θ t))
      ((volume.restrict (angleBox n)).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hS := S_cont n
  have hw := w_cont n
  have hmeas : AEStronglyMeasurable (Function.uncurry (fun θ t => hF m θ t))
      ((volume.restrict (angleBox n)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry hF
    have h1 : Measurable (fun p : (Fin n → ℝ) × ℝ => squaredDistance p.1) := hS.measurable.comp measurable_fst
    have h2 : Measurable (fun p : (Fin n → ℝ) × ℝ => eigenangleWeight p.1) := hw.measurable.comp measurable_fst
    have h3 : Measurable (fun p : (Fin n → ℝ) × ℝ => p.2 ^ (3 / 2 : ℝ)) := measurable_snd.pow_const _
    fun_prop
  rw [integrable_prod_iff hmeas]
  refine ⟨Eventually.of_forall fun θ => ?_, ?_⟩
  · exact (int_frac _ (S_nonneg θ)).const_mul (squaredDistance θ ^ m * eigenangleWeight θ / Zc n)
  · have : (fun θ : Fin n → ℝ => ∫ t in Ioi (0:ℝ), ‖Function.uncurry (fun θ t => hF m θ t) (θ, t)‖) =
        fun θ => squaredDistance θ ^ m * eigenangleWeight θ / Zc n *
          (2 * Real.sqrt Real.pi * Real.sqrt (squaredDistance θ)) := by
      funext θ
      rw [← hF_inner]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs]
      exact abs_of_nonneg (hF_nonneg m θ t ht)
    rw [this]
    apply cont_int
    fun_prop

theorem part2 (n m : ℕ) : IntegrableOn (oddMomentIntegrand n m) (Ioi 0) ∧
      unitaryMean n (fun θ => (Real.sqrt (squaredDistance θ)) ^ (2 * m + 1)) =
        (∫ t in Ioi (0 : ℝ), oddMomentIntegrand n m t) / (2 * Real.sqrt Real.pi) := by
  have hI := hF_int n m
  have he : oddMomentIntegrand n m = fun t => ∫ θ in angleBox n, hF m θ t := funext (odd_eq n m)
  refine ⟨?_, ?_⟩
  · rw [he]
    exact hI.integral_prod_right
  · rw [he, ← integral_integral_swap hI]
    simp_rw [hF_inner]
    unfold unitaryMean
    simp_rw [S_m_le]
    have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [eq_div_iff (by positivity), ← Zc, div_mul_eq_mul_div, ← integral_mul_const, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only
    ring

theorem so2 (k : ℕ) : specialOrthogonalTwoMoment k = (Real.sqrt 2 * Real.pi) ^ k / (k + 1 : ℝ) := by
  unfold specialOrthogonalTwoMoment
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [zero_pow (Nat.succ_ne_zero k), sub_zero, pow_succ]
  field_simp

theorem su2 : specialUnitaryTwoMoment 1 = Real.pi / Real.sqrt 2 := by
  unfold specialUnitaryTwoMoment
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt
      (fun θ : ℝ => Real.sqrt 2 * (θ ^ 2 / 4 - θ * Real.sin (2 * θ) / 4 - Real.cos (2 * θ) / 8))
      ((Real.sqrt 2 * x) ^ 1 * Real.sin x ^ 2) x := by
    intro x _
    have h0 : HasDerivAt (fun θ : ℝ => 2 * θ) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have h1 := h0.sin
    have h2 := h0.cos
    have h3 := ((((hasDerivAt_pow 2 x).div_const 4).sub (((hasDerivAt_id x).mul h1).div_const 4)).sub
      (h2.div_const 8)).const_mul (Real.sqrt 2)
    refine h3.congr_deriv ?_
    rw [Real.sin_two_mul, Real.cos_two_mul, Real.sin_sq]
    simp only [id, pow_one]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · simp only [Real.sin_two_mul, Real.cos_two_mul, Real.sin_pi, Real.cos_pi, Real.sin_zero,
      Real.cos_zero]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : Real.sqrt 2 ≠ 0 := by positivity
    have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    nlinarith [hs]
  · apply Continuous.intervalIntegrable
    fun_prop

theorem solution' : type_of% @OMA.S_mo_57617.main :=
  ⟨part1, part2, su2, so2⟩

end OMA.X57617

theorem OMA.solution : type_of% @OMA.S_mo_57617.main := OMA.X57617.solution'
