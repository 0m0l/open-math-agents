import OMAStatements.S_mo_245739
import Mathlib

namespace OMA.Pf_mo_245739

open MeasureTheory FourierTransform

noncomputable def rampO (x : ℝ) : ℝ := Set.indicator (Set.Ioi 0) (fun y => Real.exp (-y)) x

noncomputable def rampC (x : ℝ) : ℝ := Set.indicator (Set.Ici 0) (fun y => Real.exp (-y)) x

noncomputable def mirO (x : ℝ) : ℝ := Set.indicator (Set.Iio 0) Real.exp x

noncomputable def mirC (x : ℝ) : ℝ := Set.indicator (Set.Iic 0) Real.exp x

def Sand (lo up : ℝ → ℝ) (ε T : ℝ) (fm fp : ℝ → ℝ) : Prop :=
  Integrable fm ∧ Integrable fp ∧
  (∀ t : ℝ, T ≤ |t| → 𝓕 (fun x : ℝ => (fm x : ℂ)) t = 0) ∧
  (∀ t : ℝ, T ≤ |t| → 𝓕 (fun x : ℝ => (fp x : ℂ)) t = 0) ∧
  (∀ x : ℝ, fm x ≤ lo x) ∧ (∀ x : ℝ, up x ≤ fp x) ∧
  1 - ε < ∫ x, fm x ∧ (∫ x, fm x) < ∫ x, fp x ∧ (∫ x, fp x) < 1 + ε

end OMA.Pf_mo_245739

namespace OMA.Pf_mo_245739

open MeasureTheory FourierTransform

noncomputable def tri (L t : ℝ) : ℝ := max 0 (1 - |t| / L)

noncomputable def Fej (L x : ℝ) : ℝ :=
  if x = 0 then L else (1 - Real.cos (2 * Real.pi * L * x)) / (2 * Real.pi ^ 2 * L * x ^ 2)

theorem tri_cont (L : ℝ) : Continuous (tri L) := by
  unfold tri
  fun_prop

theorem tri_zero_out (L : ℝ) (hL : 0 < L) (t : ℝ) (ht : t ∉ Set.Ioo (-L) L) : tri L t = 0 := by
  unfold tri
  have h1 : L ≤ |t| := by
    simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]
      linarith
    · exact le_trans h (le_abs_self t)
  have h2 : 1 - |t| / L ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hL]
    linarith
  exact max_eq_left h2

theorem tri_hcs (L : ℝ) (hL : 0 < L) : HasCompactSupport (tri L) :=
  HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) (fun t ht =>
    tri_zero_out L hL t (fun h => ht (Set.Ioo_subset_Icc_self h)))

theorem tri_int (L : ℝ) (hL : 0 < L) : Integrable (tri L) :=
  (tri_cont L).integrable_of_hasCompactSupport (tri_hcs L hL)

theorem hasDerivAt_ofReal' (v : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v := by
  simpa using (hasDerivAt_id v).ofReal_comp

theorem ft_tri_interval (L : ℝ) (hL : 0 < L) (c : ℂ) :
    ∫ v : ℝ, Complex.exp (c * v) * (tri L v : ℂ) =
      (∫ v in (-L)..0, Complex.exp (c * v) * (1 + (v : ℂ) / L)) +
      ∫ v in (0 : ℝ)..L, Complex.exp (c * v) * (1 - (v : ℂ) / L) := by
  have h1 : ∫ v : ℝ, Complex.exp (c * v) * (tri L v : ℂ) =
      ∫ v in (-L)..L, Complex.exp (c * v) * (tri L v : ℂ) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro v hv
    rw [tri_zero_out L hL v (fun h => hv (Set.Ioo_subset_Ioc_self h))]
    simp
  have hcont : Continuous (fun v : ℝ => Complex.exp (c * v) * (tri L v : ℂ)) := by
    have := tri_cont L
    fun_prop
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  congr 1
  · apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by linarith)] at hv
    simp only
    congr 1
    unfold tri
    rw [abs_of_nonpos hv.2, max_eq_right]
    · push_cast
      ring
    · rw [sub_nonneg, div_le_one hL]
      linarith [hv.1]
  · apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by linarith)] at hv
    simp only
    congr 1
    unfold tri
    rw [abs_of_nonneg hv.1, max_eq_right]
    · push_cast
      ring
    · rw [sub_nonneg, div_le_one hL]
      linarith [hv.2]

theorem ft_tri (L : ℝ) (hL : 0 < L) (w : ℝ) :
    𝓕 (fun t => (tri L t : ℂ)) w = (Fej L w : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set c : ℂ := ((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I with hc_def
  have hint_eq : ∀ v : ℝ, Complex.exp (((-2 * Real.pi * v * w : ℝ) : ℂ) * Complex.I) •
      (tri L v : ℂ) = Complex.exp (c * v) * (tri L v : ℂ) := by
    intro v
    rw [smul_eq_mul]
    congr 2
    simp only [c]
    push_cast
    ring
  simp_rw [hint_eq]
  rw [ft_tri_interval L hL c]
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  by_cases hw : w = 0
  · have hc0 : c = 0 := by simp [c, hw]
    simp only [hc0, zero_mul, Complex.exp_zero, one_mul]
    have hF : ∀ v ∈ Set.uIcc (-L) 0, HasDerivAt (fun t : ℝ => (t : ℂ) + (t : ℂ) ^ 2 / (2 * L))
        (1 + (v : ℂ) / L) v := by
      intro v _
      have h1 := hasDerivAt_ofReal' v
      have := h1.add ((h1.pow 2).div_const (2 * (L : ℂ)))
      refine this.congr_deriv ?_
      field_simp
      ring
    have hG : ∀ v ∈ Set.uIcc 0 L, HasDerivAt (fun t : ℝ => (t : ℂ) - (t : ℂ) ^ 2 / (2 * L))
        (1 - (v : ℂ) / L) v := by
      intro v _
      have h1 := hasDerivAt_ofReal' v
      have := h1.sub ((h1.pow 2).div_const (2 * (L : ℂ)))
      refine this.congr_deriv ?_
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
        apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG (by
        apply Continuous.intervalIntegrable; fun_prop)]
    simp only [Fej, hw, if_true]
    push_cast
    field_simp
    ring
  · have hc : c ≠ 0 := by
      simp only [c]
      refine mul_ne_zero ?_ Complex.I_ne_zero
      have : (-2 * Real.pi * w) ≠ 0 := by
        have := Real.pi_pos
        intro h
        apply hw
        nlinarith [mul_self_nonneg w, h]
      exact_mod_cast this
    have hF : ∀ v ∈ Set.uIcc (-L) 0, HasDerivAt
        (fun t : ℝ => Complex.exp (c * t) * ((1 - 1 / (c * L)) / c + (t : ℂ) / (c * L)))
        (Complex.exp (c * v) * (1 + (v : ℂ) / L)) v := by
      intro v _
      have h1 := hasDerivAt_ofReal' v
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * t)) (Complex.exp (c * v) * (c * 1)) v :=
        (h1.const_mul c).cexp
      have h3 := (h1.div_const (c * L)).const_add ((1 - 1 / (c * L)) / c)
      have := h2.mul h3
      refine this.congr_deriv ?_
      field_simp
      ring
    have hG : ∀ v ∈ Set.uIcc 0 L, HasDerivAt
        (fun t : ℝ => Complex.exp (c * t) * ((1 + 1 / (c * L)) / c - (t : ℂ) / (c * L)))
        (Complex.exp (c * v) * (1 - (v : ℂ) / L)) v := by
      intro v _
      have h1 := hasDerivAt_ofReal' v
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * t)) (Complex.exp (c * v) * (c * 1)) v :=
        (h1.const_mul c).cexp
      have h3 := (h1.div_const (c * L)).const_sub ((1 + 1 / (c * L)) / c)
      have := h2.mul h3
      refine this.congr_deriv ?_
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
        apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG (by
        apply Continuous.intervalIntegrable; fun_prop)]
    have key : ∀ E1 E2 : ℂ,
        (Complex.exp (c * ((0 : ℝ) : ℂ)) * ((1 - 1 / (c * L)) / c + ((0 : ℝ) : ℂ) / (c * L)) -
          E2 * ((1 - 1 / (c * L)) / c + ((-L : ℝ) : ℂ) / (c * L))) +
        (E1 * ((1 + 1 / (c * L)) / c - ((L : ℝ) : ℂ) / (c * L)) -
          Complex.exp (c * ((0 : ℝ) : ℂ)) * ((1 + 1 / (c * L)) / c - ((0 : ℝ) : ℂ) / (c * L))) =
        (E1 + E2 - 2) / (c ^ 2 * L) := by
      intro E1 E2
      push_cast
      simp only [mul_zero, Complex.exp_zero, one_mul, zero_div, add_zero, sub_zero]
      field_simp
      ring
    rw [key]
    set θ : ℝ := 2 * Real.pi * L * w with hθ
    have e1 : Complex.exp (c * ((L : ℝ) : ℂ)) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      have : c * ((L : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by
        simp only [c, θ]
        push_cast
        ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg]
      push_cast
      ring
    have e2 : Complex.exp (c * ((-L : ℝ) : ℂ)) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      have : c * ((-L : ℝ) : ℂ) = ((θ : ℝ) : ℂ) * Complex.I := by
        simp only [c, θ]
        push_cast
        ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hc2 : c ^ 2 = -((2 * Real.pi * w : ℝ) : ℂ) ^ 2 := by
      simp only [c]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [e1, e2, hc2]
    simp only [Fej, hw, if_false]
    rw [← hθ]
    have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring

end OMA.Pf_mo_245739

namespace OMA.Pf_mo_245739

open MeasureTheory FourierTransform

theorem Fej_even (L x : ℝ) : Fej L (-x) = Fej L x := by
  unfold Fej
  by_cases hx : x = 0
  · simp [hx]
  · have h1 : -x ≠ 0 := neg_ne_zero.mpr hx
    simp only [h1, hx, if_false]
    rw [show 2 * Real.pi * L * -x = -(2 * Real.pi * L * x) by ring, Real.cos_neg, neg_sq]

theorem Fej_nonneg (L : ℝ) (hL : 0 < L) (x : ℝ) : 0 ≤ Fej L x := by
  unfold Fej
  split_ifs with hx
  · exact hL.le
  · apply div_nonneg
    · linarith [Real.cos_le_one (2 * Real.pi * L * x)]
    · have := Real.pi_pos
      positivity

theorem Fej_le_L (L : ℝ) (hL : 0 < L) (x : ℝ) : Fej L x ≤ L := by
  unfold Fej
  split_ifs with hx
  · exact le_rfl
  · have hpi := Real.pi_pos
    have hx2 : 0 < x ^ 2 := by positivity
    have hpos : 0 < 2 * Real.pi ^ 2 * L * x ^ 2 := by positivity
    rw [div_le_iff₀ hpos]
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * L * x)
    nlinarith

theorem Fej_le_tail (L : ℝ) (hL : 0 < L) (x : ℝ) (hx : x ≠ 0) :
    Fej L x ≤ 1 / (Real.pi ^ 2 * L * x ^ 2) := by
  unfold Fej
  simp only [hx, if_false]
  have hpi := Real.pi_pos
  have hx2 : 0 < x ^ 2 := by positivity
  have hpos : 0 < Real.pi ^ 2 * L * x ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith [Real.neg_one_le_cos (2 * Real.pi * L * x)]

theorem Fej_le_decay (L : ℝ) (hL : 0 < L) (x : ℝ) :
    Fej L x ≤ (L + 1 / (Real.pi ^ 2 * L)) * (1 + x ^ 2)⁻¹ := by
  have hpi := Real.pi_pos
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hc : 0 ≤ 1 / (Real.pi ^ 2 * L) := by positivity
  by_cases hx : x = 0
  · simp only [Fej, hx, if_true]
    nlinarith
  · have h1 := Fej_le_L L hL x
    have h2 := Fej_le_tail L hL x hx
    have hx2 : 0 < x ^ 2 := by positivity
    have h3 : Fej L x * x ^ 2 ≤ 1 / (Real.pi ^ 2 * L) := by
      calc Fej L x * x ^ 2 ≤ 1 / (Real.pi ^ 2 * L * x ^ 2) * x ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
        _ = 1 / (Real.pi ^ 2 * L) := by field_simp
    nlinarith

theorem Fej_meas (L : ℝ) : Measurable (Fej L) := by
  unfold Fej
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  fun_prop

theorem Fej_int (L : ℝ) (hL : 0 < L) : Integrable (Fej L) := by
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (L + 1 / (Real.pi ^ 2 * L)))
    (Fej_meas L).aestronglyMeasurable (ae_of_all _ (fun x => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (Fej_nonneg L hL x)]
  exact Fej_le_decay L hL x

theorem ft_Fej (L : ℝ) (hL : 0 < L) :
    𝓕 (fun x => (Fej L x : ℂ)) = fun t => (tri L t : ℂ) := by
  have hinv : 𝓕⁻ (fun t => (tri L t : ℂ)) = fun x => (Fej L x : ℂ) := by
    ext x
    rw [Real.fourierInv_eq_fourier_neg, ft_tri L hL, Fej_even]
  have hft : 𝓕 (fun t => (tri L t : ℂ)) = fun x => (Fej L x : ℂ) := funext (ft_tri L hL)
  rw [← hinv]
  have hc : Continuous (fun t => (tri L t : ℂ)) := by
    have := tri_cont L
    fun_prop
  exact Continuous.fourier_fourierInv_eq hc (tri_int L hL).ofReal
    (by rw [hft]; exact (Fej_int L hL).ofReal)

theorem Fej_integral (L : ℝ) (hL : 0 < L) : ∫ x, Fej L x = 1 := by
  have h := congrFun (ft_Fej L hL) 0
  rw [Real.fourier_real_eq] at h
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul] at h
  rw [integral_complex_ofReal] at h
  have h2 : tri L 0 = 1 := by simp [tri]
  rw [h2] at h
  exact_mod_cast h

def BL (T : ℝ) (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ ∀ t : ℝ, T ≤ |t| → 𝓕 (fun x : ℝ => (f x : ℂ)) t = 0

theorem BL_Fej (L : ℝ) (hL : 0 < L) : BL L (Fej L) := by
  refine ⟨Fej_int L hL, fun t ht => ?_⟩
  rw [ft_Fej L hL]
  show ((tri L t : ℝ) : ℂ) = 0
  rw [Complex.ofReal_eq_zero]
  unfold tri
  apply max_eq_left
  rw [sub_nonpos, le_div_iff₀ hL]
  linarith

theorem BL_mono {T T' : ℝ} {f : ℝ → ℝ} (h : T ≤ T') (hf : BL T f) : BL T' f :=
  ⟨hf.1, fun t ht => hf.2 t (le_trans h ht)⟩

theorem ft_lin (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g) (a b t : ℝ) :
    𝓕 (fun x => ((a * f x + b * g x : ℝ) : ℂ)) t =
      a * 𝓕 (fun x => (f x : ℂ)) t + b * 𝓕 (fun x => (g x : ℂ)) t := by
  simp only [Real.fourier_eq]
  have j1 : Integrable (fun x : ℝ => (f x : ℂ)) := hf.ofReal
  have j2 : Integrable (fun x : ℝ => (g x : ℂ)) := hg.ofReal
  have i1 := (Real.fourierIntegral_convergent_iff (μ := volume) t).2 j1
  have i2 := (Real.fourierIntegral_convergent_iff (μ := volume) t).2 j2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _)
    (i2.const_mul _)]
  congr 1
  ext v
  simp only [Circle.smul_def, smul_eq_mul]
  push_cast
  ring

theorem BL_lin {T : ℝ} {f g : ℝ → ℝ} (hf : BL T f) (hg : BL T g) (a b : ℝ) :
    BL T (fun x => a * f x + b * g x) := by
  refine ⟨(hf.1.const_mul a).add (hg.1.const_mul b), fun t ht => ?_⟩
  rw [ft_lin f g hf.1 hg.1 a b t, hf.2 t ht, hg.2 t ht]
  simp

theorem BL_shift {T : ℝ} {f : ℝ → ℝ} (hf : BL T f) (s : ℝ) :
    BL T (fun x => f (x + s)) := by
  refine ⟨hf.1.comp_add_right s, fun t ht => ?_⟩
  have := VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ ℝ) (fun x => (f x : ℂ)) s
  have h2 := hf.2 t ht
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
    ((fun x => (f x : ℂ)) ∘ fun v => v + s) t = 0
  rw [this]
  change _ • VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
    (fun x => (f x : ℂ)) t = 0
  change _ • 𝓕 (fun x => (f x : ℂ)) t = 0
  rw [h2, smul_zero]

theorem BL_neg {T : ℝ} {f : ℝ → ℝ} (hf : BL T f) : BL T (fun x => f (-x)) := by
  refine ⟨hf.1.comp_neg, fun t ht => ?_⟩
  have h1 := Real.fourierInv_eq_fourier_comp_neg (fun x => (f x : ℂ))
  have h2 : 𝓕 (fun x => (f (-x) : ℂ)) t = 𝓕⁻ (fun x => (f x : ℂ)) t := by
    rw [h1]
  rw [h2, Real.fourierInv_eq_fourier_neg]
  exact hf.2 (-t) (by rwa [abs_neg])

theorem conv_eq (K φ : ℝ → ℝ) :
    (fun x => ∫ y, K y * φ (x - y)) = convolution K φ (ContinuousLinearMap.mul ℝ ℝ) volume := by
  ext x
  simp [convolution]

theorem BL_conv {T : ℝ} {K φ : ℝ → ℝ} (hK : BL T K) (hφ : Integrable φ) :
    BL T (fun x => ∫ y, K y * φ (x - y)) := by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [conv_eq]
    exact hK.1.integrable_convolution _ hφ
  · have hc : (fun x => ((∫ y, K y * φ (x - y) : ℝ) : ℂ)) =
        convolution (fun y => (K y : ℂ)) (fun y => (φ y : ℂ)) (ContinuousLinearMap.mul ℂ ℂ) volume := by
      ext x
      simp only [convolution, ContinuousLinearMap.mul_apply']
      rw [← integral_complex_ofReal]
      push_cast
      rfl
    have j1 : Integrable (fun x : ℝ => (K x : ℂ)) := hK.1.ofReal
    have j2 : Integrable (fun x : ℝ => (φ x : ℂ)) := hφ.ofReal
    rw [hc, Real.fourier_mul_convolution_eq j1 j2, hK.2 t ht, zero_mul]

theorem conv_integral {K φ : ℝ → ℝ} (hK : Integrable K) (hφ : Integrable φ) :
    ∫ x, (∫ y, K y * φ (x - y)) = (∫ x, K x) * ∫ x, φ x := by
  rw [conv_eq, integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hK hφ]
  simp

end OMA.Pf_mo_245739

namespace OMA.Pf_mo_245739

open MeasureTheory FourierTransform

theorem Fej1_pair_lower (y : ℝ) :
    1 / (Real.pi ^ 2 * (|y| + 1 / 2) ^ 2) ≤ Fej 1 y + Fej 1 (y + 1 / 2) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have n1 := Fej_nonneg 1 one_pos y
  have n2 := Fej_nonneg 1 one_pos (y + 1 / 2)
  by_cases hy0 : y = 0
  · subst hy0
    have h1 : Fej 1 0 = 1 := by simp [Fej]
    rw [h1]
    have : 1 / (Real.pi ^ 2 * (|(0 : ℝ)| + 1 / 2) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      simp only [abs_zero, zero_add]
      nlinarith
    linarith
  by_cases hy1 : y + 1 / 2 = 0
  · have h1 : Fej 1 (y + 1 / 2) = 1 := by rw [hy1]; simp [Fej]
    have hy : y = -1 / 2 := by linarith
    rw [h1]
    have : 1 / (Real.pi ^ 2 * (|y| + 1 / 2) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity), hy]
      have ha : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num [abs_of_neg]
      rw [ha]
      nlinarith
    linarith
  have hc : Real.cos (2 * Real.pi * 1 * (y + 1 / 2)) = -Real.cos (2 * Real.pi * 1 * y) := by
    rw [show 2 * Real.pi * 1 * (y + 1 / 2) = 2 * Real.pi * 1 * y + Real.pi by ring,
      Real.cos_add_pi]
  simp only [Fej, hy0, hy1, if_false, hc]
  set co := Real.cos (2 * Real.pi * 1 * y)
  have hco1 : co ≤ 1 := Real.cos_le_one _
  have hco2 : -1 ≤ co := Real.neg_one_le_cos _
  set m := (|y| + 1 / 2) ^ 2
  have hy2 : 0 < y ^ 2 := by positivity
  have hy3 : 0 < (y + 1 / 2) ^ 2 := by positivity
  have hm1 : y ^ 2 ≤ m := by
    simp only [m]
    rw [← sq_abs y]
    nlinarith [abs_nonneg y]
  have hm2 : (y + 1 / 2) ^ 2 ≤ m := by
    simp only [m]
    rw [← sq_abs (y + 1 / 2)]
    have : |y + 1 / 2| ≤ |y| + 1 / 2 := by
      calc |y + 1 / 2| ≤ |y| + |1 / 2| := abs_add_le _ _
        _ = |y| + 1 / 2 := by norm_num
    nlinarith [abs_nonneg (y + 1 / 2)]
  have hm : 0 < m := lt_of_lt_of_le hy2 hm1
  have e1 : (1 - co) / (2 * Real.pi ^ 2 * 1 * m) ≤ (1 - co) / (2 * Real.pi ^ 2 * 1 * y ^ 2) := by
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have e2 : (1 - -co) / (2 * Real.pi ^ 2 * 1 * m) ≤
      (1 - -co) / (2 * Real.pi ^ 2 * 1 * (y + 1 / 2) ^ 2) := by
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have e3 : 1 / (Real.pi ^ 2 * m) = (1 - co) / (2 * Real.pi ^ 2 * 1 * m) +
      (1 - -co) / (2 * Real.pi ^ 2 * 1 * m) := by
    field_simp
    ring
  rw [e3]
  linarith

theorem Fej_le_M (L δ : ℝ) (hL : 0 < L) (hδ : 0 < δ) (y : ℝ) (hy : δ ≤ |y|) :
    Fej L y ≤ (1 + 1 / (2 * δ)) ^ 2 / L * Fej 1 y + (1 + 1 / (2 * δ)) ^ 2 / L * Fej 1 (y + 1 / 2) := by
  have hpi := Real.pi_pos
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, abs_zero] at hy
    linarith
  have h1 := Fej_le_tail L hL y hy0
  have h2 := Fej1_pair_lower y
  set B := (1 + 1 / (2 * δ)) ^ 2 with hB
  have hya : 0 < |y| := abs_pos.2 hy0
  have h3 : |y| + 1 / 2 ≤ (1 + 1 / (2 * δ)) * |y| := by
    have : 1 / 2 ≤ 1 / (2 * δ) * |y| := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith
    linarith
  have h4 : (|y| + 1 / 2) ^ 2 ≤ B * y ^ 2 := by
    rw [hB, ← sq_abs y, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h3 2
  have hy2 : 0 < y ^ 2 := by positivity
  have hm : 0 < (|y| + 1 / 2) ^ 2 := by positivity
  have h5 : 1 / (Real.pi ^ 2 * L * y ^ 2) ≤ B / L * (1 / (Real.pi ^ 2 * (|y| + 1 / 2) ^ 2)) := by
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < Real.pi ^ 2 * L := by positivity
    nlinarith
  have hBL : 0 ≤ B / L := by positivity
  calc Fej L y ≤ 1 / (Real.pi ^ 2 * L * y ^ 2) := h1
    _ ≤ B / L * (1 / (Real.pi ^ 2 * (|y| + 1 / 2) ^ 2)) := h5
    _ ≤ B / L * (Fej 1 y + Fej 1 (y + 1 / 2)) := mul_le_mul_of_nonneg_left h2 hBL
    _ = B / L * Fej 1 y + B / L * Fej 1 (y + 1 / 2) := by ring

noncomputable def phiU (δ z : ℝ) : ℝ :=
  Set.indicator (Set.Ici (-δ)) (fun z => Real.exp δ * Real.exp (-z)) z

noncomputable def psiL (δ z : ℝ) : ℝ :=
  Set.indicator (Set.Ioi δ) (fun z => Real.exp (-δ) * Real.exp (-z)) z

theorem phiU_nonneg (δ z : ℝ) : 0 ≤ phiU δ z := by
  unfold phiU
  apply Set.indicator_nonneg
  intro z _
  positivity

theorem psiL_nonneg (δ z : ℝ) : 0 ≤ psiL δ z := by
  unfold psiL
  apply Set.indicator_nonneg
  intro z _
  positivity

theorem phiU_le (δ z : ℝ) : phiU δ z ≤ Real.exp δ * Real.exp δ := by
  unfold phiU
  by_cases hz : z ∈ Set.Ici (-δ)
  · rw [Set.indicator_of_mem hz]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos δ).le
    apply Real.exp_le_exp.2
    simp only [Set.mem_Ici] at hz
    linarith
  · rw [Set.indicator_of_notMem hz]
    positivity

theorem psiL_le (δ z : ℝ) (hδ : 0 ≤ δ) : psiL δ z ≤ 1 := by
  unfold psiL
  by_cases hz : z ∈ Set.Ioi δ
  · rw [Set.indicator_of_mem hz, ← Real.exp_add]
    apply Real.exp_le_one_iff.2
    simp only [Set.mem_Ioi] at hz
    linarith
  · rw [Set.indicator_of_notMem hz]
    norm_num

theorem phiU_meas (δ : ℝ) : Measurable (phiU δ) := by
  unfold phiU
  exact (measurable_const.mul (Real.measurable_exp.comp measurable_neg)).indicator measurableSet_Ici

theorem psiL_meas (δ : ℝ) : Measurable (psiL δ) := by
  unfold psiL
  exact (measurable_const.mul (Real.measurable_exp.comp measurable_neg)).indicator measurableSet_Ioi

theorem expneg_intOn (a : ℝ) : IntegrableOn (fun z : ℝ => Real.exp (-z)) (Set.Ioi a) := by
  have := exp_neg_integrableOn_Ioi a (b := 1) one_pos
  simpa using this

theorem phiU_int (δ : ℝ) : Integrable (phiU δ) := by
  unfold phiU
  apply IntegrableOn.integrable_indicator _ measurableSet_Ici
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (expneg_intOn (-δ)).const_mul _

theorem psiL_int (δ : ℝ) : Integrable (psiL δ) := by
  unfold psiL
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
  exact (expneg_intOn δ).const_mul _

theorem phiU_integral (δ : ℝ) : ∫ z, phiU δ z = Real.exp δ * Real.exp δ := by
  unfold phiU
  rw [integral_indicator measurableSet_Ici, integral_const_mul, integral_Ici_eq_integral_Ioi,
    integral_exp_neg_Ioi, neg_neg]

theorem psiL_integral (δ : ℝ) : ∫ z, psiL δ z = Real.exp (-δ) * Real.exp (-δ) := by
  unfold psiL
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_neg_Ioi]

theorem rampC_nonneg (x : ℝ) : 0 ≤ rampC x := by
  unfold rampC
  apply Set.indicator_nonneg
  intro z _
  positivity

theorem rampO_nonneg (x : ℝ) : 0 ≤ rampO x := by
  unfold rampO
  apply Set.indicator_nonneg
  intro z _
  positivity

theorem phiU_ge (δ x y : ℝ) (hy : |y| ≤ δ) : rampC x ≤ phiU δ (x - y) := by
  by_cases hx : 0 ≤ x
  · have hxy : -δ ≤ x - y := by linarith [le_abs_self y]
    unfold rampC phiU
    rw [Set.indicator_of_mem (Set.mem_Ici.2 hx), Set.indicator_of_mem (Set.mem_Ici.2 hxy),
      ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith [neg_abs_le y]
  · unfold rampC
    rw [Set.indicator_of_notMem (by simpa using hx)]
    exact phiU_nonneg δ _

theorem psiL_le_g (δ x y : ℝ) (hy : |y| ≤ δ) : psiL δ (x - y) ≤ rampO x := by
  by_cases h : δ < x - y
  · have hx : 0 < x := by linarith [neg_abs_le y]
    unfold rampO psiL
    rw [Set.indicator_of_mem (Set.mem_Ioi.2 h), Set.indicator_of_mem (Set.mem_Ioi.2 hx),
      ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith [le_abs_self y]
  · unfold psiL
    rw [Set.indicator_of_notMem (by simpa using h)]
    exact rampO_nonneg x

end OMA.Pf_mo_245739

namespace OMA.Pf_mo_245739

open MeasureTheory FourierTransform

theorem part_one (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, ∃ fm fp : ℝ → ℝ, Sand rampO rampC ε T fm fp := by
  set η := min ε 1 / 8 with hη_def
  have hη0 : 0 < η := by
    simp only [hη_def]
    have : 0 < min ε 1 := lt_min hε one_pos
    linarith
  have hη1 : η ≤ 1 / 8 := by
    simp only [hη_def]
    have : min ε 1 ≤ 1 := min_le_right _ _
    linarith
  have hηε : η ≤ ε / 8 := by
    simp only [hη_def]
    have : min ε 1 ≤ ε := min_le_left _ _
    linarith
  set δ := Real.log (1 + η) / 2 with hδ_def
  have hδ : 0 < δ := by
    have : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
    simp only [hδ_def]
    linarith
  have hexp : Real.exp δ * Real.exp δ = 1 + η := by
    rw [← Real.exp_add, show δ + δ = Real.log (1 + η) by simp only [hδ_def]; ring,
      Real.exp_log (by linarith)]
  have hexpn : Real.exp (-δ) * Real.exp (-δ) = 1 / (1 + η) := by
    rw [← Real.exp_add, show -δ + -δ = -Real.log (1 + η) by simp only [hδ_def]; ring,
      Real.exp_neg, Real.exp_log (by linarith), one_div]
  set B := (1 + 1 / (2 * δ)) ^ 2 with hB_def
  have hB : 0 < B := by positivity
  set L := 2 * B / η + 1 with hL_def
  have hL1 : 1 ≤ L := by
    have : 0 ≤ 2 * B / η := by positivity
    simp only [hL_def]
    linarith
  have hL : 0 < L := by linarith
  set A := B / L with hA_def
  have hA0 : 0 < A := by positivity
  have hA : 2 * A < η := by
    simp only [hA_def]
    rw [← mul_div_assoc, div_lt_iff₀ hL]
    simp only [hL_def]
    rw [mul_add, mul_div_assoc', mul_comm η (2 * B), mul_div_assoc, div_self hη0.ne']
    linarith
  set K : ℝ → ℝ := Fej L with hK_def
  set M : ℝ → ℝ := fun y => A * Fej 1 y + A * Fej 1 (y + 1 / 2) with hM_def
  have hBLK : BL L K := BL_Fej L hL
  have hBLM : BL L M :=
    BL_mono hL1 (BL_lin (BL_Fej 1 one_pos) (BL_shift (BL_Fej 1 one_pos) (1 / 2)) A A)
  have hKM : BL L (fun y => K y - M y) := by
    have := BL_lin hBLK hBLM 1 (-1)
    have e : (fun y => 1 * K y + -1 * M y) = (fun y => K y - M y) := by
      funext y
      ring
    rw [e] at this
    exact this
  have hKint : ∫ y, K y = 1 := Fej_integral L hL
  have hMint : ∫ y, M y = 2 * A := by
    simp only [hM_def]
    have i1 : Integrable (fun y => A * Fej 1 y) := (Fej_int 1 one_pos).const_mul A
    have i2 : Integrable (fun y => A * Fej 1 (y + 1 / 2)) :=
      ((Fej_int 1 one_pos).comp_add_right (1 / 2)).const_mul A
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_add_right_eq_self (fun y => Fej 1 y) (1 / 2), Fej_integral 1 one_pos]
    ring
  have hMnn : ∀ y, 0 ≤ M y := by
    intro y
    simp only [hM_def]
    have := Fej_nonneg 1 one_pos y
    have := Fej_nonneg 1 one_pos (y + 1 / 2)
    positivity
  have hKnn : ∀ y, 0 ≤ K y := fun y => Fej_nonneg L hL y
  have hKM_le : ∀ y, δ ≤ |y| → K y ≤ M y := by
    intro y hy
    have := Fej_le_M L δ hL hδ y hy
    simp only [hK_def, hM_def, hA_def, hB_def]
    exact this
  have h12A : 0 < 1 - 2 * A := by linarith
  set c := 1 / (1 - 2 * A) with hc_def
  have hc : 0 < c := by positivity
  have hfm := BL_conv hKM (psiL_int δ)
  have hfp0 := BL_conv hBLK (phiU_int δ)
  have hfp : BL L (fun x => c * ∫ y, K y * phiU δ (x - y)) := by
    have := BL_lin hfp0 hfp0 c 0
    have e : (fun x => c * (∫ y, K y * phiU δ (x - y)) + 0 * (∫ y, K y * phiU δ (x - y))) =
        (fun x => c * ∫ y, K y * phiU δ (x - y)) := by
      funext x
      ring
    rw [e] at this
    exact this
  have Ifm : ∫ x, (∫ y, (K y - M y) * psiL δ (x - y)) = (1 - 2 * A) * (1 / (1 + η)) := by
    rw [conv_integral hKM.1 (psiL_int δ), integral_sub hBLK.1 hBLM.1, hKint, hMint,
      psiL_integral, hexpn]
  have Ifp : ∫ x, c * (∫ y, K y * phiU δ (x - y)) = c * (1 + η) := by
    rw [integral_const_mul, conv_integral hBLK.1 (phiU_int δ), hKint, phiU_integral, hexp,
      one_mul]
  refine ⟨L, fun x => ∫ y, (K y - M y) * psiL δ (x - y),
    fun x => c * ∫ y, K y * phiU δ (x - y), ?_⟩
  unfold Sand
  refine ⟨hfm.1, hfp.1, hfm.2, hfp.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have j1 : Integrable (fun y => (K y - M y) * psiL δ (x - y)) := by
      refine hKM.1.mul_bdd ((psiL_meas δ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (c := 1) (ae_of_all _ (fun y => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (psiL_nonneg δ _)]
      exact psiL_le δ _ hδ.le
    have j2 : Integrable (fun y => rampO x * K y) := hBLK.1.const_mul _
    have hle : ∫ y, (K y - M y) * psiL δ (x - y) ≤ ∫ y, rampO x * K y := by
      apply integral_mono j1 j2
      intro y
      simp only
      by_cases hy : δ ≤ |y|
      · have h1 := hKM_le y hy
        have h2 := psiL_nonneg δ (x - y)
        have h3 := rampO_nonneg x
        have h4 := hKnn y
        have : (K y - M y) * psiL δ (x - y) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) h2
        have : 0 ≤ rampO x * K y := mul_nonneg h3 h4
        linarith
      · replace hy := not_le.mp hy
        have h1 := psiL_le_g δ x y hy.le
        have h2 := psiL_nonneg δ (x - y)
        have h4 := hKnn y
        have h5 := hMnn y
        nlinarith
    rw [integral_const_mul, hKint, mul_one] at hle
    exact hle
  · intro x
    have j1 : Integrable (fun y => rampC x * (K y - M y)) := hKM.1.const_mul _
    have j2 : Integrable (fun y => K y * phiU δ (x - y)) := by
      refine hBLK.1.mul_bdd ((phiU_meas δ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (c := Real.exp δ * Real.exp δ) (ae_of_all _ (fun y => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (phiU_nonneg δ _)]
      exact phiU_le δ _
    have hle : ∫ y, rampC x * (K y - M y) ≤ ∫ y, K y * phiU δ (x - y) := by
      apply integral_mono j1 j2
      intro y
      simp only
      by_cases hy : δ ≤ |y|
      · have h1 := hKM_le y hy
        have h2 := phiU_nonneg δ (x - y)
        have h3 := rampC_nonneg x
        have h4 := hKnn y
        have : rampC x * (K y - M y) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos h3 (by linarith)
        have : 0 ≤ K y * phiU δ (x - y) := mul_nonneg h4 h2
        linarith
      · replace hy := not_le.mp hy
        have h1 := phiU_ge δ x y hy.le
        have h3 := rampC_nonneg x
        have h4 := hKnn y
        have h5 := hMnn y
        nlinarith
    rw [integral_const_mul, integral_sub hBLK.1 hBLM.1, hKint, hMint] at hle
    have : rampC x = c * (rampC x * (1 - 2 * A)) := by
      simp only [hc_def]
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hle hc.le
  · show 1 - ε < ∫ x, (∫ y, (K y - M y) * psiL δ (x - y))
    rw [Ifm]
    rw [mul_one_div, lt_div_iff₀ (by linarith)]
    nlinarith
  · show ∫ x, (∫ y, (K y - M y) * psiL δ (x - y)) < ∫ x, c * (∫ y, K y * phiU δ (x - y))
    rw [Ifm, Ifp]
    simp only [hc_def]
    rw [mul_one_div, one_div_mul_eq_div, div_lt_div_iff₀ (by linarith) h12A]
    nlinarith
  · show ∫ x, c * (∫ y, K y * phiU δ (x - y)) < 1 + ε
    rw [Ifp]
    simp only [hc_def]
    rw [one_div_mul_eq_div, div_lt_iff₀ h12A]
    nlinarith

theorem rampO_neg (x : ℝ) : rampO (-x) = mirO x := by
  unfold rampO mirO
  by_cases hx : x < 0
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 (by linarith)), Set.indicator_of_mem (Set.mem_Iio.2 hx),
      neg_neg]
  · rw [Set.indicator_of_notMem (by simp only [Set.mem_Ioi]; linarith),
      Set.indicator_of_notMem (by simpa using hx)]

theorem rampC_neg (x : ℝ) : rampC (-x) = mirC x := by
  unfold rampC mirC
  by_cases hx : x ≤ 0
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 (by linarith)), Set.indicator_of_mem (Set.mem_Iic.2 hx),
      neg_neg]
  · rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici]; linarith),
      Set.indicator_of_notMem (by simpa using hx)]

theorem part_two (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, ∃ fm fp : ℝ → ℝ, Sand mirO mirC ε T fm fp := by
  obtain ⟨T, fm, fp, h⟩ := part_one ε hε
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have b1 := BL_neg (⟨h1, h3⟩ : BL T fm)
  have b2 := BL_neg (⟨h2, h4⟩ : BL T fp)
  have i1 : ∫ x, fm (-x) = ∫ x, fm x := integral_neg_eq_self fm volume
  have i2 : ∫ x, fp (-x) = ∫ x, fp x := integral_neg_eq_self fp volume
  refine ⟨T, fun x => fm (-x), fun x => fp (-x), ?_⟩
  unfold Sand
  refine ⟨b1.1, b2.1, b1.2, b2.2, fun x => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · rw [← rampO_neg]
    exact h5 (-x)
  · rw [← rampC_neg]
    exact h6 (-x)
  · rw [i1]
    exact h7
  · rw [i1, i2]
    exact h8
  · rw [i2]
    exact h9

theorem final : ∀ ε : ℝ, 0 < ε →
    (∃ T : ℝ, ∃ fm fp : ℝ → ℝ, Sand rampO rampC ε T fm fp) ∧
    (∃ T : ℝ, ∃ fm fp : ℝ → ℝ, Sand mirO mirC ε T fm fp) :=
  fun ε hε => ⟨part_one ε hε, part_two ε hε⟩

end OMA.Pf_mo_245739

namespace OMA.Pf_mo_245739

open MeasureTheory FourierTransform OMA.S_mo_245739

theorem one_zero (x : ℝ) : oneSidedExp 0 x = rampO x := by
  unfold oneSidedExp rampO
  rcases lt_trichotomy x 0 with h | h | h
  · rw [if_pos h, Set.indicator_of_notMem (by simp only [Set.mem_Ioi]; linarith)]
  · subst h
    simp
  · rw [if_neg (by linarith), if_neg h.ne', Set.indicator_of_mem (Set.mem_Ioi.2 h)]

theorem one_one (x : ℝ) : oneSidedExp 1 x = rampC x := by
  unfold oneSidedExp rampC
  rcases lt_trichotomy x 0 with h | h | h
  · rw [if_pos h, Set.indicator_of_notMem (by simp only [Set.mem_Ici]; linarith)]
  · subst h
    simp
  · rw [if_neg (by linarith), if_neg h.ne', Set.indicator_of_mem (Set.mem_Ici.2 h.le)]

theorem widen {lo up : ℝ → ℝ} {ε : ℝ}
    (h : ∃ T : ℝ, ∃ fm fp : ℝ → ℝ, Sand lo up ε T fm fp) :
    HasBandLimitedSandwich lo up ε := by
  obtain ⟨T, fm, fp, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hT : T ≤ max T 1 := le_max_left _ _
  exact ⟨max T 1, lt_of_lt_of_le one_pos (le_max_right _ _), fm, fp,
    ⟨h1, fun t ht => h3 t (hT.trans ht)⟩, ⟨h2, fun t ht => h4 t (hT.trans ht)⟩,
    h5, h6, h7, h8, h9⟩

end OMA.Pf_mo_245739

open OMA.S_mo_245739 OMA.Pf_mo_245739 in
theorem OMA.solution : type_of% @OMA.S_mo_245739.main := by
  intro ε hε
  have e3 : (fun x => oneSidedExp 0 (-x)) = mirO := by
    funext x
    rw [one_zero, rampO_neg]
  have e4 : (fun x => oneSidedExp 1 (-x)) = mirC := by
    funext x
    rw [one_one, rampC_neg]
  rw [e3, e4, funext one_zero, funext one_one]
  exact ⟨widen (part_one ε hε), widen (part_two ε hε)⟩
