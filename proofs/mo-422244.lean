import OMAStatements.S_mo_422244

namespace OMA.Mo422244Helpers

open OMA.S_mo_422244 Filter

private noncomputable def phase (κ : ℝ) : ℂ := Complex.I * (κ : ℂ)

private noncomputable def wave (κ r : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ))

private lemma wave_eq (κ r : ℝ) :
    wave κ r = Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ)) := rfl

private noncomputable def factor (κ : ℝ) (b : ℂ) (r : ℝ) : ℂ :=
  phase κ - b / (r : ℂ)

private lemma cast_ne {r : ℝ} (hr : 0 < r) : (r : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hr.ne'

private lemma pi_ne : (Real.pi : ℂ) ≠ 0 := cast_ne Real.pi_pos

private lemma cast_deriv (r : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
  simpa using (hasDerivAt_id r).ofReal_comp

private lemma wave_deriv (κ r : ℝ) :
    HasDerivAt (wave κ) (phase κ * wave κ r) r := by
  have h : HasDerivAt (fun x : ℝ => ((κ * x : ℝ) : ℂ)) (κ : ℂ) r := by
    simpa using ((hasDerivAt_id r).const_mul κ).ofReal_comp
  change HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * ((κ * x : ℝ) : ℂ)))
    (Complex.I * (κ : ℂ) * Complex.exp (Complex.I * ((κ * r : ℝ) : ℂ))) r
  simpa [mul_comm] using (h.const_mul Complex.I).cexp

private lemma wave_norm (κ r : ℝ) : ‖wave κ r‖ = 1 := by
  simpa only [wave, mul_comm Complex.I] using Complex.norm_exp_ofReal_mul_I (κ * r)

private lemma factor_deriv (κ : ℝ) (b : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (factor κ b) (b / (r : ℂ) ^ 2) r := by
  have h := (hasDerivAt_const r (phase κ)).sub
    (((cast_deriv r).inv (cast_ne hr)).const_mul b)
  change HasDerivAt (fun x : ℝ => phase κ - b * (x : ℂ)⁻¹) _ r at h
  unfold factor
  simpa only [div_eq_mul_inv, neg_mul, mul_neg, one_mul, sub_neg_eq_add, zero_add]
    using h

private lemma second_deriv (κ : ℝ) (b : ℂ) {f : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : HasDerivAt f (factor κ b r * f r) r) :
    HasDerivAt (fun x => factor κ b x * f x)
      ((factor κ b r ^ 2 + b / (r : ℂ) ^ 2) * f r) r := by
  have h := (factor_deriv κ b hr).mul hf
  change HasDerivAt (fun x => factor κ b x * f x) _ r at h
  convert h using 1
  ring

private lemma radial (κ : ℝ) (b : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (factor κ b r ^ 2 + b / (r : ℂ) ^ 2) * z +
      (2 * b / (r : ℂ)) * (factor κ b r * z) + ((κ ^ 2 : ℝ) : ℂ) * z =
      (b * (1 - b) / (r : ℂ) ^ 2) * z := by
  have hk : ((κ ^ 2 : ℝ) : ℂ) = -(phase κ ^ 2) := by
    simp [phase, mul_pow, Complex.I_sq]
  rw [hk]
  unfold factor
  field_simp [cast_ne hr]
  ring

private lemma green3_deriv (κ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (green3D κ) (factor κ 1 r * green3D κ r) r := by
  have hd : HasDerivAt (fun x : ℝ => 4 * (Real.pi : ℂ) * (x : ℂ))
      (4 * (Real.pi : ℂ)) r := by
    simpa only [mul_one] using (cast_deriv r).const_mul (4 * (Real.pi : ℂ))
  have h := (wave_deriv κ r).div hd
    (mul_ne_zero (mul_ne_zero (by norm_num) pi_ne) (cast_ne hr))
  change HasDerivAt (green3D κ) _ r at h
  convert h using 1
  simp only [factor, green3D, ← wave_eq]
  field_simp [cast_ne hr, pi_ne]

private lemma far_deriv (κ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (green2DFar κ c) (factor κ (1 / 2) r * green2DFar κ c r) r := by
  have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := cast_ne (Real.sqrt_pos.mpr hr)
  have hs2 : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by
    exact_mod_cast Real.sq_sqrt hr.le
  have h := ((wave_deriv κ r).const_mul c).div
    (Real.hasDerivAt_sqrt hr.ne').ofReal_comp hs
  change HasDerivAt (green2DFar κ c) _ r at h
  convert h using 1
  simp only [factor, green2DFar, ← wave_eq]
  push_cast
  rw [← hs2]
  field_simp [hs]

private lemma decay {f : ℝ → ℂ} (A : ℝ)
    (h : ∀ r : ℝ, 0 < r → ‖f r‖ = A * r⁻¹) : Tendsto f atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hc : Tendsto (fun _ : ℝ => A) atTop (nhds A) := tendsto_const_nhds
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have ht : Tendsto (fun r : ℝ => A * r⁻¹) atTop (nhds 0) := by
    simpa only [mul_zero] using hc.mul hi
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (h r hr).symm

private lemma far_weighted (κ' κ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ((Real.sqrt r : ℝ) : ℂ) *
        (factor κ' (1 / 2) r * green2DFar κ' c r - phase κ * green2DFar κ' c r) =
      (phase κ' - phase κ - (1 / 2 : ℂ) / (r : ℂ)) * c * wave κ' r := by
  have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := cast_ne (Real.sqrt_pos.mpr hr)
  simp only [factor, green2DFar, ← wave_eq]
  field_simp [hs, cast_ne hr]
  ring

private lemma harmonic_bounds (m : ℕ) : 0 ≤ harmonicNum m ∧ harmonicNum m ≤ (m : ℝ) := by
  induction m with
  | zero => simp [harmonicNum]
  | succ m ih =>
    rw [harmonicNum, Nat.cast_succ]
    have hpos : 0 < (m : ℝ) + 1 := by positivity
    have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ⟨add_nonneg ih.1 (by positivity), add_le_add ih.2 hle⟩

private lemma bessel_bound (m : ℕ) : |besselJ0Coeff m| ≤ 1 / (4 : ℝ) ^ m := by
  induction m with
  | zero => simp [besselJ0Coeff]
  | succ m ih =>
    simp only [besselJ0Coeff, abs_div, abs_neg]
    have hm_pos : (0 : ℝ) < 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [abs_of_pos hm_pos]
    have hm_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have h4_le : (4 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by linarith
    calc
      |besselJ0Coeff m| / (4 * ((m + 1 : ℕ) : ℝ) ^ 2)
        ≤ |besselJ0Coeff m| / 4 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h4_le
      _ ≤ (1 / (4 : ℝ) ^ m) / 4 := div_le_div_of_nonneg_right ih (by norm_num)
      _ = 1 / (4 : ℝ) ^ (m + 1) := by ring

end OMA.Mo422244Helpers

open OMA.S_mo_422244 OMA.Mo422244Helpers Filter in
theorem OMA.solution : type_of% @OMA.S_mo_422244.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro κ
    refine ⟨fun r => factor κ 1 r * green3D κ r,
      fun r => (factor κ 1 r ^ 2 + 1 / (r : ℂ) ^ 2) * green3D κ r, ?_, ?_, ?_⟩
    · intro r hr
      have h := green3_deriv κ hr
      refine ⟨h, second_deriv κ 1 hr h, ?_⟩
      simpa using radial κ 1 hr (green3D κ r)
    · have hcont : ContinuousAt (fun r : ℝ => (1 - phase κ * (r : ℂ)) * wave κ r) 0 := by
        unfold wave
        fun_prop
      have ht : Tendsto (fun r : ℝ => (1 - phase κ * (r : ℂ)) * wave κ r)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa [wave] using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hrC := cast_ne (Set.mem_Ioi.mp hr)
      simp only [factor, green3D, ← wave_eq, Complex.ofReal_pow]
      field_simp [hrC, pi_ne]
      ring
    · refine decay (4 * Real.pi)⁻¹ (fun r hr => ?_)
      have he : (r : ℂ) * (factor κ 1 r * green3D κ r - phase κ * green3D κ r) =
          -(wave κ r / (4 * (Real.pi : ℂ) * (r : ℂ))) := by
        simp only [factor, green3D, ← wave_eq]
        field_simp [cast_ne hr, pi_ne]
        ring
      change ‖(r : ℂ) * (factor κ 1 r * green3D κ r - phase κ * green3D κ r)‖ = _
      rw [he, norm_neg, norm_div, wave_norm, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_of_nonneg hr.le]
      simp [div_eq_mul_inv, mul_inv_rev, mul_comm]
  · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    intro κ c hc
    refine ⟨fun r => factor κ (1 / 2) r * green2DFar κ c r,
      fun r => (factor κ (1 / 2) r ^ 2 + (1 / 2) / (r : ℂ) ^ 2) * green2DFar κ c r, ?_⟩
    intro r hr
    have h := far_deriv κ c hr
    refine ⟨h, second_deriv κ (1 / 2) hr h, ?_, ?_⟩
    · have hcoef : (1 / 2 : ℂ) * (1 - 1 / 2) / (r : ℂ) ^ 2 =
          1 / (4 * ((r ^ 2 : ℝ) : ℂ)) := by
        push_cast
        field_simp [cast_ne hr]
        ring
      have hrad := radial κ (1 / 2) hr (green2DFar κ c r)
      rw [hcoef] at hrad
      norm_num at hrad ⊢
      exact hrad
    · have hcoef : (1 / 2 : ℂ) * (1 - 1 / 2) / (r : ℂ) ^ 2 ≠ 0 := by
        apply div_ne_zero _ (pow_ne_zero 2 (cast_ne hr))
        norm_num
      have hf : green2DFar κ c r ≠ 0 :=
        div_ne_zero (mul_ne_zero hc (Complex.exp_ne_zero _)) (cast_ne (Real.sqrt_pos.mpr hr))
      have hrad := radial κ (1 / 2) hr (green2DFar κ c r)
      have hn := mul_ne_zero hcoef hf
      rw [← hrad] at hn
      norm_num at hn ⊢
      exact hn
  · refine ⟨?_, ?_⟩
    · intro r hr
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := (Real.hasDerivAt_log hr.ne').neg.div_const (2 * Real.pi)
        change HasDerivAt green2DLaplace _ r at h
        convert h using 1
        field_simp [Real.pi_ne_zero, hr.ne']
      · have hd : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) r := by
          simpa using (hasDerivAt_id r).const_mul (2 * Real.pi)
        have hne : 2 * Real.pi * r ≠ 0 := by positivity
        have h := ((hasDerivAt_const r (1 : ℝ)).div hd hne).neg
        change HasDerivAt (fun x : ℝ => -(1 / (2 * Real.pi * x))) _ r at h
        convert h using 1
        field_simp [Real.pi_ne_zero, hr.ne']
        ring
      · field_simp [Real.pi_ne_zero, hr.ne']
        ring
      · field_simp [Real.pi_ne_zero, hr.ne']
    · intro κ γ r hκ hr
      refine ⟨-(1 / (2 * (Real.pi : ℂ) * (r : ℂ))), ?_, ?_⟩
      · have hkr : κ * r / 2 ≠ 0 := by positivity
        have hl : HasDerivAt (fun x : ℝ => κ * x / 2) (κ / 2) r := by
          simpa using ((hasDerivAt_id r).const_mul κ).div_const 2
        have hlog := (Real.hasDerivAt_log (x := κ * r / 2) hkr).comp r hl
        have he : (κ * r / 2)⁻¹ * (κ / 2) = r⁻¹ := by
          field_simp [hκ.ne', hr.ne']
        rw [he] at hlog
        have hreal := (hlog.add_const γ).const_mul (2 / Real.pi)
        have h := ((hreal.ofReal_comp.const_mul Complex.I).const_add 1).const_mul (Complex.I / 4)
        change HasDerivAt (hankelLead2D κ γ) _ r at h
        convert h using 1
        push_cast
        field_simp [pi_ne, cast_ne hr]
        ring_nf
        simp [Complex.I_sq]
      · field_simp [pi_ne, cast_ne hr]
  · intro m
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨?_, ?_, bessel_bound m, ?_⟩
    · simp only [besselJ0Coeff]
      push_cast
      field_simp [hm]
      ring
    · simp only [neumannS0Coeff, harmonicNum, besselJ0Coeff]
      push_cast
      field_simp [hm]
      ring
    · simp only [neumannS0Coeff, abs_mul, abs_neg, abs_of_nonneg (harmonic_bounds m).1]
      calc
        |besselJ0Coeff m| * harmonicNum m
          ≤ (1 / (4 : ℝ) ^ m) * (m : ℝ) :=
            mul_le_mul (bessel_bound m) (harmonic_bounds m).2
              (harmonic_bounds m).1 (by positivity)
        _ = (m : ℝ) / (4 : ℝ) ^ m := by ring
  · intro κ c hκ
    refine ⟨fun r => factor κ (1 / 2) r * green2DFar κ c r,
      fun r => factor (-κ) (1 / 2) r * green2DFar (-κ) c r, ?_, ?_, ?_⟩
    · exact fun r hr => ⟨far_deriv κ c hr, far_deriv (-κ) c hr⟩
    · refine decay (‖c‖ / 2) (fun r hr => ?_)
      change ‖((Real.sqrt r : ℝ) : ℂ) *
        (factor κ (1 / 2) r * green2DFar κ c r - phase κ * green2DFar κ c r)‖ = _
      rw [far_weighted κ κ c hr, sub_self, zero_sub, norm_mul, norm_mul, wave_norm,
        mul_one, norm_neg, norm_div, norm_div, norm_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg hr.le]
      ring
    · intro _
      refine ⟨1, by norm_num, fun r hr => ?_⟩
      have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr
      let z := phase (-κ) - phase κ - (1 / 2 : ℂ) / (r : ℂ)
      have hcast : (1 / 2 : ℂ) / (r : ℂ) = (((1 / 2 : ℝ) / r : ℝ) : ℂ) := by
        push_cast
        rfl
      have him : z.im = -2 * κ := by
        unfold z
        rw [hcast]
        simp [phase, Complex.sub_im]
        ring
      have hnorm := Complex.abs_im_le_norm z
      rw [him, abs_of_neg (by linarith : -2 * κ < 0)] at hnorm
      change κ * ‖c‖ ≤ ‖((Real.sqrt r : ℝ) : ℂ) *
        (factor (-κ) (1 / 2) r * green2DFar (-κ) c r - phase κ * green2DFar (-κ) c r)‖
      rw [far_weighted (-κ) κ c hrpos, norm_mul, norm_mul, wave_norm, mul_one]
      exact mul_le_mul_of_nonneg_right (show κ ≤ ‖z‖ by linarith) (norm_nonneg c)
