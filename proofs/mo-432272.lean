import OMAStatements.S_mo_432272

noncomputable section
open MeasureTheory Set
namespace HelfgottVariation

def candidate (x : ℝ) : ℝ := max 0 (1 / max (1/2 : ℝ) |x| - 1)
def tent (x : ℝ) : ℝ := max 0 (1 - 2 * |x|)

theorem candidate_even (x : ℝ) : candidate (-x) = candidate x := by
  simp [candidate]

theorem candidate_nonneg (x : ℝ) : 0 ≤ candidate x := le_max_left _ _

theorem candidate_plateau {x : ℝ} (hx : |x| ≤ 1/2) : candidate x = 1 := by
  rw [candidate, max_eq_left hx]
  norm_num

theorem candidate_outside {x : ℝ} (hx : 1 ≤ |x|) : candidate x = 0 := by
  rw [candidate, max_eq_right (by linarith : 1/2 ≤ |x|), max_eq_left]
  exact sub_nonpos.mpr ((div_le_iff₀ (by linarith : 0 < |x|)).mpr (by linarith))

theorem candidate_continuous : Continuous candidate := by
  have hd : ∀ x : ℝ, max (1/2 : ℝ) |x| ≠ 0 := fun x =>
    ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _))
  unfold candidate
  fun_prop (disch := exact hd _)

theorem candidate_compact : HasCompactSupport candidate := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (α := ℝ) (a := -1) (b := 1))
  intro x hx
  by_contra h
  have ha : 1 ≤ |x| := by
    have hn : ¬ |x| ≤ 1 := fun he => h (abs_le.mp he)
    linarith
  exact hx (candidate_outside ha)

theorem physical_conditions :
    (∀ x, candidate (-x) = candidate x) ∧ (∀ x, 0 ≤ candidate x) ∧
    (∀ x ∈ Icc (-(1/2:ℝ)) (1/2), 1 ≤ candidate x) ∧
    Integrable candidate ∧ MemLp candidate 2 ∧ candidate 0 = 1 :=
  ⟨candidate_even, candidate_nonneg, fun _ hx => (candidate_plateau (abs_le.mpr hx)).ge,
   candidate_continuous.integrable_of_hasCompactSupport candidate_compact,
   candidate_continuous.memLp_of_hasCompactSupport candidate_compact,
   candidate_plateau (by norm_num)⟩

private theorem moment_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x * candidate x = (tent (x-1/2) - tent (x+1/2))/2 := by
  have right : tent (x+1/2) = 0 := by
    rw [tent, abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  rw [right, sub_zero]
  by_cases hs : x ≤ 1/2
  · rw [candidate_plateau (by rwa [abs_of_nonneg hx]), tent,
        abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  · have hpos : 0 < x := by linarith
    rw [tent, abs_of_nonneg (by linarith)]
    by_cases hl : x ≤ 1
    · rw [max_eq_right (by linarith), candidate, abs_of_nonneg hx,
          max_eq_right (by linarith : (1/2 : ℝ) ≤ x),
          max_eq_right (sub_nonneg.mpr ((le_div_iff₀ hpos).mpr (by linarith)))]
      field_simp
      ring
    · rw [candidate_outside (by rw [abs_of_nonneg hx]; linarith),
          max_eq_left (by linarith)]
      ring

theorem moment_identity (x : ℝ) :
    x * candidate x = (tent (x-1/2) - tent (x+1/2))/2 := by
  rcases le_or_gt 0 x with hx | hx
  · exact moment_nonneg hx
  · have h := moment_nonneg (x := -x) (by linarith)
    have he (t : ℝ) : tent (-t) = tent t := by simp [tent]
    rw [candidate_even, show -x - 1/2 = -(x+1/2) by ring, he,
        show -x + 1/2 = -(x-1/2) by ring, he] at h
    linarith

open FourierTransform OMA.S_mo_432272

theorem spectrum_hasDerivAt (s : ℝ) :
    HasDerivAt (spectrum candidate)
      (𝓕 (fun x : ℝ => -(Real.pi : ℂ) * Complex.I *
          ((tent (x-1/2) : ℂ) - (tent (x+1/2) : ℂ))) s) s := by
  have cf : Continuous (fun x : ℝ => (candidate x : ℂ)) :=
    Complex.continuous_ofReal.comp candidate_continuous
  have hf : HasCompactSupport (fun x : ℝ => (candidate x : ℂ)) :=
    HasCompactSupport.comp_left candidate_compact Complex.ofReal_zero
  have cm : Continuous (fun x : ℝ => x • (candidate x : ℂ)) := continuous_id.smul cf
  have hm : HasCompactSupport (fun x : ℝ => x • (candidate x : ℂ)) :=
    HasCompactSupport.smul_left (f := fun x : ℝ => x) hf
  have equiv : (fun x : ℝ => (-2 * Real.pi * Complex.I * x) • (candidate x : ℂ)) =
      (fun x : ℝ => -(Real.pi : ℂ) * Complex.I *
        ((tent (x-1/2) : ℂ) - (tent (x+1/2) : ℂ))) := by
    funext x
    have h := congrArg (fun a : ℝ => (a : ℂ)) (moment_identity x)
    push_cast at h
    simp only [smul_eq_mul]
    linear_combination (-2 * (Real.pi : ℂ) * Complex.I) * h
  have hd := Real.hasDerivAt_fourier (cf.integrable_of_hasCompactSupport hf)
    (cm.integrable_of_hasCompactSupport hm) s
  rw [equiv] at hd
  exact hd

end HelfgottVariation
end

noncomputable section
open MeasureTheory Set FourierTransform
open scoped Convolution Real
namespace HelfgottVariation

def window : ℝ → ℂ := (Icc (-(1/4:ℝ)) (1/4)).indicator (fun _ => 1)

theorem window_integrable : Integrable window := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact integrableOn_const isCompact_Icc.measure_ne_top

theorem window_convolution (x : ℝ) :
    (window ⋆[ContinuousLinearMap.mul ℂ ℂ] window) x = (tent x : ℂ) / 2 := by
  rw [MeasureTheory.convolution_def]
  let lo : ℝ := max (-(1/4:ℝ)) (x-1/4)
  let hi : ℝ := min (1/4:ℝ) (x+1/4)
  have combine : (fun t : ℝ => ContinuousLinearMap.mul ℂ ℂ (window t) (window (x-t))) =
      (Icc lo hi).indicator (fun _ => (1 : ℂ)) := by
    funext t
    simp only [ContinuousLinearMap.mul_apply', window, indicator_apply, mem_Icc, lo, hi,
      max_le_iff, le_min_iff]
    split_ifs <;> norm_num <;> grind
  rw [combine, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
  have length : max (hi-lo) 0 = tent x / 2 := by
    dsimp [lo,hi,tent]
    rw [abs_eq_max_neg]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  rw [length]
  simp [Complex.real_smul]

theorem spectrum_scale (c : ℂ) (f : ℝ → ℂ) (s : ℝ) :
    𝓕 (fun x => c * f x) s = c * (𝓕 f s) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

theorem fourier_window (s : ℝ) :
    𝓕 window s = (Real.sinc (Real.pi*s/2) : ℂ)/2 := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hcut : (fun x : ℝ => Complex.exp (↑(-2*Real.pi*x*s) * Complex.I) • window x) =
      (Icc (-(1/4:ℝ)) (1/4)).indicator
        (fun x : ℝ => Complex.exp (↑(-2*Real.pi*x*s) * Complex.I)) := by
    funext x
    by_cases hx : x ∈ Icc (-(1/4:ℝ)) (1/4) <;> simp only [window, indicator_apply, if_true, if_false, hx, smul_eq_mul, mul_zero, mul_one]
  rw [hcut, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hz : s = 0
  · subst s
    norm_num
  let c : ℝ := -2*Real.pi*s
  have hc : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hz
  have hin : (fun x : ℝ => Complex.exp (↑(-2*Real.pi*x*s) * Complex.I)) =
      (fun x : ℝ => (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)) (x*c)) := by
    funext x
    dsimp [c]
    ring_nf
  rw [hin, intervalIntegral.integral_comp_mul_right (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)) hc]
  have hleft : -(1/4:ℝ)*c = -((1/4:ℝ)*c) := by ring
  rw [hleft, integral_exp_mul_I_eq_sinc]
  have harg : (1/4:ℝ)*c = -(Real.pi*s/2) := by dsimp [c]; ring
  simp only [harg, Real.sinc_neg, Complex.real_smul, Complex.ofReal_inv, neg_div,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  dsimp [c]
  push_cast
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hz
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hsC, hpiC]
  <;> ring

theorem fourier_tent (s : ℝ) :
    (𝓕 (fun x : ℝ => (tent x : ℂ)) s) = (Real.sinc (Real.pi*s/2) : ℂ)^2 / 2 := by
  have h : (fun x : ℝ => (tent x : ℂ)) =
      fun x => (2 : ℂ) * (window ⋆[ContinuousLinearMap.mul ℂ ℂ] window) x := by
    funext x
    rw [window_convolution]
    ring
  rw [h, spectrum_scale, Real.fourier_mul_convolution_eq window_integrable window_integrable,
    fourier_window]
  ring

end HelfgottVariation
end

noncomputable section
open MeasureTheory Set FourierTransform
open scoped Real
namespace HelfgottVariation

def phase (s x : ℝ) : ℂ := Complex.exp ((-2 * Real.pi * x * s : ℝ) * Complex.I)

theorem norm_phase (s x : ℝ) : ‖phase s x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_continuous (s : ℝ) : Continuous (phase s) := by unfold phase; fun_prop

theorem fourier_phase (f : ℝ → ℂ) (s : ℝ) :
    𝓕 f s = ∫ x, phase s x * f x := Real.fourier_real_eq_integral_exp_smul f s

theorem phase_integrable (f : ℝ → ℂ) (hf : Integrable f) (s : ℝ) :
    Integrable (fun x => phase s x * f x) := by
  apply (integrable_norm_iff (((phase_continuous s).aestronglyMeasurable.mul hf.aestronglyMeasurable))).mp
  simpa only [Pi.mul_apply, norm_mul, norm_phase, one_mul] using hf.norm

theorem fourier_difference {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (s : ℝ) :
    𝓕 (fun x => f x - g x) s = 𝓕 f s - 𝓕 g s := by
  simp only [fourier_phase,mul_sub]
  exact integral_sub (phase_integrable _ hf s) (phase_integrable _ hg s)

theorem fourier_shift (f : ℝ → ℂ) (a s : ℝ) :
    𝓕 (fun x => f (x+a)) s = Complex.exp ((2*Real.pi*(a*s) : ℝ)*Complex.I) * 𝓕 f s := by
  have hr (g : ℝ → ℂ) : 𝓕 g s = Fourier.fourierIntegral Real.fourierChar volume g s := by
    rw [Real.fourier_real_eq, Fourier.fourierIntegral_def]
  rw [hr, hr]
  exact congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume f a) s

theorem tent_integrable : Integrable (fun x : ℝ => (tent x : ℂ)) := by
  have hf : Continuous (fun x : ℝ => (tent x : ℂ)) := by unfold tent; fun_prop
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (α := ℝ) (a := -1) (b := 1))
  intro x hx
  by_contra hn
  have h : 1 ≤ |x| := le_of_not_ge (fun he => hn (abs_le.mp he))
  apply hx
  simp only [tent, max_eq_left (by linarith : 1-2*|x| ≤ 0),Complex.ofReal_zero]

theorem spectrum_velocity (s : ℝ) :
    HasDerivAt (OMA.S_mo_432272.spectrum candidate)
      (((-Real.pi * Real.sin (Real.pi*s) * Real.sinc (Real.pi*s/2)^2 : ℝ) : ℂ)) s := by
  have hd := spectrum_hasDerivAt s
  have hminus : Integrable (fun x : ℝ => (tent (x-1/2) : ℂ)) := by
    simpa only [sub_eq_add_neg] using tent_integrable.comp_add_right (-(1/2 : ℝ))
  have hplus : Integrable (fun x : ℝ => (tent (x+1/2) : ℂ)) :=
    tent_integrable.comp_add_right (1/2 : ℝ)
  have fm := fourier_shift (fun x : ℝ => (tent x : ℂ)) (-(1/2 : ℝ)) s
  have fp := fourier_shift (fun x : ℝ => (tent x : ℂ)) (1/2 : ℝ) s
  simp only [← sub_eq_add_neg] at fm
  rw [spectrum_scale, fourier_difference hminus hplus, fm, fp, fourier_tent] at hd
  have am : 2*Real.pi*(-(1/2)*s) = -(Real.pi*s) := by ring
  have ap : 2*Real.pi*(1/2*s) = Real.pi*s := by ring
  rw [am, ap] at hd
  simp only [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos] at hd
  convert hd using 1
  push_cast
  ring_nf
  simp [Complex.I_sq]

end HelfgottVariation
end

noncomputable section
open MeasureTheory Set FourierTransform
open scoped Real
namespace HelfgottVariation

def modWindow (s x : ℝ) : ℂ := phase s x * window x

theorem modWindow_norm (s x : ℝ) :
    ‖modWindow s x‖ = (Icc (-(1/4:ℝ)) (1/4)).indicator (fun _ => (1:ℝ)) x := by
  by_cases h : x ∈ Icc (-(1/4:ℝ)) (1/4) <;>
    simp only [modWindow,norm_mul,norm_phase,one_mul,window,indicator_apply,h,if_true,if_false,norm_zero,norm_one]

theorem modWindow_lp (s : ℝ) : MemLp (modWindow s) 2
    (volume.restrict (Ioc (-(1/2:ℝ)) (1/2))) := by
  refine MemLp.of_bound ?_ 1 ?_
  · apply (phase_continuous s).aestronglyMeasurable.mul
    exact (stronglyMeasurable_const.indicator measurableSet_Icc).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [modWindow_norm, indicator_apply]; split_ifs <;> norm_num

theorem window_zero_off {x : ℝ} (hx : x ∉ Ioc (-(1/2:ℝ)) (1/2)) : window x = 0 := by
  apply indicator_of_notMem
  intro h
  exact hx ⟨lt_of_lt_of_le (by norm_num : -(1/2:ℝ) < -(1/4:ℝ)) h.1,
    le_trans h.2 (by norm_num)⟩

theorem window_coefficient (s : ℝ) (n : ℤ) :
    fourierCoeffOn (by norm_num : -(1/2:ℝ) < 1/2) (modWindow s) n = 𝓕 window (s + n) := by
  rw [fourierCoeffOn_eq_integral, fourier_phase,
    intervalIntegral.integral_of_le (by norm_num)]
  have len : (1/2:ℝ) - -(1/2) = 1 := by norm_num
  simp only [fourier_coe_apply, len, Complex.ofReal_one, div_one, one_smul, smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-(1/2:ℝ)) (1/2))
      (f := fun x => phase (s+(n:ℝ)) x * window x) (by
        intro x hx; rw [window_zero_off hx, mul_zero])]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  simp only [modWindow,phase,← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem modWindow_mass (s : ℝ) :
    (∫ x in -(1/2:ℝ)..1/2, ‖modWindow s x‖^2) = 1/2 := by
  rw [intervalIntegral.integral_of_le (by norm_num),
      setIntegral_eq_integral_of_forall_compl_eq_zero (by
        intro x hx
        simp only [modWindow, window_zero_off hx, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow])]
  have h : (fun x => ‖modWindow s x‖^2) =
      (Icc (-(1/4:ℝ)) (1/4)).indicator (fun _ => (1 : ℝ)) := by
    funext x
    rw [modWindow_norm, indicator_apply]
    split_ifs <;> norm_num
  rw [h, integral_indicator measurableSet_Icc, setIntegral_const,Real.volume_real_Icc]
  norm_num

theorem sinc_periodization (s : ℝ) :
    HasSum (fun n : ℤ => Real.sinc (Real.pi*(s+n)/2)^2) 2 := by
  have h := hasSum_sq_fourierCoeffOn (by norm_num : -(1/2:ℝ) < 1/2) (modWindow_lp s)
  rw [modWindow_mass s] at h
  simp only [window_coefficient, fourier_window, norm_div, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_ofNat] at h
  have h4 := h.mul_left 4
  have con : 4 * ((1/2 - -(1/2):ℝ))⁻¹ • (1/2:ℝ) = 2 := by norm_num [smul_eq_mul]
  rw [con] at h4
  have fun_eq : (fun i : ℤ => 4 * (|Real.sinc (Real.pi*(s+i)/2)| / 2)^2) =
      fun i : ℤ => Real.sinc (Real.pi*(s+i)/2)^2 := by
    funext i
    rw [div_pow, sq_abs]
    ring
  rw [fun_eq] at h4
  exact h4

end HelfgottVariation
end

noncomputable section
open MeasureTheory Set Finset
open scoped Real
namespace HelfgottVariation

def speed (x : ℝ) := Real.pi * |Real.sin (Real.pi*x)| * Real.sinc (Real.pi*x/2)^2

theorem speed_continuous : Continuous speed := by
  unfold speed
  fun_prop

theorem speed_nonneg (x : ℝ) : 0 ≤ speed x := by unfold speed; positivity

theorem norm_velocity (x : ℝ) : ‖deriv (OMA.S_mo_432272.spectrum candidate) x‖ = speed x := by
  rw [(spectrum_velocity x).deriv,Complex.norm_real,Real.norm_eq_abs]
  simp [speed,abs_mul,abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (sq_nonneg (Real.sinc (Real.pi*x/2)))]

theorem finite_speed (s : ℝ) (A : Finset ℤ) :
    ∑ k ∈ A, speed (s+k) ≤ Real.pi * |Real.sin (Real.pi*s)| * 2 := by
  have hz (k : ℤ) : |Real.sin (Real.pi*(s+k))| = |Real.sin (Real.pi*s)| := by
    rw [show Real.pi*(s+k) = Real.pi*s+k*Real.pi by ring, Real.sin_add_int_mul_pi, abs_mul]
    simp
  simp only [speed,hz,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := sinc_periodization s
  exact (h.summable.sum_le_tsum A (fun k _ => sq_nonneg _)).trans_eq h.tsum_eq

theorem single_period_integral :
    (∫ x in (0:ℝ)..1, Real.pi * |Real.sin (Real.pi*x)| * 2) = 4 := by
  have hpos (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : 0 ≤ Real.sin (Real.pi*x) := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
      (by nlinarith [hx.2,Real.pi_pos])
  calc
    _ = ∫ x in (0:ℝ)..1, (2*Real.pi) * Real.sin (x*Real.pi) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [abs_of_nonneg (hpos x hx),mul_comm x Real.pi]
      ring
    _ = 4 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_right Real.sin Real.pi_ne_zero, integral_sin]
      simp [smul_eq_mul]
      field_simp
      norm_num

theorem grid_variation (m : ℤ) (n : ℕ) :
    (∫ x in (m:ℝ)..(m+n:ℝ), speed x) ≤ 4 := by
  let shift : ℕ ↪ ℤ := ⟨fun j => m+j,fun a b h => by simpa using h⟩
  let A := (Finset.range n).map shift
  have step (x : ℝ) :
      ∑ j ∈ Finset.range n, speed (x + (m+(j:ℤ):ℤ)) ≤ Real.pi * |Real.sin (Real.pi*x)| * 2 := by
    have hshift (j : ℕ) : shift j = m+j := rfl
    simpa only [A,Finset.sum_map,hshift] using finite_speed x A
  have hi (j : ℕ) : IntervalIntegrable (fun x : ℝ => speed (x + (m+(j:ℤ):ℤ))) volume 0 1 :=
    (speed_continuous.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x : ℝ => ∑ j ∈ Finset.range n, speed (x + (m+(j:ℤ):ℤ))) volume 0 1 :=
    (continuous_finsetSum _ (fun j _ => speed_continuous.comp (continuous_id.add continuous_const))).intervalIntegrable _ _
  have hc : Continuous (fun x : ℝ => Real.pi * |Real.sin (Real.pi*x)| * 2) := by fun_prop
  have hs := intervalIntegral.integral_mono zero_le_one hj (hc.intervalIntegrable _ _) step
  rw [single_period_integral, intervalIntegral.integral_finsetSum (fun j _ => hi j)] at hs
  simp only [intervalIntegral.integral_comp_add_right, zero_add, Int.cast_add, Int.cast_natCast] at hs
  have hjoint := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := speed) (a := fun j : ℕ => (m:ℝ)+j)
    (n := n) (fun _ _ => speed_continuous.intervalIntegrable _ _)
  have hsum : (∫ x in (m:ℝ)..(m+n:ℝ), speed x) =
      ∑ j ∈ Finset.range n, ∫ x in ((m:ℝ)+j)..(1+((m:ℝ)+j)), speed x := by
    simpa only [Nat.cast_zero, add_zero, Nat.cast_add,Nat.cast_one, add_comm, add_left_comm,
      add_assoc] using hjoint.symm
  exact hsum.trans_le hs

theorem candidate_variation : OMA.S_mo_432272.VariationAtMost (OMA.S_mo_432272.spectrum candidate) 4 := by
  intro u hu n
  have hf : Differentiable ℝ (OMA.S_mo_432272.spectrum candidate) := fun x =>
    (spectrum_velocity x).differentiableAt
  calc
    _ ≤ ∑ j ∈ Finset.range n, ∫ x in u j..u (j+1), speed x := by
      apply Finset.sum_le_sum
      intro j hj
      apply norm_sub_le_integral_of_norm_deriv_le_of_le (hu (by omega)) hf.continuous.continuousOn hf.differentiableOn
      · exact Filter.Eventually.of_forall fun x _ => (norm_velocity x).le
      · exact speed_continuous.intervalIntegrable _ _
    _ = ∫ x in u 0..u n, speed x :=
      intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => speed_continuous.intervalIntegrable _ _)
    _ ≤ 4 := by
      let m := ⌊u 0⌋
      obtain ⟨k, hk⟩ := exists_nat_ge (u n - (m:ℝ))
      exact (intervalIntegral.integral_mono_interval (Int.floor_le (u 0)) (hu (Nat.zero_le _))
        (by linarith : u n ≤ (m:ℝ) + k) (Filter.Eventually.of_forall speed_nonneg)
        (speed_continuous.intervalIntegrable _ _)).trans (grid_variation m k)

end HelfgottVariation
end

noncomputable section
open MeasureTheory Set FourierTransform Filter
open scoped Real Topology
namespace HelfgottVariation

def primitive (x : ℝ) := (2*Real.cos (Real.pi*x) - Real.cos (Real.pi*x)^2)/Real.pi^2
def oscillatory (x : ℝ) := -2*Real.sin (Real.pi*x)*(1-Real.cos (Real.pi*x))/Real.pi
def remainder (x : ℝ) : ℂ := (OMA.S_mo_432272.spectrum candidate) x - ((primitive x/x^2 : ℝ) : ℂ)

theorem primitive_bound (x : ℝ) : |primitive x| ≤ 1 := by
  rw [primitive, abs_div, abs_of_pos (sq_pos_of_pos Real.pi_pos), div_le_one (sq_pos_of_pos Real.pi_pos), abs_le]
  have hc := Real.abs_cos_le_one (Real.pi*x)
  rw [abs_le] at hc
  constructor <;> nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3), mul_nonneg (sub_nonneg.mpr hc.2) (by linarith : 0 ≤ 1+Real.cos (Real.pi*x)),sq_nonneg (Real.cos (Real.pi*x))]

theorem primitive_deriv (x : ℝ) : HasDerivAt primitive (oscillatory x) x := by
  have ht := (Real.hasDerivAt_cos (Real.pi*x)).comp x (hasDerivAt_const_mul Real.pi)
  have h := (((ht.const_mul 2).sub (ht.pow 2)).div_const (Real.pi^2))
  apply h.congr_deriv
  dsimp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
  unfold oscillatory
  field_simp [Real.pi_ne_zero]
  ring

theorem oscillatory_velocity {x : ℝ} (hx : x ≠ 0) :
    -Real.pi*Real.sin (Real.pi*x)*Real.sinc (Real.pi*x/2)^2 = oscillatory x / x^2 := by
  have h := Real.cos_two_mul_eq_one_sub (Real.pi*x/2)
  rw [show 2*(Real.pi*x/2) = Real.pi*x by ring] at h
  rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero Real.pi_ne_zero hx) (by norm_num)), oscillatory, h]
  field_simp [Real.pi_ne_zero,hx]
  ring

theorem remainder_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt remainder (((2*primitive x/x^3 : ℝ) : ℂ)) x := by
  have h := ((primitive_deriv x).fun_div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 hx)).ofReal_comp
  have hg := spectrum_velocity x
  rw [oscillatory_velocity hx] at hg
  have hr := hg.sub h
  apply hr.congr_deriv
  simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one, ← Complex.ofReal_sub, Complex.ofReal_inj]
  field_simp [hx]
  ring

theorem majorant_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => -1/t^2) (2/x^3) x := by
  have h := (hasDerivAt_const x (-1:ℝ)).fun_div ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 hx)
  apply h.congr_deriv
  simp only [Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
  field_simp [hx]
  ring

theorem remainder_difference {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖remainder b-remainder a‖ ≤ -1/b^2 - (-1/a^2) := by
  have pos : ∀ x ∈ Icc a b, 0 < x := fun _ hx => ha.trans_le hx.1
  have hc : ContinuousOn (fun x : ℝ => 2/x^3) (Icc a b) :=
    continuousOn_const.div (continuous_id.pow 3).continuousOn (fun x hx => pow_ne_zero _ (pos x hx).ne')
  have hi := ContinuousOn.intervalIntegrable_of_Icc hab hc (μ := volume)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun x : ℝ => 2/x^3) (f := fun x : ℝ => -1/x^2)
    (fun x hx => majorant_deriv (pos x ((uIcc_of_le hab) ▸ hx)).ne') hi]
  apply norm_sub_le_integral_of_norm_deriv_le_of_le hab
  · exact fun x hx => (remainder_deriv (pos x hx).ne').continuousAt.continuousWithinAt
  · exact fun x hx => (remainder_deriv (ha.trans hx.1).ne').differentiableAt.differentiableWithinAt
  · apply Eventually.of_forall
    intro x hx
    rw [(remainder_deriv (ha.trans hx.1).ne').deriv,Complex.norm_real,Real.norm_eq_abs,
      abs_div,abs_mul,abs_of_pos (pow_pos (ha.trans hx.1) 3),abs_of_pos (by norm_num : 0 < (2:ℝ))]
    exact div_le_div_of_nonneg_right (by nlinarith [primitive_bound x]) (pow_nonneg (ha.trans hx.1).le 3)
  · exact hi

theorem spectrum_even (x : ℝ) : (OMA.S_mo_432272.spectrum candidate) (-x) = (OMA.S_mo_432272.spectrum candidate) x := by
  unfold OMA.S_mo_432272.spectrum
  rw [fourier_phase, fourier_phase]
  calc _ = ∫ t : ℝ, phase x (-t) * (candidate (-t) : ℂ) := by
        congr 1
        funext t
        rw [candidate_even, phase, phase]
        ring_nf
       _ = _ := integral_neg_eq_self (fun t : ℝ => phase x t * (candidate t : ℂ)) volume

theorem spectral_decay_pos {a : ℝ} (ha : 0 < a) : ‖(OMA.S_mo_432272.spectrum candidate) a‖ ≤ 2/a^2 := by
  have invlim : Tendsto (fun x : ℝ => 1/x^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have plim : Tendsto (fun x : ℝ => primitive x/x^2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ invlim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simpa [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hx)] using
      div_le_div_of_nonneg_right (primitive_bound x) (sq_nonneg x)
  have glim : Tendsto (OMA.S_mo_432272.spectrum candidate) atTop (𝓝 0) := (Real.zero_at_infty_fourier _).mono_left atTop_le_cocompact
  have rlim : Tendsto remainder atTop (𝓝 0) := by
    unfold remainder
    simpa only [Function.comp_apply, Complex.ofReal_zero, sub_zero] using glim.sub (Complex.continuous_ofReal.continuousAt.tendsto.comp plim)
  have lb : ‖remainder a‖ ≤ 1/a^2 := by
    have hl := (rlim.sub_const (remainder a)).norm
    have hr := invlim.neg.sub_const (-1/a^2)
    have hh := le_of_tendsto_of_tendsto hl hr (by
      filter_upwards [eventually_ge_atTop a] with b hb
      simpa only [neg_div] using remainder_difference ha hb)
    simpa [neg_div,one_div] using hh
  have hp : ‖((primitive a/a^2 : ℝ) : ℂ)‖ ≤ 1/a^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos ha)]
    exact div_le_div_of_nonneg_right (primitive_bound a) (sq_nonneg a)
  have hg : (OMA.S_mo_432272.spectrum candidate) a = remainder a + ((primitive a/a^2 : ℝ) : ℂ) := by simp [remainder]
  rw [hg]
  exact (norm_add_le _ _).trans ((add_le_add lb hp).trans_eq (by ring))

end HelfgottVariation
end

noncomputable section
open MeasureTheory Set FourierTransform
namespace HelfgottVariation

theorem frequency_conditions : Integrable (OMA.S_mo_432272.spectrum candidate) ∧ MemLp (OMA.S_mo_432272.spectrum candidate) 2 := by
  let K : ℝ := ∫ x : ℝ, ‖(candidate x : ℂ)‖
  have hk : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  have uniform (s : ℝ) : ‖(OMA.S_mo_432272.spectrum candidate) s‖ ≤ K := by
    unfold OMA.S_mo_432272.spectrum
    rw [fourier_phase]
    simpa only [norm_mul, norm_phase,one_mul, K] using
      (norm_integral_le_integral_norm (fun x : ℝ => phase s x * (candidate x : ℂ)))
  have bound (s : ℝ) : ‖(OMA.S_mo_432272.spectrum candidate) s‖ ≤ (2*K+2)*(1+s^2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    by_cases hs : |s| ≤ 1
    · have hsq : s^2 ≤ 1 := by nlinarith [sq_abs s, mul_nonneg (by linarith : 0 ≤ 1-|s|) (by positivity : 0 ≤ 1+|s|)]
      nlinarith [uniform s, mul_nonneg (norm_nonneg ((OMA.S_mo_432272.spectrum candidate) s)) (sub_nonneg.mpr hsq)]
    · have ha : 0 < |s| := lt_trans zero_lt_one (lt_of_not_ge hs)
      have eqg : (OMA.S_mo_432272.spectrum candidate) |s| = (OMA.S_mo_432272.spectrum candidate) s := by
        rcases le_or_gt 0 s with h|h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h,spectrum_even]
      have ht := spectral_decay_pos ha
      rw [eqg, sq_abs, le_div_iff₀ (by nlinarith [sq_pos_of_pos ha,sq_abs s])] at ht
      nlinarith [uniform s]
  have cg : Continuous (OMA.S_mo_432272.spectrum candidate) := continuous_iff_continuousAt.mpr fun x => (spectrum_velocity x).continuousAt
  have hi : Integrable (OMA.S_mo_432272.spectrum candidate) := ((integrable_inv_one_add_sq).const_mul (2*K+2)).mono' cg.aestronglyMeasurable
      (Filter.Eventually.of_forall bound)
  refine ⟨hi,(memLp_two_iff_integrable_sq_norm cg.aestronglyMeasurable).mpr ?_⟩
  apply (hi.norm.const_mul K).mono' (cg.norm.pow 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (uniform x) (norm_nonneg _)

theorem candidate_admissible : OMA.S_mo_432272.Admissible candidate :=
  ⟨physical_conditions.1, physical_conditions.2.1, physical_conditions.2.2.1,
    physical_conditions.2.2.2.1, physical_conditions.2.2.2.2.1, frequency_conditions⟩

theorem normalized_attainment :
    ∃ f : ℝ → ℝ, Continuous f ∧ OMA.S_mo_432272.Admissible f ∧ f 0 = 1 ∧
    OMA.S_mo_432272.VariationAtMost (OMA.S_mo_432272.spectrum f) 4 :=
  ⟨candidate,candidate_continuous,candidate_admissible,physical_conditions.2.2.2.2.2,candidate_variation⟩

end HelfgottVariation
end

noncomputable section
open MeasureTheory Set FourierTransform Finset
open scoped Real ComplexConjugate
namespace HelfgottVariation

def charTerm (j : ℕ) (x : ℝ) : ℂ := (-phase 1 x)^j
def kernelSum (N : ℕ) (x : ℝ) : ℂ := ∑ j ∈ range N, charTerm j x
def mass (N : ℕ) (x : ℝ) : ℝ := ‖kernelSum N x‖^2
def testMass (N : ℕ) (x : ℝ) : ℝ := (1-(phase 1 x).re)*mass N x

theorem phase_add (s t x : ℝ) : phase (s+t) x = phase s x * phase t x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_neg (s x : ℝ) : conj (phase s x) = phase (-s) x := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem term_eq (j : ℕ) (x : ℝ) : charTerm j x = (-1:ℂ)^j * phase j x := by
  induction j with
  | zero => simp [charTerm,phase]
  | succ j h =>
    rw [Nat.cast_succ, phase_add, pow_succ]
    calc charTerm (j+1) x = charTerm j x * (-phase 1 x) := pow_succ _ _
         _ = _ := by rw [h]; ring

theorem pair_eq (j l : ℕ) (x : ℝ) :
    charTerm j x * conj (charTerm l x) = (-1:ℂ)^j * (-1:ℂ)^l * phase ((j:ℝ)-l) x := by
  rw [term_eq,term_eq,map_mul,map_pow,map_neg,map_one,phase_neg,sub_eq_add_neg,phase_add]
  ring

theorem mass_expand (N : ℕ) (x : ℝ) : (mass N x : ℂ) =
    ∑ l ∈ range N, ∑ j ∈ range N, (-1:ℂ)^j*(-1:ℂ)^l*phase ((j:ℝ)-l) x := by
  simp only [← pair_eq, mass, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold kernelSum
  simp only [map_sum, Finset.mul_sum, Finset.sum_mul]

theorem char_continuous (j : ℕ) : Continuous (charTerm j) := (phase_continuous 1).neg.pow j

theorem kernel_continuous (N : ℕ) : Continuous (kernelSum N) :=
  continuous_finsetSum _ (fun i _ => char_continuous i)

theorem mass_continuous (N : ℕ) : Continuous (mass N) := (kernel_continuous N).norm.pow 2

theorem test_continuous (N : ℕ) : Continuous (testMass N) :=
  (continuous_const.sub (Complex.continuous_re.comp (phase_continuous 1))).mul (mass_continuous N)

theorem integral_pair (j l : ℕ) :
    (∫ x in (-1:ℝ)..1, phase ((j:ℝ)-l) x) = if j=l then (2:ℂ) else 0 := by
  by_cases he : j=l
  · subst l
    norm_num [phase]
  rw [if_neg he]
  let c : ℂ := ((j:ℂ)-l)*(-(2*(Real.pi:ℂ)*Complex.I))
  have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he)) (by dsimp; simp [Real.pi_ne_zero])
  have harg : (fun x : ℝ => phase ((j:ℝ)-l) x) = fun x : ℝ => Complex.exp (c*x) := by
    funext x
    unfold phase c
    congr 1
    push_cast
    ring
  have expc : Complex.exp c = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I ((l:ℤ)-j) using 2
    dsimp [c]
    push_cast
    ring
  rw [harg,integral_exp_mul_complex hc]
  simp [expc, Complex.exp_neg]

theorem kernel_mass (N : ℕ) :
    (∫ x in (-1:ℝ)..1, mass N x) = 2*N := by
  have hi (j l : ℕ) : IntervalIntegrable
      (fun x : ℝ => (-1:ℂ)^j*(-1:ℂ)^l*phase ((j:ℝ)-l) x) volume (-1) 1 :=
    (continuous_const.mul (phase_continuous _)).intervalIntegrable _ _
  have hs (l : ℕ) : IntervalIntegrable
      (fun x : ℝ => ∑ j ∈ range N, (-1:ℂ)^j*(-1:ℂ)^l*phase ((j:ℝ)-l) x) volume (-1) 1 :=
    (continuous_finsetSum _ (fun j _ => continuous_const.mul (phase_continuous _))).intervalIntegrable _ _
  have inter : Complex.ofReal (∫ x in (-1:ℝ)..1, mass N x) = ∫ x in (-1:ℝ)..1, (mass N x : ℂ) := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), integral_complex_ofReal]
  apply Complex.ofReal_injective
  rw [inter]
  simp_rw [mass_expand]
  rw [intervalIntegral.integral_finsetSum (fun l _ => hs l)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => hi j _)]
  simp_rw [intervalIntegral.integral_const_mul,integral_pair]
  have pw (l : ℕ) : (-1:ℂ)^l * (-1:ℂ)^l = 1 := by rw [← mul_pow]; norm_num
  simp [mul_ite,pw,mul_comm]
  calc _ = ∑ _j ∈ range N, (2:ℂ) := Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)
       _ = _ := by simp

theorem phase_re (x : ℝ) : (phase 1 x).re = Real.cos (2*Real.pi*x) := by
  have e (a : ℝ) : (Complex.exp ((a:ℂ)*Complex.I)).re = Real.cos a := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  unfold phase
  rw [e]
  simp

theorem test_nonneg (N : ℕ) (x : ℝ) : 0 ≤ testMass N x := by
  unfold testMass mass
  exact mul_nonneg (sub_nonneg.mpr (by rw [phase_re]; exact Real.cos_le_one _)) (sq_nonneg _)

theorem geom_product_bound (N : ℕ) (x : ℝ) : ‖1+phase 1 x‖ * ‖kernelSum N x‖ ≤ 2 := by
  have h := geom_sum_mul (-phase 1 x) N
  have hprod : (1+phase 1 x)*kernelSum N x = 1-(-phase 1 x)^N := by
    unfold kernelSum charTerm
    linear_combination -h
  rw [← norm_mul,hprod]
  simpa only [norm_one,norm_pow,norm_neg,norm_phase,one_pow,one_add_one_eq_two] using norm_sub_le (1:ℂ) ((-phase 1 x)^N)

theorem norm_one_add_phase (x : ℝ) : ‖1+phase 1 x‖^2 = 2*(1+(phase 1 x).re) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add]
  have h : Complex.normSq (phase 1 x) = 1 := by rw [Complex.normSq_eq_norm_sq,norm_phase]; norm_num
  simp [h]
  <;> ring

theorem test_mass_lower (N : ℕ) (x : ℝ) : 2*mass N x - 2 ≤ testMass N x := by
  have hp := geom_product_bound N x
  have hsq : (‖1+phase 1 x‖*‖kernelSum N x‖)^2 ≤ 2^2 :=
    pow_le_pow_left₀ (by positivity) hp 2
  rw [mul_pow,norm_one_add_phase] at hsq
  unfold mass testMass
  dsimp [mass]
  linarith

end HelfgottVariation
end

noncomputable section
open Set MeasureTheory
namespace HelfgottVariation

theorem norm_one_add_cos (x : ℝ) : ‖1 + phase 1 x‖ = 2*|Real.cos (Real.pi*x)| := by
  have h := norm_one_add_phase x
  rw [phase_re, show 2*Real.pi*x = 2*(Real.pi*x) by ring, Real.cos_two_mul] at h
  nlinarith [sq_abs (Real.cos (Real.pi*x)),norm_nonneg (1+phase 1 x),abs_nonneg (Real.cos (Real.pi*x)),
    sq_nonneg (‖1+phase 1 x‖-2*|Real.cos (Real.pi*x)|)]

theorem boundary_bound {h : ℝ} (hl : 1 < h) (hu : h < 2) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ (N : ℕ) (y : ℝ), h/2 ≤ |y| → |y| ≤ 1 → 2*mass N y ≤ C := by
  let c := -2 * Real.cos (Real.pi*(h/2))
  have hcos : Real.cos (Real.pi*(h/2)) < 0 := by
    have ht := Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi/2) (y := Real.pi*(h/2))
      (by positivity) (by nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr hu)])
      (by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hl)])
    rwa [Real.cos_pi_div_two] at ht
  have cp : 0 < c := by dsimp [c]; linarith
  refine ⟨max 2 (2*(2/c)^2), le_max_left _ _, ?_⟩
  intro N y hy hy'
  have boundc := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi*(h/2)) (y := Real.pi*|y|)
    (by positivity) (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hy')])
    (mul_le_mul_of_nonneg_left hy Real.pi_pos.le)
  have ceq : Real.cos (Real.pi*|y|) = Real.cos (Real.pi*y) := by
    rcases le_or_gt 0 y with hh|hh
    · rw [abs_of_nonneg hh]
    · rw [abs_of_neg hh,mul_neg,Real.cos_neg]
  rw [ceq] at boundc
  have cl : c ≤ ‖1+phase 1 y‖ := by
    rw [norm_one_add_cos,abs_of_neg (lt_of_le_of_lt boundc hcos)]
    dsimp [c]
    linarith
  have hN : ‖kernelSum N y‖ ≤ 2/c := (le_div_iff₀ cp).mpr <|
    (mul_le_mul_of_nonneg_left cl (norm_nonneg _)).trans (by simpa [mul_comm] using geom_product_bound N y)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hN 2) (by norm_num : 0 ≤ (2:ℝ))).trans (le_max_right _ _)

theorem mass_kernel_lower {f : ℝ → ℝ} (hf : OMA.S_mo_432272.Admissible f)
    {h : ℝ} (hl : 1 < h) (hu : h < 2) :
    ∃ C : ℝ, ∀ (N : ℕ) (y : ℝ), y ∈ Icc (-1:ℝ) 1 →
      2*mass N y ≤ f (y/h) * testMass N y + C := by
  obtain ⟨C,hC,hbound⟩ := boundary_bound hl hu
  refine ⟨C, fun N y hy => ?_⟩
  have hp : 0 < h := by linarith
  by_cases he : |y| ≤ h/2
  · have hr : |y/h| ≤ 1/2 := by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
      linarith
    have h1 := hf.2.2.1 (y/h) (abs_le.mp hr)
    have hm := mul_le_mul_of_nonneg_right h1 (test_nonneg N y)
    linarith [test_mass_lower N y]
  · have hb := hbound N y (le_of_lt (lt_of_not_ge he)) (abs_le.mpr hy)
    linarith [mul_nonneg (hf.2.1 (y/h)) (test_nonneg N y)]

end HelfgottVariation
end

noncomputable section
open Set MeasureTheory Finset FourierTransform
namespace HelfgottVariation

def frequency (h : ℝ) (j l : ℕ) : ℝ := ((j:ℝ)-l)*h

def gridTerm (f : ℝ → ℝ) (h : ℝ) (j l : ℕ) (x : ℝ) : ℂ :=
  (-1:ℂ)^j * (-1:ℂ)^l *
    (phase (frequency h j l) x * (f x : ℂ) - phase (frequency h j l+h) x * (f x : ℂ))

theorem phase_rescale (r h x : ℝ) : phase r (h*x) = phase (r*h) x := by
  unfold phase
  congr 1
  push_cast
  ring

theorem sum_grid_eq (f : ℝ → ℝ) (h : ℝ) (N : ℕ) (x : ℝ) :
    (1-phase (1:ℝ) (h*x)) * (mass N (h*x) : ℂ) * (f x : ℂ) =
      ∑ l ∈ range N, ∑ j ∈ range N, gridTerm f h j l x := by
  rw [mass_expand]
  simp only [mul_sum, sum_mul,phase_rescale, one_mul]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  rw [gridTerm,phase_add,frequency]
  ring

theorem grid_integrable {f : ℝ → ℝ} (hf : Integrable f) (h : ℝ) (j l : ℕ) :
    Integrable (gridTerm f h j l) := by
  exact ((phase_integrable _ hf.ofReal _).sub (phase_integrable _ hf.ofReal _)).const_mul _

theorem integral_grid {f : ℝ → ℝ} (hf : Integrable f) (h : ℝ) (j l : ℕ) :
    (∫ x, gridTerm f h j l x) = (-1:ℂ)^j*(-1:ℂ)^l *
      (OMA.S_mo_432272.spectrum f (frequency h j l) - OMA.S_mo_432272.spectrum f (frequency h j l+h)) := by
  simp only [gridTerm, OMA.S_mo_432272.spectrum, fourier_phase, integral_const_mul]
  congr 1
  exact integral_sub (phase_integrable _ hf.ofReal (frequency h j l))
    (phase_integrable _ hf.ofReal (frequency h j l+h))

theorem physical_sum {f : ℝ → ℝ} (hf : Integrable f) (h : ℝ) (N : ℕ) :
    Integrable (fun x : ℝ => f x * testMass N (h*x)) ∧
    (∫ x, f x * testMass N (h*x)) =
      (∑ l ∈ range N, ∑ j ∈ range N, ∫ x, gridTerm f h j l x).re := by
  let term : ℝ → ℂ := fun x => ∑ l ∈ range N, ∑ j ∈ range N, gridTerm f h j l x
  have hr (l : ℕ) : Integrable (fun x => ∑ j ∈ range N, gridTerm f h j l x) :=
    integrable_finsetSum _ fun j _ => grid_integrable hf h j l
  have ht : Integrable term := integrable_finsetSum _ fun l _ => hr l
  have he : (fun x => f x * testMass N (h*x)) = fun x => (term x).re := by
    funext x
    rw [show term x = (1-phase (1:ℝ) (h*x)) * (mass N (h*x):ℂ) * (f x:ℂ) from (sum_grid_eq _ _ _ _).symm]
    simp [testMass,Complex.mul_re]
    <;> ring
  rw [he]
  refine ⟨ht.re, ?_⟩
  rw [show (∫ x, (term x).re) = (∫ x, term x).re from integral_re ht]
  unfold term
  rw [integral_finsetSum _ (fun l _ => hr l)]
  simp_rw [integral_finsetSum _ (fun j _ => grid_integrable hf h j _)]

theorem grid_bound {f : ℝ → ℝ} (hf : Integrable f) {B : ℝ}
    (hv : OMA.S_mo_432272.VariationAtMost (OMA.S_mo_432272.spectrum f) B)
    {h : ℝ} (hp : 0 ≤ h) (N : ℕ) :
    (∫ x, f x * testMass N (h*x)) ≤ N*B := by
  rw [(physical_sum hf h N).2]
  apply le_trans (Complex.re_le_norm _)
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _l ∈ range N, B := by
      apply Finset.sum_le_sum
      intro l _
      apply (norm_sum_le _ _).trans
      have hu : Monotone (fun j => frequency h j l) :=
        fun a b hab => mul_le_mul_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hab) _) hp
      have hb := hv _ hu N
      have shift (j : ℕ) : frequency h (j+1) l = frequency h j l + h := by
        unfold frequency
        push_cast
        ring
      simpa only [integral_grid hf, norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,shift,
        norm_sub_rev (OMA.S_mo_432272.spectrum f (frequency h _ l+h)) (OMA.S_mo_432272.spectrum f (frequency h _ l))] using hb
    _ = _ := by simp

end HelfgottVariation
end

noncomputable section
open Set MeasureTheory
namespace HelfgottVariation

theorem scaled_lower {f : ℝ → ℝ} (hf : OMA.S_mo_432272.Admissible f) {B : ℝ}
    (hv : OMA.S_mo_432272.VariationAtMost (OMA.S_mo_432272.spectrum f) B)
    {h : ℝ} (hl : 1<h) (hu : h<2) : 4 ≤ h*B := by
  have hp : 0<h := by linarith
  obtain ⟨C,hC⟩ := mass_kernel_lower hf hl hu
  have every (N : ℕ) : (4-h*B)*N ≤ 2*C := by
    let a := (-1:ℝ)/h
    let b := (1:ℝ)/h
    have hab : a ≤ b := div_le_div_of_nonneg_right (by norm_num) hp.le
    let F : ℝ → ℝ := fun x => f x * testMass N (h*x)
    have Fint : Integrable F := (physical_sum hf.2.2.2.1 h N).1
    have Fpos (x : ℝ) : 0 ≤ F x := mul_nonneg (hf.2.1 x) (test_nonneg N _)
    have Fbound : (∫ x in a..b, F x) ≤ N*B := by
      rw [intervalIntegral.integral_of_le hab]
      apply le_trans (setIntegral_le_integral Fint (Filter.Eventually.of_forall Fpos))
      exact grid_bound hf.2.2.2.1 hv hp.le N
    have mc : Continuous (fun x : ℝ => 2*mass N (x*h)) :=
      continuous_const.mul ((mass_continuous N).comp (continuous_id.mul continuous_const))
    have cmp : (∫ x in a..b, 2*mass N (x*h)) ≤ ∫ x in a..b, F x+C := by
      apply intervalIntegral.integral_mono_on hab (mc.intervalIntegrable _ _)
        ((Fint.intervalIntegrable).add intervalIntegrable_const)
      intro x hx
      have hxy : x*h ∈ Icc (-1:ℝ) 1 :=
        ⟨(div_le_iff₀ hp).mp hx.1, (le_div_iff₀ hp).mp hx.2⟩
      have hh := hC N (x*h) hxy
      rw [mul_div_cancel_right₀ x hp.ne'] at hh
      simpa only [F,mul_comm h x] using hh
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_right (mass N) hp.ne',
      show a*h = -1 by dsimp [a]; field_simp, show b*h = 1 by dsimp [b]; field_simp,
      kernel_mass,intervalIntegral.integral_add Fint.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const] at cmp
    simp only [smul_eq_mul] at cmp
    change 2*(h⁻¹*(2*N)) ≤ (∫ x in a..b, F x) + (1/h-(-1)/h)*C at cmp
    have aux : 2*(h⁻¹*(2*N)) ≤ N*B + (1/h-(-1)/h)*C := cmp.trans (add_le_add Fbound (le_refl _))
    field_simp [hp.ne'] at aux
    nlinarith
  by_contra hn
  have hgap : 0 < 4-h*B := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C/(4-h*B))
  have := (div_lt_iff₀ hgap).mp hN
  nlinarith [every N]

theorem universal_lower {f : ℝ → ℝ} (hf : OMA.S_mo_432272.Admissible f) {B : ℝ}
    (hv : OMA.S_mo_432272.VariationAtMost (OMA.S_mo_432272.spectrum f) B) : 4 ≤ B := by
  have t := scaled_lower hf hv (h := 3/2) (by norm_num) (by norm_num)
  have hp : 0 < B := by linarith
  by_contra hn
  have hlt : (1 : ℝ) < min 2 (4/B) := lt_min (by norm_num) ((lt_div_iff₀ hp).mpr (by linarith))
  obtain ⟨h,hl,hu⟩ := exists_between hlt
  have hb := scaled_lower hf hv hl (lt_of_lt_of_le hu (min_le_left _ _))
  have hc := (lt_div_iff₀ hp).mp (lt_of_lt_of_le hu (min_le_right _ _))
  linarith

end HelfgottVariation

theorem OMA.solution : type_of% @OMA.S_mo_432272.main := by
  obtain ⟨f,hc,hf,hz,hv⟩ := HelfgottVariation.normalized_attainment
  refine ⟨⟨⟨f,hf,hv⟩,?_⟩,⟨f,hc,hf,hz,hv⟩⟩
  rintro b ⟨g,hg,hb⟩
  exact HelfgottVariation.universal_lower hg hb
end
