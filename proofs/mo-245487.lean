import OMAStatements.S_mo_245487
import Mathlib

open OMA.S_mo_245487

private lemma hasDerivAt_hypLen_raw {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) (hgt : 1 < f t) :
    HasDerivAt (hypLen f) (2 * deriv f t / Real.sqrt ((f t) ^ 2 - 1)) t := by
  unfold hypLen
  have hsub : 0 < (f t) ^ 2 - 1 := by nlinarith
  have hsq : 0 < Real.sqrt ((f t) ^ 2 - 1) := Real.sqrt_pos.mpr hsub
  have harg : HasDerivAt (fun s => f s + Real.sqrt ((f s) ^ 2 - 1))
      (deriv f t + (2 * f t * deriv f t) / (2 * Real.sqrt ((f t) ^ 2 - 1))) t := by
    have hp := (hf.hasDerivAt.fun_pow 2).sub_const 1
    have hs := hp.sqrt hsub.ne'
    have h1 := hf.hasDerivAt.fun_add hs
    have hval : deriv f t + (2 : ℕ) * f t ^ (2 - 1) * deriv f t / (2 * Real.sqrt ((f t) ^ 2 - 1)) =
        deriv f t + 2 * f t * deriv f t / (2 * Real.sqrt ((f t) ^ 2 - 1)) := by norm_num
    rwa [hval] at h1
  have hpos_arg : 0 < f t + Real.sqrt ((f t) ^ 2 - 1) := by linarith
  have hlog := (harg.log hpos_arg.ne').const_mul 2
  have hfn : (fun s => 2 * Real.log (f s + Real.sqrt ((f s) ^ 2 - 1))) = hypLen f :=
    funext fun s => by unfold hypLen Real.arcosh; rfl
  rw [hfn] at hlog
  have hval : 2 * ((deriv f t + 2 * f t * deriv f t / (2 * Real.sqrt ((f t) ^ 2 - 1))) /
      (f t + Real.sqrt ((f t) ^ 2 - 1))) = 2 * deriv f t / Real.sqrt ((f t) ^ 2 - 1) := by
    field_simp [hsq.ne', hpos_arg.ne']; ring
  rwa [hval] at hlog

private lemma hypLen_d2 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) (hgt : 1 < f t) :
    deriv (deriv (hypLen f)) t =
      2 * (deriv (deriv f) t * ((f t) ^ 2 - 1) - f t * (deriv f t) ^ 2) /
        ((f t) ^ 2 - 1) ^ ((3 : ℝ) / 2) := by
  have hfev : ∀ᶠ s in nhds t, DifferentiableAt ℝ f s :=
    (hf.eventually (by norm_num)).mono fun s hs => hs.differentiableAt (by norm_num)
  have hgtev : ∀ᶠ s in nhds t, 1 < f s :=
    hf.continuousAt.eventually (lt_mem_nhds hgt)
  have hev : deriv (hypLen f) =ᶠ[nhds t] fun s => 2 * deriv f s / Real.sqrt ((f s) ^ 2 - 1) := by
    filter_upwards [hfev, hgtev] with s hs1 hs2
    exact (hasDerivAt_hypLen_raw hs1 hs2).deriv
  rw [hev.deriv_eq]
  have hdf : DifferentiableAt ℝ (deriv f) t := by
    have h1 : ContDiffAt ℝ ((1 : ℕ) + 1) f t := hf
    obtain ⟨f', ⟨U, hU, hf'⟩, hcd1⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp h1
    have heq : deriv f =ᶠ[nhds t] fun s => f' s 1 := by
      filter_upwards [hU] with s hs; exact (hf' s hs).hasDerivAt.deriv
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t
      (hcd1.differentiableAt (by norm_num))).congr_of_eventuallyEq heq
  have hf_d : DifferentiableAt ℝ f t := hf.differentiableAt (by norm_num)
  have hsub : 0 < (f t) ^ 2 - 1 := by nlinarith
  have hsq : 0 < Real.sqrt ((f t) ^ 2 - 1) := Real.sqrt_pos.mpr hsub
  have hnum : HasDerivAt (fun s => 2 * deriv f s) (2 * deriv (deriv f) t) t :=
    hdf.hasDerivAt.const_mul 2
  have hden : HasDerivAt (fun s => Real.sqrt ((f s) ^ 2 - 1))
      (f t * deriv f t / Real.sqrt ((f t) ^ 2 - 1)) t := by
    have hp := (hf_d.hasDerivAt.fun_pow 2).sub_const 1
    have hs := hp.sqrt hsub.ne'
    have hv : (2 : ℕ) * f t ^ (2 - 1) * deriv f t / (2 * Real.sqrt ((f t) ^ 2 - 1)) =
        f t * deriv f t / Real.sqrt ((f t) ^ 2 - 1) := by norm_num; field_simp [hsq.ne']
    rwa [hv] at hs
  have hq := hnum.fun_div hden hsq.ne'
  rw [hq.deriv]
  have hsq2 : (Real.sqrt ((f t) ^ 2 - 1)) ^ 2 = (f t) ^ 2 - 1 := Real.sq_sqrt hsub.le
  have hrpow : ((f t) ^ 2 - 1) ^ ((3 : ℝ) / 2) = ((f t) ^ 2 - 1) * Real.sqrt ((f t) ^ 2 - 1) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add hsub, Real.rpow_one]
  rw [hrpow]
  field_simp [hsq.ne', hsub.ne']
  rw [hsq2]

private lemma eqTrace_props (A t₀ t : ℝ) (hA : 1 < A) :
    1 < eqTrace A t₀ t ∧
    deriv (deriv (hypLen (eqTrace A t₀))) t =
      2 * (A ^ 2 - 1) * eqTrace A t₀ t / ((eqTrace A t₀ t) ^ 2 - 1) ^ ((3 : ℝ) / 2) ∧
    0 < deriv (deriv (hypLen (eqTrace A t₀))) t := by
  have hcosh_ge : 1 ≤ Real.cosh (t - t₀) := Real.one_le_cosh _
  have hgt : 1 < eqTrace A t₀ t := by unfold eqTrace; nlinarith
  have hf_cd : ContDiff ℝ 2 (eqTrace A t₀) := by
    unfold eqTrace
    exact contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_id.sub contDiff_const))
  have hd1 : deriv (eqTrace A t₀) = fun s => A * Real.sinh (s - t₀) := funext fun s => by
    unfold eqTrace
    have hin : HasDerivAt (fun x : ℝ => x - t₀) 1 s := (hasDerivAt_id' s).sub_const t₀
    simp [(hin.cosh.const_mul A).deriv]
  have hd2 : deriv (deriv (eqTrace A t₀)) t = eqTrace A t₀ t := by
    rw [hd1]; unfold eqTrace
    have hin : HasDerivAt (fun x : ℝ => x - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
    simp [(hin.sinh.const_mul A).deriv]
  have hd2_eq : deriv (deriv (hypLen (eqTrace A t₀))) t =
      2 * (A ^ 2 - 1) * eqTrace A t₀ t / ((eqTrace A t₀ t) ^ 2 - 1) ^ ((3 : ℝ) / 2) := by
    rw [hypLen_d2 hf_cd.contDiffAt hgt, hd2, hd1]
    have hcs : Real.cosh (t - t₀) ^ 2 - Real.sinh (t - t₀) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    congr 1; unfold eqTrace
    linear_combination 2 * A ^ 3 * Real.cosh (t - t₀) * hcs
  have hsub : 0 < (eqTrace A t₀ t) ^ 2 - 1 := by nlinarith
  have hpos : 0 < deriv (deriv (hypLen (eqTrace A t₀))) t := by
    rw [hd2_eq]
    exact div_pos (mul_pos (by nlinarith : 0 < 2 * (A ^ 2 - 1)) (by linarith))
      (Real.rpow_pos_of_pos hsub _)
  exact ⟨hgt, hd2_eq, hpos⟩

theorem OMA.solution : type_of% @OMA.S_mo_245487.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) General convexity criterion
    intro f t hf hgt
    have hd1 := (hasDerivAt_hypLen_raw (hf.differentiableAt (by norm_num)) hgt).deriv
    have hd2 := hypLen_d2 hf hgt
    have hsub : 0 < (f t) ^ 2 - 1 := by nlinarith
    exact ⟨hd1, hd2, fun hpos => by
      rw [hd2]; exact div_pos (by linarith) (Real.rpow_pos_of_pos hsub _)⟩
  · -- (2) Elementary earthquake path
    intro A t₀ t hA
    obtain ⟨hgt, hd2, hpos⟩ := eqTrace_props A t₀ t hA
    have hmin : hypLen (eqTrace A t₀) t₀ ≤ hypLen (eqTrace A t₀) t := by
      unfold hypLen eqTrace
      have hge : A ≤ A * Real.cosh (t - t₀) := by nlinarith [Real.one_le_cosh (t - t₀)]
      have hc0 : A * Real.cosh (t₀ - t₀) = A := by simp
      rw [hc0]
      exact mul_le_mul_of_nonneg_left
        ((Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr hge) (by norm_num)
    have hiff : hypLen (eqTrace A t₀) t = hypLen (eqTrace A t₀) t₀ ↔ t = t₀ := by
      constructor
      · intro heq
        unfold hypLen eqTrace at heq
        have hc0 : A * Real.cosh (t₀ - t₀) = A := by simp
        rw [hc0] at heq
        have har : Real.arcosh (A * Real.cosh (t - t₀)) = Real.arcosh A := by linarith
        have hch : Real.cosh (t - t₀) = 1 := by
          have := congr_arg Real.cosh har
          rw [Real.cosh_arcosh (by nlinarith [Real.one_le_cosh (t - t₀)]),
            Real.cosh_arcosh (by linarith)] at this
          nlinarith
        have hz : t - t₀ = 0 := by
          have := Real.arcosh_cosh (abs_nonneg (t - t₀))
          rw [Real.cosh_abs, hch, Real.arcosh_zero] at this
          exact abs_eq_zero.mp this.symm
        linarith
      · intro h; rw [h]
    exact ⟨hgt, hd2, hpos, hmin, hiff⟩
  · -- (3) Finite sum of crossing arcs
    intro m A t₀ t hm hA
    have hdiff1 : ∀ (i : Fin m) (s : ℝ), DifferentiableAt ℝ (hypLen (eqTrace (A i) (t₀ i))) s :=
      fun i s =>
        have hgt := (eqTrace_props (A i) (t₀ i) s (hA i)).1
        have hf : ContDiff ℝ 2 (eqTrace (A i) (t₀ i)) := by
          unfold eqTrace
          exact contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_id.sub contDiff_const))
        (hasDerivAt_hypLen_raw (hf.differentiable (by norm_num) s) hgt).differentiableAt
    have hd1_sum : deriv (fun s => ∑ i : Fin m, hypLen (eqTrace (A i) (t₀ i)) s) =
        fun s => ∑ i : Fin m, deriv (hypLen (eqTrace (A i) (t₀ i))) s := funext fun s =>
      (HasDerivAt.fun_sum fun i _ => (hdiff1 i s).hasDerivAt).deriv
    have hdiff2 : ∀ i : Fin m, DifferentiableAt ℝ (deriv (hypLen (eqTrace (A i) (t₀ i)))) t :=
      fun i => by
        have hgt := (eqTrace_props (A i) (t₀ i) t (hA i)).1
        have hf : ContDiff ℝ 2 (eqTrace (A i) (t₀ i)) := by
          unfold eqTrace
          exact contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_id.sub contDiff_const))
        have hev : deriv (hypLen (eqTrace (A i) (t₀ i))) =ᶠ[nhds t]
            fun s => 2 * (A i * Real.sinh (s - t₀ i)) / Real.sqrt ((eqTrace (A i) (t₀ i) s) ^ 2 - 1) := by
          filter_upwards with s
          have hgs := (eqTrace_props (A i) (t₀ i) s (hA i)).1
          rw [(hasDerivAt_hypLen_raw (hf.differentiable (by norm_num) s) hgs).deriv]
          have hd : deriv (eqTrace (A i) (t₀ i)) s = A i * Real.sinh (s - t₀ i) := by
            unfold eqTrace
            have hin : HasDerivAt (fun x : ℝ => x - t₀ i) 1 s := (hasDerivAt_id' s).sub_const (t₀ i)
            simp [(hin.cosh.const_mul (A i)).deriv]
          rw [hd]
        refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
        have hsub : 0 < (eqTrace (A i) (t₀ i) t) ^ 2 - 1 := by nlinarith
        have hnum : DifferentiableAt ℝ (fun s => 2 * (A i * Real.sinh (s - t₀ i))) t := by
          have hin : HasDerivAt (fun x : ℝ => x - t₀ i) 1 t := by
            simpa using (hasDerivAt_id' t).sub_const (t₀ i)
          exact ((hin.sinh.const_mul (A i)).const_mul 2).differentiableAt
        have hden : DifferentiableAt ℝ (fun s => Real.sqrt ((eqTrace (A i) (t₀ i) s) ^ 2 - 1)) t :=
          (((hf.differentiable (by norm_num) t).hasDerivAt.fun_pow 2).sub_const 1).sqrt hsub.ne' |>.differentiableAt
        exact hnum.div hden (Real.sqrt_pos.mpr hsub).ne'
    rw [hd1_sum, (HasDerivAt.fun_sum fun i _ => (hdiff2 i).hasDerivAt).deriv]
    exact Finset.sum_pos (fun i _ => (eqTrace_props (A i) (t₀ i) t (hA i)).2.2)
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
