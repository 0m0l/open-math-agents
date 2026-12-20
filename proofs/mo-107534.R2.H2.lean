import OMAReductions.R_mo_107534_R2

open Finset Set Filter MeasureTheory intervalIntegral
open scoped Topology
open PowerSumUpperRegions

namespace H2Craft

/-! The squared-gap ratio is a ratio of trapezoid sums. We show the mass
decreases with grid size, and the squared-gap numerator increases. -/

private noncomputable def cellKernel (n : ℕ) (t : ℝ) : ℝ :=
  Int.fract ((n : ℝ) * t) * (1 - Int.fract ((n : ℝ) * t)) / (n : ℝ)^2

private lemma cellKernel_cont (n : ℕ) : Continuous (cellKernel n) := by
  exact (TrapezoidSecond.kernel_continuous.comp
    (continuous_const.mul continuous_id)).div_const _

-- Integration by parts transfers the cumulative kernel order to a decreasing weight.
private lemma cellKernel_integral_order {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (f f' : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hf' : ContinuousOn f' (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Icc 0 1, HasDerivAt f (f' t) t)
    (hf1 : 0 ≤ f 1) (hs : ∀ t ∈ Set.Icc 0 1, f' t ≤ 0) :
    (∫ t in (0 : ℝ)..1, cellKernel m t * f t) ≤
      ∫ t in (0 : ℝ)..1, cellKernel n t * f t := by
  let K : ℝ → ℝ := fun t => cellKernel n t - cellKernel m t
  let B : ℝ → ℝ := fun t => ∫ z in (0 : ℝ)..t, K z
  have hK : Continuous K := (cellKernel_cont n).sub (cellKernel_cont m)
  have hB (t : ℝ) : HasDerivAt B (K t) t :=
    integral_hasDerivAt_right (hK.intervalIntegrable 0 t)
      hK.aestronglyMeasurable.stronglyMeasurableAtFilter hK.continuousAt
  have hB0 : B 0 = 0 := by simp [B]
  have hBpos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ B t := by
    rw [show B t = (∫ z in (0 : ℝ)..t, cellKernel n z) -
        (∫ z in (0 : ℝ)..t, cellKernel m z) from
      intervalIntegral.integral_sub ((cellKernel_cont n).intervalIntegrable 0 t)
        ((cellKernel_cont m).intervalIntegrable 0 t)]
    exact sub_nonneg.mpr
      (PeanoKernelTwo.cumulative_dilation_antitone t n m ht
        (by exact_mod_cast hn) (by exact_mod_cast hnm))
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hparts := integral_mul_deriv_eq_deriv_mul
    (u := B) (u' := K) (v := f) (v' := f')
    (fun t _ => hB t) (by simpa only [Set.uIcc_of_le h01] using hd)
    (hK.intervalIntegrable 0 1) (hf'.intervalIntegrable_of_Icc h01)
  have hnonpos : (∫ t in (0 : ℝ)..1, B t * f' t) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg h01 (fun t ht =>
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hBpos t ht.1) (hs t ht)))
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, K t * f t := by
    rw [hB0, zero_mul, sub_zero] at hparts
    linarith only [hparts, hnonpos, mul_nonneg (hBpos 1 zero_le_one) hf1]
  have hsub : (∫ t in (0 : ℝ)..1, K t * f t) =
      (∫ t in (0 : ℝ)..1, cellKernel n t * f t) -
        ∫ t in (0 : ℝ)..1, cellKernel m t * f t := by
    simp only [K, sub_mul]
    exact intervalIntegral.integral_sub
      (((cellKernel_cont n).continuousOn.mul hf).intervalIntegrable_of_Icc h01)
      (((cellKernel_cont m).continuousOn.mul hf).intervalIntegrable_of_Icc h01)
  rwa [hsub, sub_nonneg] at hnonneg

private lemma shifted_power_trap_antitone (p : ℝ) (hp : 1 ≤ p) (hp' : p ≤ 2)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) (e : ℝ) (he : 0 < e) :
    trapezoidal_integral (fun t : ℝ => (t + e)^p) m 0 1 ≤
      trapezoidal_integral (fun t : ℝ => (t + e)^p) n 0 1 := by
  let f (j : ℕ) (t : ℝ) := (t + e)^(p - (j : ℝ))
  have hc (j : ℕ) : ContinuousOn (f j) (Set.Icc 0 1) := by
    intro t ht
    have hc' : Continuous (fun z : ℝ => z + e) := by fun_prop
    exact ((Real.continuousAt_rpow_const (t + e) _ (Or.inl (by linarith [ht.1]))).comp
      (x := t) hc'.continuousAt).continuousWithinAt
  have hd (j : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      HasDerivAt (f j) ((p - (j : ℝ)) * f (j + 1) t) t := by
    have h := (Real.hasDerivAt_rpow_const (p := p - (j : ℝ))
      (x := t + e) (Or.inl (by linarith [ht.1]))).comp t ((hasDerivAt_id t).add_const e)
    simpa only [f, Function.comp_def, id_eq, mul_one, Nat.cast_add, Nat.cast_one,
      sub_add_eq_sub_sub] using h
  let f0 : ℝ → ℝ := f 0
  let f1 : ℝ → ℝ := fun t => p * f 1 t
  let f2 : ℝ → ℝ := fun t => p * (p - 1) * f 2 t
  let f3 : ℝ → ℝ := fun t => p * (p - 1) * (p - 2) * f 3 t
  have h01 (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : HasDerivAt f0 (f1 t) t := by
    simpa only [f0, f1, Nat.cast_zero, sub_zero, Nat.zero_add] using hd 0 t (Ioo_subset_Icc_self ht)
  have h12 (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : HasDerivAt f1 (f2 t) t := by
    simpa only [f1, f2, Nat.cast_one, ← mul_assoc] using
      (hd 1 t (Ioo_subset_Icc_self ht)).const_mul p
  have h23 (t : ℝ) (ht : t ∈ Set.Icc 0 1) : HasDerivAt f2 (f3 t) t := by
    simpa only [f2, f3, Nat.cast_ofNat, ← mul_assoc] using
      (hd 2 t ht).const_mul (p * (p - 1))
  have hc2 : ContinuousOn f2 (Set.Icc 0 1) := (hc 2).const_mul _
  have hcomp (r : ℕ) (hr : 0 < r) := TrapezoidSecond.composite_error r hr f0 f1 f2
    (hc 0) ((hc 1).const_mul p) h01 h12 (hc2.intervalIntegrable_of_Icc zero_le_one)
  have horder := cellKernel_integral_order hn hnm f2 f3 hc2 ((hc 3).const_mul _)
    h23 (by dsimp [f2, f]; positivity) (by
      intro t ht
      have ht0 : 0 < t + e := by linarith [ht.1]
      have hcoef : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (sub_nonneg.mpr hp)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hcoef (sub_nonpos.mpr hp'))
        (Real.rpow_nonneg ht0.le _))
  have hle : trapezoidal_integral f0 m 0 1 ≤ trapezoidal_integral f0 n 0 1 := by
    unfold trapezoidal_error at hcomp
    dsimp only [cellKernel] at horder
    linarith only [hcomp n hn, hcomp m (hn.trans_le hnm), horder]
  simpa [f0, f] using hle

private lemma power_trap_antitone (p : ℝ) (hp : 1 ≤ p) (hp' : p ≤ 2)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    trapezoidal_integral (fun t : ℝ => t^p) m 0 1 ≤
      trapezoidal_integral (fun t : ℝ => t^p) n 0 1 := by
  let T (r : ℕ) (e : ℝ) := trapezoidal_integral (fun t : ℝ => (t + e)^p) r 0 1
  have hcont (r : ℕ) : Continuous (T r) := by
    have hc (a : ℝ) : Continuous (fun e : ℝ => (a + e)^p) :=
      (continuous_iff_continuousAt.mpr (fun t => Real.continuousAt_rpow_const t p
        (Or.inr (by linarith)))).comp (continuous_const.add continuous_id)
    unfold T trapezoidal_integral
    exact continuous_const.mul
      ((((hc 0).add (hc 1)).div_const 2).add (continuous_finsetSum _ (fun i _ => hc _)))
  have hzero (r : ℕ) : T r 0 = trapezoidal_integral (fun t : ℝ => t^p) r 0 1 := by
    simp [T]
  rw [← hzero m, ← hzero n]
  have : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
  apply le_of_tendsto_of_tendsto (b := 𝓝[Set.Ioi (0 : ℝ)] 0)
    (hcont m).continuousAt.continuousWithinAt (hcont n).continuousAt.continuousWithinAt
  filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))] with e he
  exact shifted_power_trap_antitone p hp hp' hn hnm e he



-- After removing the sign and the power of t, each derivative of
-- t^(p - 2) log² t is a quadratic in -log t with nonnegative coefficients.
private def logCoeffs (p : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 0, 0)
  | j + 1 =>
    let (a, b, c) := logCoeffs p j
    let q := 2 + (j : ℝ) - p
    (q * a, q * b + 2 * a, q * c + b)

private lemma logCoeffs_nonneg (p : ℝ) (hp : p ≤ 2) (j : ℕ) :
    0 ≤ (logCoeffs p j).1 ∧ 0 ≤ (logCoeffs p j).2.1 ∧ 0 ≤ (logCoeffs p j).2.2 := by
  induction j with
  | zero => norm_num [logCoeffs]
  | succ j ih =>
    have hq : 0 ≤ 2 + (j : ℝ) - p := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rcases h : logCoeffs p j with ⟨a, b, c⟩
    rw [h] at ih
    obtain ⟨ha, hb, hc⟩ := ih
    simp only [logCoeffs, h]
    exact ⟨by positivity, by positivity, by positivity⟩

private noncomputable def logJet (p : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  t^(p - 2 - (j : ℝ)) *
    ((logCoeffs p j).1 * (-Real.log t)^2 +
      (logCoeffs p j).2.1 * (-Real.log t) + (logCoeffs p j).2.2)

private lemma logJet_zero (p t : ℝ) : logJet p 0 t = t^(p - 2) * (Real.log t)^2 := by
  simp [logJet, logCoeffs]

private lemma logJet_deriv (p : ℝ) (j : ℕ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (logJet p j) (-logJet p (j + 1) t) t := by
  rcases h : logCoeffs p j with ⟨a, b, c⟩
  have hl := (Real.hasDerivAt_log ht.ne').neg
  have hp := Real.hasDerivAt_rpow_const (p := p - 2 - (j : ℝ)) (Or.inl ht.ne')
  have hd := hp.mul ((((hl.pow 2).const_mul a).add (hl.const_mul b)).add_const c)
  simp only [logJet, h, logCoeffs, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
  convert! hd using 1
  · funext y
    simp [logJet, h]
  · simp only [Pi.add_apply, Pi.pow_apply, Pi.neg_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    rw [show p - 2 - (j : ℝ) = (p - 2 - (j : ℝ) - 1) + 1 by ring,
      Real.rpow_add ht, Real.rpow_one]
    field_simp [ht.ne']
    ring

private lemma logJet_eq_iterated (p : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv j (logJet p 0) t = (-1 : ℝ)^j * logJet p j t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv j (logJet p 0) =ᶠ[𝓝 t] fun y => (-1 : ℝ)^j * logJet p j y :=
      (show ∀ᶠ y in 𝓝 t, y ∈ Ioi (0 : ℝ) from Ioi_mem_nhds ht).mono (fun y hy => ih hy)
    rw [he.deriv_eq, ((logJet_deriv p j t ht).const_mul ((-1 : ℝ)^j)).deriv, pow_succ]
    ring

private lemma logJet_sign (p : ℝ) (hp : p ≤ 2) (j : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    0 ≤ (-1 : ℝ)^j * iteratedDeriv j (logJet p 0) t := by
  rw [logJet_eq_iterated p j ht, ← mul_assoc, ← mul_pow]
  norm_num
  have hl : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.le ht')
  obtain ⟨ha, hb, hc⟩ := logCoeffs_nonneg p hp j
  unfold logJet
  positivity

private lemma logJet_smooth (p : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ ⊤ (logJet p 0) t := by
  rw [show logJet p 0 = (fun t : ℝ => t^(p - 2) * (Real.log t)^2) from funext (logJet_zero p)]
  exact (Real.contDiffAt_rpow_const_of_ne ht.ne').mul ((Real.contDiffAt_log.mpr ht.ne').pow 2)

private lemma logJet_at_one (p : ℝ) : logJet p 0 1 = 0 := by
  simp [logJet_zero]

private lemma logJet_deriv_at_one (p : ℝ) : iteratedDeriv 1 (logJet p 0) 1 = 0 := by
  rw [logJet_eq_iterated p 1 zero_lt_one]
  simp [logJet, logCoeffs]



-- The t²-weighted grid functional, with the power of the mesh pulled out.
private noncomputable def quadMean (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, (k : ℝ)^2 * f ((k : ℝ) / n)) / (n : ℝ)^3

private lemma quadMean_add (n : ℕ) (f g : ℝ → ℝ) :
    quadMean n (fun t => f t + g t) = quadMean n f + quadMean n g := by
  simp only [quadMean, mul_add, sum_add_distrib, add_div]

private lemma quadMean_smul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    quadMean n (fun t => c * f t) = c * quadMean n f := by
  simp only [quadMean, mul_left_comm _ c, ← mul_sum, mul_div_assoc]

private lemma quadMean_congr {n : ℕ} {f g : ℝ → ℝ}
    (h : ∀ k ∈ Finset.Icc 1 n, f ((k : ℝ) / n) = g ((k : ℝ) / n)) :
    quadMean n f = quadMean n g := by
  unfold quadMean
  congr 1
  exact sum_congr rfl (fun k hk => congrArg _ (h k hk))

private lemma quadMean_pow_sub (n : ℕ) (hn : 0 < n) (j : ℕ) :
    quadMean n (fun t => (1 - t)^j) =
      (∑ k ∈ Finset.Icc 1 n, (k : ℝ)^2 * ((n : ℝ) - k)^j) / (n : ℝ)^(j + 3) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have he (k : ℕ) : (1 : ℝ) - (k : ℝ) / n = ((n : ℝ) - k) / n := by
    rw [sub_div, div_self hn']
  simp_rw [quadMean, he, div_pow, ← mul_div_assoc, ← sum_div, pow_add, div_div]

private lemma quadMean_two (n : ℕ) (hn : 0 < n) :
    quadMean n (fun t => (1 - t)^2) = (1 - ((n : ℝ)⁻¹)^4) / 30 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [quadMean_pow_sub n hn, PowerSumTwoExponent.sum_endpoint_two]
  field_simp [hn']
  ring

private lemma quadMean_three (n : ℕ) (hn : 0 < n) :
    quadMean n (fun t => (1 - t)^3) = (1 - ((n : ℝ)⁻¹)^4) / 60 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [quadMean_pow_sub n hn, PowerSumTwoExponent.sum_endpoint_three]
  field_simp [hn']
  ring

private lemma quadMean_hinge (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    quadMean n (fun t => (max (a - t) 0)^4) ≤
      quadMean (n + 1) (fun t => (max (a - t) 0)^4) := by
  simpa only [quadMean, Nat.cast_add, Nat.cast_one] using
    PowerSumTwoExponent.quadratic_quartic_hinge_scaled_step n hn a ha ha'

private lemma quadMean_four (n : ℕ) (hn : 0 < n) :
    quadMean n (fun t => (1 - t)^4) ≤ quadMean (n + 1) (fun t => (1 - t)^4) := by
  have hh (m : ℕ) (hm : 0 < m) :
      quadMean m (fun t => (max (1 - t) 0)^4) = quadMean m (fun t => (1 - t)^4) := by
    apply quadMean_congr
    intro k hk
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    rw [max_eq_left (sub_nonneg.mpr ((div_le_one hm').mpr hk'))]
  simpa only [hh n hn, hh (n + 1) (Nat.succ_pos n)] using
    quadMean_hinge n hn 1 zero_le_one le_rfl

private lemma quadMean_poly (n : ℕ) (hn : 0 < n) {b c d : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    quadMean n (fun t => b * (1 - t)^2 + c * (1 - t)^3 + d * (1 - t)^4) ≤
      quadMean (n + 1) (fun t => b * (1 - t)^2 + c * (1 - t)^3 + d * (1 - t)^4) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (((n + 1 : ℕ) : ℝ)⁻¹)^4 ≤ ((n : ℝ)⁻¹)^4 :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ hn' (by exact_mod_cast Nat.le_succ n)) 4
  have h2 : quadMean n (fun t => (1 - t)^2) ≤ quadMean (n + 1) (fun t => (1 - t)^2) := by
    rw [quadMean_two n hn, quadMean_two (n + 1) (Nat.succ_pos n)]
    linarith only [hpow]
  have h3 : quadMean n (fun t => (1 - t)^3) ≤ quadMean (n + 1) (fun t => (1 - t)^3) := by
    rw [quadMean_three n hn, quadMean_three (n + 1) (Nat.succ_pos n)]
    linarith only [hpow]
  simp only [quadMean_add, quadMean_smul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2 hb)
    (mul_le_mul_of_nonneg_left h3 hc)) (mul_le_mul_of_nonneg_left (quadMean_four n hn) hd)

private lemma hinge_continuousOn (e t : ℝ) (W : ℝ → ℝ) (hW : ContinuousOn W (Set.Icc e 1)) :
    ContinuousOn (fun a => (max (a - t) 0)^4 * W a) (Set.Icc e 1) := by
  exact (((continuous_id.sub continuous_const).max continuous_const).pow 4).continuousOn.mul hW

private lemma quadMean_hinge_integral (n : ℕ) (e : ℝ) (he : e ≤ 1) (W : ℝ → ℝ)
    (hW : ContinuousOn W (Set.Icc e 1)) :
    quadMean n (fun t => ∫ a in e..1, (max (a - t) 0)^4 * W a) =
      ∫ a in e..1, quadMean n (fun t => (max (a - t) 0)^4) * W a := by
  have hi (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      IntervalIntegrable (fun a => ((k : ℝ)^2 * (max (a - (k : ℝ) / n) 0)^4) * W a)
        volume e 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc he
    apply ContinuousOn.mul ?_ hW
    apply Continuous.continuousOn
    fun_prop
  calc
    _ = (∑ k ∈ Finset.Icc 1 n, ∫ a in e..1,
        ((k : ℝ)^2 * (max (a - (k : ℝ) / n) 0)^4) * W a) / (n : ℝ)^3 := by
      unfold quadMean
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [← intervalIntegral.integral_const_mul]
      apply integral_congr
      intro a ha
      ring
    _ = _ := by
      rw [← intervalIntegral.integral_finsetSum hi, ← intervalIntegral.integral_div]
      apply integral_congr
      intro a ha
      dsimp only [quadMean]
      rw [div_mul_eq_mul_div, Finset.sum_mul]

private lemma quadMean_hinge_integral_le (n : ℕ) (hn : 0 < n) (e : ℝ)
    (he : 0 ≤ e) (he' : e ≤ 1) (W : ℝ → ℝ) (hc : ContinuousOn W (Set.Icc e 1))
    (hW : ∀ a ∈ Set.Icc e 1, 0 ≤ W a) :
    (∫ a in e..1, quadMean n (fun t => (max (a - t) 0)^4) * W a) ≤
      ∫ a in e..1, quadMean (n + 1) (fun t => (max (a - t) 0)^4) * W a := by
  have hi (m : ℕ) : IntervalIntegrable (fun a => quadMean m (fun t => (max (a - t) 0)^4) * W a)
      volume e 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc he'
    apply ContinuousOn.mul ?_ hc
    unfold quadMean
    apply ContinuousOn.div_const
    apply continuousOn_finsetSum
    intro k hk
    apply Continuous.continuousOn
    fun_prop
  exact integral_mono_on he' (hi n) (hi (n + 1)) (fun a ha =>
    mul_le_mul_of_nonneg_right (quadMean_hinge n hn a (he.trans ha.1) ha.2) (hW a ha))


/-- On a positive interval, a quartic Taylor expansion can use positive-part powers
to put every remainder integral on the same interval. -/
private lemma quartic_taylor (f : ℝ → ℝ)
    (hf : ∀ z : ℝ, 0 < z → ContDiffAt ℝ ⊤ f z)
    (h0 : f 1 = 0) (h1 : iteratedDeriv 1 f 1 = 0)
    {e t : ℝ} (he : 0 < e) (ht : t ∈ Set.Icc e 1)
    (hc : ContinuousOn (fun a => -iteratedDeriv 5 f a / 24) (Set.Icc e 1)) :
    f t = (iteratedDeriv 2 f 1 / 2) * (1 - t)^2 +
        (-iteratedDeriv 3 f 1 / 6) * (1 - t)^3 +
        (iteratedDeriv 4 f 1 / 24) * (1 - t)^4 +
      ∫ a in e..1, (max (a - t) 0)^4 * (-iteratedDeriv 5 f a / 24) := by
  let W : ℝ → ℝ := fun a => -iteratedDeriv 5 f a / 24
  let G : ℝ → ℝ := fun a => (max (a - t) 0)^4 * W a
  have hG : ContinuousOn G (Set.Icc e 1) := hinge_continuousOn e t W hc
  have hz : (∫ a in e..t, G a) = 0 := by
    calc
      _ = ∫ _ in e..t, (0 : ℝ) := by
        apply integral_congr
        intro a ha
        rw [Set.uIcc_of_le ht.1] at ha
        simp [G, max_eq_right (sub_nonpos.mpr ha.2)]
      _ = _ := by simp
  have hs := integral_add_adjacent_intervals (μ := volume)
    ((hG.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    ((hG.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
  rw [hz, zero_add] at hs
  change f t = _ + (∫ a in e..1, G a)
  rw [← hs]
  rcases eq_or_lt_of_le ht.2 with h | h
  · subst t
    simp [h0]
  have hD (z : ℝ) (hz : z ∈ Set.Icc t 1) (j : ℕ) :
      iteratedDerivWithin j f (Set.Icc t 1) z = iteratedDeriv j f z :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc h)
      ((hf z (he.trans_le (ht.1.trans hz.1))).of_le le_top) hz
  have hT := taylor_integral_remainder (n := 4) (f := f) (x₀ := 1) (x := t) (by
    rw [Set.uIcc_comm, Set.uIcc_of_le ht.2]
    intro z hz
    exact ((hf z (he.trans_le (ht.1.trans hz.1))).of_le le_top).contDiffWithinAt)
  rw [Set.uIcc_comm, Set.uIcc_of_le ht.2] at hT
  have hpol : taylorWithinEval f 4 (Set.Icc t 1) 1 t =
      (iteratedDeriv 2 f 1 / 2) * (1 - t)^2 +
        (-iteratedDeriv 3 f 1 / 6) * (1 - t)^3 +
        (iteratedDeriv 4 f 1 / 24) * (1 - t)^4 := by
    rw [taylor_within_apply]
    simp [Finset.sum_range_succ, hD 1 ⟨ht.2, le_rfl⟩, h0, h1, smul_eq_mul]
    norm_num [Nat.factorial]
    ring
  rw [hpol] at hT
  have hr : (∫ a in (1 : ℝ)..t, ((t - a)^4 / (4 : ℕ).factorial) •
      iteratedDerivWithin 5 f (Set.Icc t 1) a) = ∫ a in t..1, G a := by
    rw [integral_symm t 1, ← intervalIntegral.integral_neg]
    apply integral_congr
    intro a ha
    rw [Set.uIcc_of_le ht.2] at ha
    simp only [hD a ha, G, W, max_eq_left (sub_nonneg.mpr ha.1), smul_eq_mul]
    norm_num
    ring
  rw [hr] at hT
  linarith only [hT]

-- The second, third and fourth Taylor terms and the remainder all increase
-- under grid refinement, because each is a positive combination of grid tests.
private lemma quadMean_step_of_derivs (f : ℝ → ℝ)
    (hf : ∀ z : ℝ, 0 < z → ContDiffAt ℝ ⊤ f z)
    (h0 : f 1 = 0) (h1 : iteratedDeriv 1 f 1 = 0)
    (hsgn : ∀ (j : ℕ) (t : ℝ), 0 < t → t ≤ 1 → 0 ≤ (-1 : ℝ)^j * iteratedDeriv j f t)
    (n : ℕ) (hn : 0 < n) : quadMean n f ≤ quadMean (n + 1) f := by
  let e : ℝ := 1 / (n + 1 : ℕ)
  have hN : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < n + 1 by omega)
  have he : 0 < e := one_div_pos.mpr (zero_lt_one.trans hN)
  have he' : e < 1 := (div_lt_one (zero_lt_one.trans hN)).mpr hN
  let W : ℝ → ℝ := fun a => -iteratedDeriv 5 f a / 24
  let b : ℝ := iteratedDeriv 2 f 1 / 2
  let c : ℝ := -iteratedDeriv 3 f 1 / 6
  let d : ℝ := iteratedDeriv 4 f 1 / 24
  let P : ℝ → ℝ := fun t => b * (1 - t)^2 + c * (1 - t)^3 + d * (1 - t)^4
  have hcF : ContDiffOn ℝ (5 : ℕ) f (Set.Icc e 1) := fun z hz =>
    ((hf z (he.trans_le hz.1)).of_le le_top).contDiffWithinAt
  have hcD : ContinuousOn (iteratedDeriv 5 f) (Set.Icc e 1) :=
    (hcF.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc he')).congr (fun z hz =>
      (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc he')
        ((hf z (he.trans_le hz.1)).of_le le_top) hz).symm)
  have hcW : ContinuousOn W (Set.Icc e 1) := hcD.neg.div_const 24
  have hW (a : ℝ) (ha : a ∈ Set.Icc e 1) : 0 ≤ W a :=
    div_nonneg (by simpa only [show (-1 : ℝ)^5 = -1 by norm_num, neg_one_mul] using hsgn 5 a (he.trans_le ha.1) ha.2) (by norm_num)
  have hnode (m : ℕ) (hm : 0 < m) (hmn : m ≤ n + 1) (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
      (k : ℝ) / m ∈ Set.Icc e 1 := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hkm := Finset.mem_Icc.mp hk
    exact ⟨(one_div_le_one_div_of_le hm0 (by exact_mod_cast hmn)).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hkm.1) hm0.le),
      (div_le_one hm0).mpr (by exact_mod_cast hkm.2)⟩
  have heval (m : ℕ) (hm : 0 < m) (hmn : m ≤ n + 1) :
      quadMean m f = quadMean m P +
        ∫ a in e..1, quadMean m (fun t => (max (a - t) 0)^4) * W a := by
    calc
      _ = quadMean m (fun t => P t + ∫ a in e..1, (max (a - t) 0)^4 * W a) :=
        quadMean_congr (fun k hk =>
          quartic_taylor f hf h0 h1 he (hnode m hm hmn k hk) hcW)
      _ = _ := by rw [quadMean_add, quadMean_hinge_integral m e he'.le W hcW]
  have hb : 0 ≤ b := div_nonneg (by simpa only [show (-1 : ℝ)^2 = 1 by norm_num, one_mul] using hsgn 2 1 zero_lt_one le_rfl) (by norm_num)
  have hc : 0 ≤ c := div_nonneg (by simpa only [show (-1 : ℝ)^3 = -1 by norm_num, neg_one_mul] using hsgn 3 1 zero_lt_one le_rfl) (by norm_num)
  have hd : 0 ≤ d := div_nonneg (by simpa only [show (-1 : ℝ)^4 = 1 by norm_num, one_mul] using hsgn 4 1 zero_lt_one le_rfl) (by norm_num)
  rw [heval n hn (Nat.le_succ n), heval (n + 1) (Nat.succ_pos n) le_rfl]
  exact add_le_add (quadMean_poly n hn hb hc hd)
    (quadMean_hinge_integral_le n hn e he.le he'.le W hcW hW)

private noncomputable def gridW (p : ℝ) (n k : ℕ) : ℝ :=
  Real.exp (p * (Real.log k - Real.log (↑(n + 1) : ℝ)))

private noncomputable def gridG (n k : ℕ) : ℝ :=
  Real.log (↑(n + 1) : ℝ) - Real.log k

private lemma gridW_eq (p : ℝ) (n k : ℕ) (hk : 0 < k) :
    gridW p n k = ((k : ℝ) / (↑(n + 1) : ℝ))^p := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : (0 : ℝ) < (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_pos n
  unfold gridW
  rw [Real.rpow_def_of_pos (div_pos hk' hm), Real.log_div hk'.ne' hm.ne', mul_comm]

private lemma gridG_eq (n k : ℕ) (hk : 0 < k) :
    gridG n k = -Real.log ((k : ℝ) / (↑(n + 1) : ℝ)) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hm : (↑(n + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  rw [gridG, Real.log_div hk' hm, neg_sub]

private lemma mass_trap (p : ℝ) (hp : 0 < p) (n : ℕ) :
    trapezoidal_integral (fun t : ℝ => t^p) (n + 1) 0 1 =
      ((∑ k ∈ Finset.Icc 1 n, gridW p n k) + 1 / 2) / (↑(n + 1) : ℝ) := by
  have hm : (↑(n + 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h0 : (0 : ℝ)^p = 0 := Real.zero_rpow hp.ne'
  rw [PowerSumDenominator.trapezoid_half_endpoint (fun t : ℝ => t^p) _ (Nat.succ_pos n) h0,
    Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  have hs : (∑ k ∈ Finset.Icc 1 n, (if k = n + 1 then (1 / 2 : ℝ) else 1) *
      ((k : ℝ) / (↑(n + 1) : ℝ))^p) = ∑ k ∈ Finset.Icc 1 n, gridW p n k := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨hk0, hkn⟩ := Finset.mem_Icc.mp hk
    simp only [if_neg (show k ≠ n + 1 by omega), one_mul, gridW_eq p n k hk0]
  rw [hs]
  simp only [div_self hm, Real.one_rpow, mul_one, ite_true]

private lemma log_trap (p : ℝ) (n : ℕ) :
    quadMean (n + 1) (logJet p 0) =
      (∑ k ∈ Finset.Icc 1 n, gridW p n k * (gridG n k)^2) / (↑(n + 1) : ℝ) := by
  have hm : (0 : ℝ) < (↑(n + 1) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [quadMean, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  simp only [div_self hm.ne', logJet_at_one, mul_zero, add_zero, Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  let t := (k : ℝ) / (↑(n + 1) : ℝ)
  have ht : 0 < t := div_pos hk' hm
  have hpw : t^2 * t^(p - 2) = t^p := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
    congr 1
    norm_num
  rw [gridW_eq p n k hk0, gridG_eq n k hk0]
  change (k : ℝ)^2 * logJet p 0 t / (↑(n + 1) : ℝ)^3 =
    t^p * (-Real.log t)^2 / (↑(n + 1) : ℝ)
  rw [logJet_zero, ← hpw]
  dsimp only [t]
  field_simp [hm.ne']

private noncomputable def gridRatio (p : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, gridW p n k * (gridG n k)^2) /
    ((∑ k ∈ Finset.Icc 1 n, gridW p n k) + 1 / 2)

private lemma gridRatio_eq (p : ℝ) (hp : 0 < p) (n : ℕ) :
    gridRatio p n = quadMean (n + 1) (logJet p 0) /
      trapezoidal_integral (fun t : ℝ => t^p) (n + 1) 0 1 := by
  have hm : (↑(n + 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [log_trap, mass_trap p hp, div_div_div_cancel_right₀ hm]
  rfl

private lemma gridRatio_monotone (p : ℝ) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    Monotone (gridRatio p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  apply monotone_nat_of_le_succ
  intro n
  rw [gridRatio_eq p hp0 n, gridRatio_eq p hp0 (n + 1)]
  have hnum := quadMean_step_of_derivs (logJet p 0)
    (fun _ ht => logJet_smooth p ht) (logJet_at_one p) (logJet_deriv_at_one p)
    (fun j _ ht ht' => logJet_sign p hp' j ht ht') (n + 1) (Nat.succ_pos n)
  have hden := power_trap_antitone p hp hp' (Nat.succ_pos n) (Nat.le_succ (n + 1))
  have hnonneg : 0 ≤ quadMean (n + 1) (logJet p 0) := by
    rw [log_trap]
    apply div_nonneg ?_ (by positivity)
    exact Finset.sum_nonneg (fun k hk => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hpos : 0 < trapezoidal_integral (fun t : ℝ => t^p) ((n + 1) + 1) 0 1 := by
    rw [mass_trap p hp0 (n + 1)]
    apply div_pos ?_ (by positivity)
    have hs : 0 ≤ ∑ k ∈ Finset.Icc 1 (n + 1), gridW p (n + 1) k :=
      Finset.sum_nonneg (fun k hk => (Real.exp_pos _).le)
    linarith only [hs]
  exact (div_le_div_of_nonneg_left hnonneg hpos hden).trans
    (div_le_div_of_nonneg_right hnum hpos.le)

end H2Craft

theorem OMA.solution : OMA.R_mo_107534_R2.H2 := by
  intro n hn x hx hx'
  exact PowerSumMonotone.exp_gap_moment_of_monotone_ratio x
    (H2Craft.gridRatio_monotone x hx hx'.le) n (by omega)
