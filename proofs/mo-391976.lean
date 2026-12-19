import OMAStatements.S_mo_391976

open OMA.S_mo_391976
open Filter

namespace OMA.P_mo_391976

lemma Taylor (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 4))
    (e : ℝ) (he : 0 < e) :
    ∃ p : ℂ → ℂ, Differentiable ℂ p ∧ ∀ z, ‖z‖ < 3 → ‖p z - f z‖ < e := by
  have h₁ : DifferentiableOn ℂ f (Metric.closedBall 0 (7 / 2 : NNReal)) :=
    hf.mono (Metric.closedBall_subset_ball (by norm_num))
  have h₂ := h₁.hasFPowerSeriesOnBall (by norm_num)
  have h₃ := h₂.tendstoUniformlyOn (r' := 3) (by
    apply ENNReal.coe_lt_coe.mpr
    exact_mod_cast (show (3 : ℝ) < 7 / 2 by norm_num))
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h₃ e he).exists
  refine ⟨(cauchyPowerSeries f 0 (7 / 2 : NNReal)).partialSum n, ?_, ?_⟩
  · change Differentiable ℂ (fun z : ℂ => (cauchyPowerSeries f 0 (7 / 2 : NNReal)).partialSum n z)
    simp only [FormalMultilinearSeries.partialSum, cauchyPowerSeries,
      ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const]
    fun_prop
  · intro z hz
    have h := hn z (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    simpa [dist_eq_norm, norm_sub_rev] using h

lemma intervalApprox (f : ℂ → ℂ) (hf : Continuous f) (e : ℝ) (he : 0 < e) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ x ∈ Set.Icc (1 : ℝ) 7, ‖q x - f x‖ < e := by
  obtain ⟨a, ha⟩ := exists_polynomial_near_of_continuousOn 1 7
    (fun x => (f x).re) (by have : Continuous (fun x : ℝ => (f x).re) := by fun_prop
                            exact this.continuousOn) (e / 2) (by positivity)
  obtain ⟨b, hb⟩ := exists_polynomial_near_of_continuousOn 1 7
    (fun x => (f x).im) (by have : Continuous (fun x : ℝ => (f x).im) := by fun_prop
                            exact this.continuousOn) (e / 2) (by positivity)
  let q := fun z : ℂ => (a.map Complex.ofRealHom).eval z +
    (b.map Complex.ofRealHom).eval z * Complex.I
  refine ⟨q, ?_, ?_⟩
  · exact (a.map Complex.ofRealHom).differentiable.add
      ((b.map Complex.ofRealHom).differentiable.mul (differentiable_const Complex.I))
  · intro x hx
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    have ha' : (a.map Complex.ofRealHom).eval (x : ℂ) = Complex.ofReal (a.eval x) :=
      Polynomial.eval_map_apply (p := a) Complex.ofRealHom x
    have hb' : (b.map Complex.ofRealHom).eval (x : ℂ) = Complex.ofReal (b.eval x) :=
      Polynomial.eval_map_apply (p := b) Complex.ofRealHom x
    simp [q, ha', hb', Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
    linarith [ha x hx, hb x hx]

lemma cutoff (d : ℝ) (hd : 0 < d) :
    ∃ w : ℂ → ℂ, Differentiable ℂ w ∧
      (∀ z, ‖z‖ < 1 → ‖1 - w z‖ ≤ d) ∧
      (∀ x : ℝ, ‖1 - w x‖ ≤ 1) ∧
      (∀ x : ℝ, 3 ≤ x → ‖w x‖ ≤ d) := by
  obtain ⟨t, ht, htd⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
      (gt_mem_nhds (show 0 < d / 2 by positivity)))).exists
  let w := fun z : ℂ => Complex.exp (-Complex.exp ((t : ℂ) * (z - 2)))
  have hw (x : ℝ) : w x = (Real.exp (-Real.exp (t * (x - 2))) : ℂ) := by
    simp [w, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub]
  refine ⟨w, by fun_prop, ?_, ?_, ?_⟩
  · intro z hz
    have h : ‖Complex.exp ((t : ℂ) * (z - 2))‖ ≤ Real.exp (-t) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hr : z.re ≤ 1 := (Complex.re_le_norm z).trans hz.le
      simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
      nlinarith
    rw [show 1 - w z = -(Complex.exp (-Complex.exp ((t : ℂ) * (z - 2))) - 1) by
      simp [w]]
    rw [norm_neg]
    have hh := Complex.norm_exp_sub_one_le (x := -Complex.exp ((t : ℂ) * (z - 2))) (by
      rw [norm_neg]
      exact h.trans (Real.exp_le_one_iff.mpr (by linarith)))
    rw [norm_neg] at hh
    linarith
  · intro x
    rw [hw, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h₁ := Real.exp_pos (-Real.exp (t * (x - 2)))
    have h₂ : Real.exp (-Real.exp (t * (x - 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos (t * (x - 2))])
    rw [abs_of_nonneg (by linarith)]
    linarith
  · intro x hx
    rw [hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h₁ : t ≤ t * (x - 2) := by nlinarith
    have h₂ : t ≤ Real.exp (t * (x - 2)) := by
      linarith [Real.add_one_le_exp t, Real.exp_le_exp.mpr h₁]
    linarith [Real.exp_le_exp.mpr (neg_le_neg h₂)]

end OMA.P_mo_391976

open OMA.P_mo_391976

theorem OMA.solution : type_of% @OMA.S_mo_391976.main := by
  intro f hf ha e he
  obtain ⟨p, hp, hap⟩ := Taylor f ha (e / 4) (by positivity)
  obtain ⟨q, hq, haq⟩ := intervalApprox f hf (e / 4) (by positivity)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 7).exists_bound_of_continuousOn
    (f := fun z => q z - p z) ((hq.continuous.sub hp.continuous).continuousOn)
  let B := |M| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have bound (z : ℂ) (hz : ‖z‖ ≤ 7) : ‖q z - p z‖ ≤ B := by
    have h := hM z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    dsimp [B]
    linarith [le_abs_self M]
  obtain ⟨w, hw, hwd, hwreal, hwfar⟩ := cutoff (e / (4 * B)) (by positivity)
  refine ⟨fun z => p z + (1 - w z) * (q z - p z), by fun_prop, ?_⟩
  have hmul (a b : ℝ) (ha : a ≤ e / (4 * B)) (hb : b ≤ B) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
      a * b ≤ e / 4 := by
    calc
      a * b ≤ (e / (4 * B)) * B := mul_le_mul ha hb hb0 (by positivity)
      _ = e / 4 := by field_simp
  intro z hz
  have herr : ‖p z + (1 - w z) * (q z - p z) - f z‖ ≤
      ‖p z - f z‖ + ‖1 - w z‖ * ‖q z - p z‖ := by
    rw [← norm_mul, show p z + (1 - w z) * (q z - p z) - f z =
      (p z - f z) + (1 - w z) * (q z - p z) by ring]
    exact norm_add_le _ _
  rcases hz with hz | ⟨x, hx, rfl⟩
  · have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    linarith [hap z (by linarith), hmul _ _ (hwd z hz') (bound z (by linarith))
      (norm_nonneg _) (norm_nonneg _)]
  · have hnorm : ‖(x : ℂ)‖ = x := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
    have hq' := haq x hx
    by_cases h : x < 3
    · have hp' := hap x (by rwa [hnorm])
      have hqp : ‖q x - p x‖ ≤ ‖q x - f x‖ + ‖p x - f x‖ := by
        rw [show q (x : ℂ) - p x = (q x - f x) - (p x - f x) by ring]
        exact norm_sub_le _ _
      have hprod := mul_le_of_le_one_left (norm_nonneg (q (x : ℂ) - p x)) (hwreal x)
      linarith
    · rw [show p (x : ℂ) + (1 - w x) * (q x - p x) - f x =
        (q x - f x) + w x * (p x - q x) by ring]
      have h := norm_add_le (q (x : ℂ) - f x) (w x * (p x - q x))
      rw [norm_mul, norm_sub_rev (p (x : ℂ))] at h
      linarith [hmul _ _ (hwfar x (by linarith)) (bound x (by rw [hnorm]; exact hx.2))
        (norm_nonneg _) (norm_nonneg _)]
