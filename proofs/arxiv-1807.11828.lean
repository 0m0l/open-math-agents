import OMAStatements.S_arxiv_1807_11828
import Mathlib

namespace OMA_H_O
open MeasureTheory Filter

lemma ptR {a k qs x p : ℝ} (hk : 0 < k) (h1 : k ≤ qs / 2) (h2 : k ≤ 1/4) (ha : qs ≤ a) :
    k * x^2 + k * p^2 ≤ a * x^2 + 2 * a * (p * x) + (1 + a) * p^2 := by
  have e1 : 0 ≤ (a - 2*k) * (x+p)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have e2 : 0 ≤ (1 - 3*k) * p^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have e3 : 0 ≤ k * (x + 2*p)^2 := mul_nonneg hk.le (sq_nonneg _)
  nlinarith

lemma ptC {a k M x p : ℝ} (hk : 0 < k) (h1 : 2 * k ≤ 1 + a) (ha : |a| ≤ M) :
    k * x^2 + k * p^2 - (M^2 / k + M + k) * x^2 ≤ a * x^2 + 2 * a * (p * x) + (1 + a) * p^2 := by
  have h3 := abs_le.1 ha
  have e1 : 0 ≤ (1 + a - 2*k) * p^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have e2 : 0 ≤ (M + a) * x^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have e3 : 0 ≤ (k * p + a * x)^2 / k := by positivity
  have e4 : (k * p + a * x)^2 / k = k * p^2 + 2 * a * (p*x) + a^2 / k * x^2 := by
    field_simp
    ring
  have e5 : a^2 / k * x^2 ≤ M^2 / k * x^2 := by
    have : a^2 ≤ M^2 := sq_le_sq' h3.1 h3.2
    gcongr
  nlinarith

lemma expand (q f v : ℂ) (L : ℝ) :
    (q * ((‖f‖^2 : ℝ) : ℂ)).re + L * (q * v * starRingEnd ℂ f).re
      + L * (q * f * starRingEnd ℂ v).re + L^2 * ((1 + q.re) * ‖v‖^2)
    = (q.re * f.re^2 + 2 * q.re * ((L * v.re) * f.re) + (1 + q.re) * (L * v.re)^2)
     + (q.re * f.im^2 + 2 * q.re * ((L * v.im) * f.im) + (1 + q.re) * (L * v.im)^2) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

lemma nsq (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma ev {p C e : ℝ} (hp : p < 0) (he : 0 < e) :
    ∀ᶠ l : ℝ in atTop, C * Real.exp (p * Real.sqrt l) ≤ e := by
  have h : Tendsto (fun l : ℝ => C * Real.exp (p * Real.sqrt l)) atTop (nhds (C * 0)) :=
    (Real.tendsto_exp_atBot.comp
      (Real.tendsto_sqrt_atTop.const_mul_atTop_of_neg hp)).const_mul C
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds he)).mono fun _ h => h.le

lemma fred {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (A B : X →L[ℂ] X) (hB : Function.Bijective B) (hK : IsCompactOperator (A - B))
    (hA : ∀ x, A x = 0 → x = 0) : ∃ e : X ≃L[ℂ] X, ∀ x : X, e x = A x := by
  let b : X ≃L[ℂ] X := ContinuousLinearEquiv.ofBijective B
    (LinearMap.ker_eq_bot.2 hB.1) (LinearMap.range_eq_top.2 hB.2)
  have hb : ∀ x, b x = B x := fun x => rfl
  let T : X →L[ℂ] X := (-(b.symm : X →L[ℂ] X)).comp (A - B)
  have hT : IsCompactOperator T := hK.clm_comp (-(b.symm : X →L[ℂ] X))
  have hTx : ∀ x, x - T x = b.symm (A x) := by
    intro x
    have : T x = -(b.symm (A x - B x)) := rfl
    rw [this, map_sub, ← hb x, b.symm_apply_apply]
    abel
  rcases hT.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℂ) ≠ 0) with h | h
  · exfalso
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have h1 : T x = x := by simpa using hx.apply_eq_smul
    have h2 := hTx x
    rw [h1, sub_self] at h2
    exact hx.2 (hA x (b.symm.map_eq_zero_iff.1 h2.symm))
  · rw [spectrum.mem_resolventSet_iff] at h
    have h3 : Function.Bijective (algebraMap ℂ (X →L[ℂ] X) 1 - T) := by
      obtain ⟨u, hu⟩ := h
      rw [← hu]
      exact (ContinuousLinearEquiv.unitsEquiv ℂ X u).bijective
    have h4 : ∀ x, A x = b ((algebraMap ℂ (X →L[ℂ] X) 1 - T) x) := by
      intro x
      have : (algebraMap ℂ (X →L[ℂ] X) 1 - T) x = x - T x := by simp
      rw [this, hTx, b.apply_symm_apply]
    have h5 : Function.Bijective A := by
      have : (A : X → X) = b ∘ (algebraMap ℂ (X →L[ℂ] X) 1 - T) := funext h4
      rw [this]
      exact b.bijective.comp h3
    exact ⟨ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.2 h5.1) (LinearMap.range_eq_top.2 h5.2), fun x => rfl⟩

lemma nrm {D : Type*} [MeasurableSpace D] {μ : Measure D} (g : Lp ℂ 2 μ) :
    ∫ t, ‖g t‖^2 ∂μ = ‖g‖^2 := by
  have h := @inner_self_eq_norm_sq ℂ _ _ _ _ g
  rw [L2.inner_def, ← integral_re (L2.integrable_inner g g)] at h
  rw [← h]
  congr 1
  ext t
  exact (@inner_self_eq_norm_sq ℂ _ _ _ _ (g t)).symm

lemma intg {D : Type*} [MeasurableSpace D] {μ : Measure D} (g h : Lp ℂ 2 μ) :
    Integrable (fun t => g t * starRingEnd ℂ (h t)) μ := by
  have := L2.integrable_inner (𝕜 := ℂ) h g
  simpa only [RCLike.inner_apply] using this

lemma cs {D : Type*} [MeasurableSpace D] {μ : Measure D} (g h : Lp ℂ 2 μ) :
    ‖∫ t, g t * starRingEnd ℂ (h t) ∂μ‖ ≤ ‖h‖ * ‖g‖ := by
  have := norm_inner_le_norm (𝕜 := ℂ) h g
  rw [L2.inner_def] at this
  simpa only [RCLike.inner_apply] using this

end OMA_H_O

set_option maxHeartbeats 2000000 in
open MeasureTheory Filter OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_11828.main := by
  intro D _ μ R q M_q q_min q_star s_im X _ _ _ toL2 A B pS hR hq hM hqm hqmin hs0 hs hqs _ hinj
    hB hK hpS hKir h1 h2
  obtain ⟨l1, hl1, hB⟩ := hB
  obtain ⟨C, hC, θ, hθ, hpS⟩ := hpS
  obtain ⟨c, hc, d, hd, hKir⟩ := hKir
  obtain ⟨k, hk, k1, k2, k3⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ q_star / 2 ∧ k ≤ 1/4 ∧ 2 * k ≤ 1 + q_min := by
    refine ⟨min (min (q_star/2) (1/4)) ((1+q_min)/2), ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · linarith [min_le_right (min (q_star/2) (1/4)) ((1+q_min)/2)]
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖q t‖ ≤ M :=
    ⟨|M_q|, abs_nonneg _, fun t => (hM t).trans (le_abs_self _)⟩
  obtain ⟨K, hKd⟩ : ∃ K, K = M^2 / k + M + k := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKd]; positivity
  have E1 := ev (p := -θ) (C := C) (e := k/8) (by linarith) (by linarith)
  have E2 := ev (p := -2*d) (C := c * M * (K+1)) (e := k/8) (by linarith) (by linarith)
  obtain ⟨l2, hl2⟩ := eventually_atTop.1 (E1.and E2)
  refine ⟨max l1 l2, lt_max_of_lt_left hl1, fun lam hlam => ?_⟩
  have hlam1 : l1 ≤ lam := (le_max_left _ _).trans hlam
  have hl0 : 0 < lam := lt_of_lt_of_le hl1 hlam1
  obtain ⟨e1, e2⟩ := hl2 lam ((le_max_right _ _).trans hlam)
  refine fred (A lam) (B lam) (hB lam hlam1) (hK lam hl0) fun x hx => ?_
  have p0 := hpS lam hl0 (toL2 x).2
  have i0 := hKir lam hl0 x hx
  have i1 := h1 lam hl0 x hx
  have i2 := h2 lam hl0 x hx
  suffices hz : (toL2 x).1 = 0 ∧ (toL2 x).2 = 0 by
    apply hinj
    rw [map_zero]
    exact Prod.ext hz.1 hz.2
  generalize (toL2 x).1 = v at *
  generalize (toL2 x).2 = f at *
  generalize pS lam f = g at *
  have hb : ∀ h : D → ℂ, Integrable h μ → Integrable (fun t => q t * h t) μ := fun h hh =>
    (hh.norm.const_mul M).mono' (hq.aestronglyMeasurable.mul hh.1) (ae_of_all _ fun t => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))
  have nf : Integrable (fun t => ‖f t‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have nv : Integrable (fun t => ‖v t‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have hre : ∀ t, |(q t).re| ≤ M := fun t => (Complex.abs_re_le_norm _).trans (hM t)
  have hrm : Measurable fun t => (q t).re := Complex.measurable_re.comp hq
  have J1 : Integrable (fun t => q t * ((‖f t‖^2 : ℝ) : ℂ)) μ := hb _ nf.ofReal
  have J2 : Integrable (fun t => q t * v t * starRingEnd ℂ (f t)) μ := by
    simpa only [mul_assoc] using hb _ (intg v f)
  have J3 : Integrable (fun t => q t * f t * starRingEnd ℂ (v t)) μ := by
    simpa only [mul_assoc] using hb _ (intg f v)
  have J4 : Integrable (fun t => (1 + (q t).re) * ‖v t‖^2) μ :=
    (nv.const_mul (1+M)).mono' ((measurable_const.add hrm).aestronglyMeasurable.mul nv.1)
      (ae_of_all _ fun t => by
        have := abs_le.1 (hre t)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v t‖)]
        exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (sq_nonneg _))
  have R1 : ∫ t, (q t * ((‖f t‖^2 : ℝ) : ℂ)).re ∂μ = (∫ t, q t * ((‖f t‖^2 : ℝ) : ℂ) ∂μ).re :=
    integral_re J1
  have R2 : ∫ t, (q t * v t * starRingEnd ℂ (f t)).re ∂μ
      = (∫ t, q t * v t * starRingEnd ℂ (f t) ∂μ).re := integral_re J2
  have R3 : ∫ t, (q t * f t * starRingEnd ℂ (v t)).re ∂μ
      = (∫ t, q t * f t * starRingEnd ℂ (v t) ∂μ).re := integral_re J3
  have J1' : Integrable (fun t => (q t * ((‖f t‖^2 : ℝ) : ℂ)).re) μ := J1.re
  have J2' : Integrable (fun t => lam * (q t * v t * starRingEnd ℂ (f t)).re) μ :=
    Integrable.const_mul J2.re lam
  have J3' : Integrable (fun t => lam * (q t * f t * starRingEnd ℂ (v t)).re) μ :=
    Integrable.const_mul J3.re lam
  have J4' := J4.const_mul (lam^2)
  have nc : Integrable (Rᶜ.indicator fun t => ‖f t‖^2) μ := nf.indicator hR.compl
  have main : ∫ t, (k * ‖f t‖^2 + k * lam^2 * ‖v t‖^2 - K * Rᶜ.indicator (fun t => ‖f t‖^2) t) ∂μ
      ≤ ∫ t, ((q t * ((‖f t‖^2 : ℝ) : ℂ)).re + lam * (q t * v t * starRingEnd ℂ (f t)).re
      + lam * (q t * f t * starRingEnd ℂ (v t)).re + lam^2 * ((1 + (q t).re) * ‖v t‖^2)) ∂μ := by
    refine integral_mono (((nf.const_mul k).add (nv.const_mul (k*lam^2))).sub (nc.const_mul K))
      (((J1'.add J2').add J3').add J4') fun t => ?_
    beta_reduce
    rw [expand]
    by_cases ht : t ∈ R
    · rw [Set.indicator_of_notMem (by simpa using ht), nsq, nsq]
      have a1 := ptR (x := (f t).re) (p := lam * (v t).re) hk k1 k2 (hqs t ht)
      have a2 := ptR (x := (f t).im) (p := lam * (v t).im) hk k1 k2 (hqs t ht)
      linarith
    · rw [Set.indicator_of_mem (by simpa using ht), nsq, nsq]
      have a0 : 2 * k ≤ 1 + (q t).re := by linarith [hqmin t]
      have a1 := ptC (x := (f t).re) (p := lam * (v t).re) hk a0 (hre t)
      have a2 := ptC (x := (f t).im) (p := lam * (v t).im) hk a0 (hre t)
      rw [← hKd] at a1 a2
      linarith
  have S1 : Integrable (fun t => k * ‖f t‖^2 + k * lam^2 * ‖v t‖^2) μ :=
    (nf.const_mul k).add (nv.const_mul (k*lam^2))
  have S2 : Integrable (fun t => (q t * ((‖f t‖^2 : ℝ) : ℂ)).re
      + lam * (q t * v t * starRingEnd ℂ (f t)).re) μ := J1'.add J2'
  have S3 : Integrable (fun t => (q t * ((‖f t‖^2 : ℝ) : ℂ)).re
      + lam * (q t * v t * starRingEnd ℂ (f t)).re
      + lam * (q t * f t * starRingEnd ℂ (v t)).re) μ := S2.add J3'
  rw [integral_sub S1 (nc.const_mul K),
    integral_add (nf.const_mul k) (nv.const_mul (k*lam^2)),
    integral_add S3 J4', integral_add S2 J3', integral_add J1' J2'] at main
  simp only [integral_const_mul] at main
  rw [integral_indicator hR.compl, R1, R2, R3, nrm, nrm, i1] at main
  have hsplit := integral_add_compl hR nf
  rw [nrm] at hsplit
  have ha0 : 0 ≤ ∫ t in R, ‖f t‖^2 ∂μ := integral_nonneg fun t => sq_nonneg _
  have hb0 : 0 ≤ ∫ t in Rᶜ, ‖f t‖^2 ∂μ := integral_nonneg fun t => sq_nonneg _
  have hq1 : ∫ t in R, |(q t).re| * ‖f t‖^2 ∂μ ≤ M * ∫ t in R, ‖f t‖^2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity)
      (nf.integrableOn.const_mul M) (ae_of_all _ fun t => ?_)
    exact mul_le_mul_of_nonneg_right (hre t) (sq_nonneg _)
  have c1 := (Complex.abs_re_le_norm _).trans (cs g f)
  have c2 := (Complex.abs_re_le_norm _).trans (cs g v)
  have c1' := (abs_le.1 c1).1
  have c2' := (abs_le.1 c2).1
  simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul] at main i2
  generalize (∫ t, g t * starRingEnd ℂ (f t) ∂μ).re = z1 at *
  generalize (∫ t, g t * starRingEnd ℂ (v t) ∂μ).re = z2 at *
  generalize (∫ t, q t * f t * starRingEnd ℂ (v t) ∂μ).re = z3 at *
  generalize (∫ t, q t * v t * starRingEnd ℂ (f t) ∂μ).re = z4 at *
  generalize (∫ t, (1 + (q t).re) * ‖v t‖^2 ∂μ) = z5 at *
  generalize (∫ t in R, |(q t).re| * ‖f t‖^2 ∂μ) = z6 at *
  generalize (∫ t in R, ‖f t‖^2 ∂μ) = a at *
  generalize (∫ t in Rᶜ, ‖f t‖^2 ∂μ) = b at *
  have hEp : 0 < Real.exp (-2*d*Real.sqrt lam) := Real.exp_pos _
  generalize Real.exp (-2*d*Real.sqrt lam) = E at *
  generalize C * Real.exp (-θ*Real.sqrt lam) = ep at *
  have hF := norm_nonneg f
  have hV := norm_nonneg v
  have hg : ‖g‖ ≤ k/8 * ‖f‖ := p0.trans (mul_le_mul_of_nonneg_right e1 hF)
  have hb1 : b ≤ c * E * (M * a) := i0.trans (mul_le_mul_of_nonneg_left hq1 (by positivity))
  have hb2 : (K+1) * b ≤ k/8 * a := by
    calc (K+1) * b ≤ (K+1) * (c * E * (M * a)) := mul_le_mul_of_nonneg_left hb1 (by linarith)
      _ = c * M * (K+1) * E * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e2 ha0
  have t1 : -z1 ≤ k/8 * ‖f‖^2 := by
    have := mul_le_mul_of_nonneg_left hg hF
    linarith
  have t2 : lam * -z2 ≤ k/8 * (‖f‖^2 + (lam * ‖v‖)^2) := by
    have u1 := mul_le_mul_of_nonneg_left hg hV
    have u2 : lam * -z2 ≤ lam * (‖v‖ * (k/8 * ‖f‖)) :=
      mul_le_mul_of_nonneg_left (by linarith) hl0.le
    have u3 : 0 ≤ k/8 * ((‖f‖ - lam*‖v‖)^2 + ‖f‖^2 + (lam*‖v‖)^2) := by positivity
    linarith
  have t3 := mul_le_mul_of_nonneg_left i2 hl0.le
  have t4 : k * ‖f‖^2 + k * (lam*‖v‖)^2 - K * b ≤ -z1 + lam * -z2 := by linarith
  have t5 : 0 ≤ k * b := mul_nonneg hk.le hb0
  have t6 : k * a + k * b = k * ‖f‖^2 := by rw [← hsplit]; ring
  have t7 : 0 ≤ k * (lam*‖v‖)^2 := by positivity
  have t8 : 0 ≤ k * ‖f‖^2 := by positivity
  have w1 : k * ‖f‖^2 = 0 := by linarith
  have w2 : k * (lam*‖v‖)^2 = 0 := by linarith
  constructor
  · have := (mul_eq_zero.1 w2).resolve_left hk.ne'
    have := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).resolve_left hl0.ne'
    exact norm_eq_zero.1 this
  · have := (mul_eq_zero.1 w1).resolve_left hk.ne'
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
