import OMAStatements.S_mo_283687

open OMA.S_mo_283687
open Filter Set MeasureTheory Real Metric
open scoped Topology ENNReal ComplexConjugate

namespace OMA.P_mo_283687

lemma transition (z : ℂ) (hz : z ≠ 0) : fs z = fs z⁻¹ + Real.log (‖z‖ ^ 2) := by
  have hp : 0 < ‖z‖ ^ 2 := by positivity
  unfold fs
  rw [norm_inv, ← Real.log_mul (by positivity : (1 + ‖z‖⁻¹ ^ 2) ≠ 0) hp.ne']
  congr 1
  field_simp
  ring

lemma fscont : Continuous fs := by
  unfold fs
  exact (by fun_prop : Continuous fun z : ℂ ↦ 1 + ‖z‖ ^ 2).log (fun z ↦ by positivity)

lemma fsnonneg (z : ℂ) : 0 ≤ fs z := Real.log_nonneg (by nlinarith [sq_nonneg ‖z‖])

lemma submean : ContinuousSubharmonic fs := by
  refine ⟨fscont, fun z ↦ ?_⟩
  let g : ℂ → ℂ := fun y ↦ (1 + conj z * y)^2 / ((1 + ‖z‖^2 : ℝ) : ℂ)
  have hg : Continuous g := by
    dsimp [g]
    apply Continuous.div_const
    fun_prop
  have hd : 0 < 1 + ‖z‖^2 := by positivity
  have hnorm (y : ℂ) : ‖g y‖ = Complex.normSq (1 + conj z * y) / (1 + ‖z‖^2) := by
    change ‖(1 + conj z * y)^2 / ((1 + ‖z‖^2 : ℝ) : ℂ)‖ = _
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, Complex.normSq_eq_norm_sq]
  have hc : ‖g z‖ = 1 + ‖z‖^2 := by
    rw [hnorm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
    field_simp <;> ring
  have hne : g z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    linarith
  have hev : ∀ᶠ y in 𝓝 z, g y ≠ 0 := hg.continuousAt.eventually_ne hne
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨δ, hδ, fun r hr hrd ↦ ?_⟩
  have hn : ∀ y ∈ closedBall z |r|, g y ≠ 0 := fun y hy ↦
    hball y (closedBall_subset_ball (by rwa [abs_of_pos hr]) hy)
  have ha : AnalyticOnNhd ℂ g (closedBall z |r|) := by
    intro y _
    dsimp [g]
    apply AnalyticAt.div_const
    fun_prop
  rw [← (show Real.log ‖g z‖ = fs z by rw [hc]; rfl), ← ha.circleAverage_log_norm_of_ne_zero hn]
  apply circleAverage_mono
  · apply ContinuousOn.circleIntegrable'
    exact (hg.norm.continuousOn.log fun y hy ↦ norm_ne_zero_iff.mpr (hn y (sphere_subset_closedBall hy)))
  · exact fscont.continuousOn.circleIntegrable'
  · intro y hy
    apply Real.log_le_log (norm_pos_iff.mpr (hn y (sphere_subset_closedBall hy)))
    rw [hnorm, div_le_iff₀ hd]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (z.re - y.re), sq_nonneg (z.im - y.im)]

lemma disk_bound (a : ℂ → EReal) (ha : UpperSemicontinuous a) (ht : ∀ z, a z ≠ ⊤) :
    ∃ A : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → a z ≤ (A : EReal) := by
  obtain ⟨p, hp, hm⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (s := closedBall (0 : ℂ) 1) ⟨0, by simp⟩ (isCompact_closedBall _ _) (ha.upperSemicontinuousOn _)
  refine ⟨(a p).toReal, fun z hz ↦ ?_⟩
  exact (hm (by simpa [mem_closedBall, dist_zero_right] using hz)).trans (EReal.le_coe_toReal (ht p))

lemma minweights : MinimalOOneWeights fs fs := by
  intro a b ha hb hat hbt hab
  obtain ⟨A, hA⟩ := disk_bound a ha hat
  obtain ⟨B, hB⟩ := disk_bound b hb hbt
  let C := max A B
  have hsmall {f : ℂ → EReal} {K : ℝ} (hK : K ≤ C)
      (h : ∀ z : ℂ, ‖z‖ ≤ 1 → f z ≤ (K : EReal)) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      f z ≤ (↑(fs z + C) : EReal) :=
    (h z hz).trans (EReal.coe_le_coe_iff.mpr (by linarith [fsnonneg z]))
  have aux {f k : ℂ → EReal} (hfk : OOneWeights f k)
      (hf : ∀ z : ℂ, ‖z‖ ≤ 1 → f z ≤ (↑(fs z + C) : EReal))
      (hk : ∀ z : ℂ, ‖z‖ ≤ 1 → k z ≤ (↑(fs z + C) : EReal)) :
      ∀ z, f z ≤ (↑(fs z + C) : EReal) := by
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · exact hf z hz
    have hn : z ≠ 0 := by rintro rfl; simp at hz
    have hi : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hz))
    rw [hfk z hn]
    calc
      _ ≤ (↑(fs z⁻¹ + C) : EReal) + ↑(Real.log (‖z‖ ^ 2)) :=
        add_le_add_left (hk _ hi) _
      _ = _ := by rw [← EReal.coe_add, transition z hn]; congr 1; ring
  have hba : OOneWeights b a := by
    intro z hz
    have h := hab z⁻¹ (inv_ne_zero hz)
    rw [inv_inv, norm_inv, inv_pow, Real.log_inv] at h
    rw [h, add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
  exact ⟨C, aux hab (hsmall (le_max_left _ _) hA) (hsmall (le_max_right _ _) hB),
    aux hba (hsmall (le_max_right _ _) hB) (hsmall (le_max_left _ _) hA)⟩

lemma notpluri : ¬ PluriharmonicAt fs 0 := by
  rintro ⟨g, hg, he⟩
  have hh : InnerProductSpace.HarmonicAt fs 0 := (InnerProductSpace.harmonicAt_congr_nhds he).mpr hg.harmonicAt_re
  obtain ⟨δ, hd, hball⟩ := Metric.eventually_nhds_iff_ball.mp hh.eventually
  have hr : 0 < δ / 2 := by positivity
  have ha : InnerProductSpace.HarmonicOnNhd fs (closedBall 0 |δ / 2|) :=
    fun y hy ↦ hball y (closedBall_subset_ball (by rw [abs_of_pos hr]; linarith) hy)
  have h := ha.circleAverage_eq
  rw [circleAverage_const_on_circle (a := Real.log (1 + (δ / 2)^2)) (fun y hy ↦ by
    have hy' : ‖y‖ = δ / 2 := by simpa [mem_sphere, dist_zero_right, abs_of_pos hr] using hy
    simp [fs, hy']), show fs 0 = 0 by simp [fs]] at h
  have hp : 0 < Real.log (1 + (δ / 2)^2) := Real.log_pos (by nlinarith)
  linarith

lemma weight_shift (t : EReal) (s : ℝ) :
    multiplierWeight (t + s) = multiplierWeight t * ENNReal.ofReal (Real.exp (-2*s)) := by
  induction t with
  | bot => simp [multiplierWeight, ENNReal.top_mul, ENNReal.ofReal_ne_zero_iff, Real.exp_pos]
  | top => simp [multiplierWeight]
  | coe t =>
    simp only [← EReal.coe_add, multiplierWeight, EReal.coe_ne_bot, EReal.coe_ne_top, if_false, EReal.toReal_coe]
    rw [show -2*(t+s) = -2*t + -2*s by ring, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma shift_le {n : ℕ} (x : Fin n → ℂ) (φ : (Fin n → ℂ) → EReal)
    (ψ : (Fin n → ℂ) → ℝ) (hp : ContinuousAt ψ x) :
    MultiplierGerms φ x ⊆ MultiplierGerms (fun y ↦ φ y + (ψ y : EReal)) x := by
  intro f hf
  obtain ⟨hf, r, hr, hi⟩ := hf
  have he : ∀ᶠ y in 𝓝 x, ψ x - 1 < ψ y :=
    continuousAt_const.eventually_lt hp (by linarith)
  obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff_ball.mp he
  let R := min r d
  let K := ENNReal.ofReal (Real.exp (-2 * (ψ x - 1)))
  have hK : K ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨hf, R, lt_min hr hd, ?_⟩
  calc
    _ ≤ ∫⁻ y in ball x R, (ENNReal.ofReal (‖f y‖^2) * multiplierWeight (φ y)) * K := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [weight_shift, ← mul_assoc]
      gcongr
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      linarith [hb y (ball_subset_ball (min_le_right _ _) hy)]
    _ = (∫⁻ y in ball x R, ENNReal.ofReal (‖f y‖^2) * multiplierWeight (φ y)) * K :=
      lintegral_mul_const' _ _ hK
    _ < ∞ := ENNReal.mul_lt_top (lt_of_le_of_lt (lintegral_mono_set (ball_subset_ball (min_le_left _ _))) hi) hK.lt_top

end OMA.P_mo_283687

open OMA.P_mo_283687

theorem OMA.solution : type_of% @OMA.S_mo_283687.main := by
  refine ⟨⟨?_, ?_, submean, minweights, notpluri⟩, ?_⟩
  · refine ⟨1, Polynomial.X, Polynomial.X, 1, ?_, ?_, ?_, ?_⟩
    · intro z hz; simp [hz]
    · intro z hz; simp
    · simp
    · simp
  · intro z hz
    change (fs z : EReal) = (fs z⁻¹ : EReal) + ↑(Real.log (‖z‖ ^ 2))
    rw [← EReal.coe_add, transition z hz]
  · intro n x φ ψ h
    obtain ⟨g, hg, he⟩ := h
    have hp : ContinuousAt ψ x := (Complex.continuous_re.continuousAt.comp hg.continuousAt).congr he.symm
    apply le_antisymm _ (shift_le x φ ψ hp)
    have h := shift_le x (fun y ↦ φ y + (ψ y : EReal)) (fun y ↦ -ψ y) hp.neg
    simpa only [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] using h
