import OMAStatements.S_mo_327572
open OMA.S_mo_327572
open Filter Topology
open scoped ENNReal
namespace LegendreProof

noncomputable def b (n : ℕ) : ℂ := Ring.choose (-1 / 2 : ℂ) n

noncomputable def c (n : ℕ) : ℂ := b n ^ 2

lemma b_succ (n : ℕ) : ((n : ℂ) + 1) * b (n + 1) = (-1 / 2 - n) * b n := by
  let r : ℂ := -1 / 2
  have hn := Ring.descPochhammer_eq_factorial_smul_choose r n
  have hs := Ring.descPochhammer_eq_factorial_smul_choose r (n + 1)
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, hn] at hs
  simp only [pow_one, pow_zero, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_one] at hs
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  change ((n : ℂ) + 1) * Ring.choose r (n + 1) = (r - n) * Ring.choose r n
  apply mul_left_cancel₀ hf
  linear_combination -hs

lemma c_succ (n : ℕ) :
    4 * ((n : ℂ) + 1) ^ 2 * c (n + 1) = (2 * (n : ℂ) + 1) ^ 2 * c n := by
  unfold c
  linear_combination 4 * (((n : ℂ) + 1) * b (n + 1) + (-1 / 2 - n) * b n) * b_succ n

lemma b_bound (n : ℕ) : ‖b n‖ ≤ 1 := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    have h := congrArg (fun z : ℂ => ‖z‖) (b_succ n)
    rw [norm_mul, norm_mul] at h
    have h₁ : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h₂ : ‖(-1 / 2 : ℂ) - n‖ = 1 / 2 + (n : ℝ) := by
      have hz : (-1 / 2 : ℂ) - n = ((-(1 / 2 + (n : ℝ)) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    rw [h₁, h₂] at h
    have hm := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 / 2 + (n : ℝ) by positivity)
    have hc : ((n : ℝ) + 1) * ‖b (n + 1)‖ ≤ ((n : ℝ) + 1) * 1 := by linarith
    exact le_of_mul_le_mul_left hc (by positivity)

lemma omegaSeries : HasFPowerSeriesAt Omega1 (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hr : (1 : ℝ≥0∞) ≤ p.radius := by
    have h := p.le_radius_of_bound 1 (r := 1)
    apply h
    intro n
    simp only [NNReal.coe_one, one_pow, mul_one, p, FormalMultilinearSeries.ofScalars_norm,
      c, norm_pow]
    nlinarith [b_bound n, norm_nonneg (b n),
      mul_le_mul_of_nonneg_left (b_bound n) (norm_nonneg (b n))]
  have hp := p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hr)
  have he : p.sum = Omega1 := by
    funext z
    simp only [p, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, Omega1, c, b]
  rw [← he]
  exact hp.hasFPowerSeriesAt

lemma series_jet {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0) (n : ℕ) :
    iteratedDeriv n f 0 = (n.factorial : ℂ) * a n := by
  have hp := h.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt
  have hq := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => 1)) hp
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at hq
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [mul_comm]
  exact (div_eq_iff hn).mp hq.symm

noncomputable def A (z : ℂ) : ℂ := 4 * z * (1 - z)

noncomputable def B (z : ℂ) : ℂ := 4 * (1 - 2 * z)

noncomputable def ode (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  A z * deriv (deriv f) z + B z * deriv f z - f z

noncomputable def jetExpr (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  A z * iteratedDeriv (n + 2) f z +
    ((n : ℂ) + 1) * (B z * iteratedDeriv (n + 1) f z) -
    (2 * (n : ℂ) + 1) ^ 2 * iteratedDeriv n f z

lemma A_deriv (z : ℂ) : HasDerivAt A (B z) z := by
  have hd := ((hasDerivAt_id z).const_mul (4 : ℂ)).mul
    ((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z))
  rw [show B z = 4 * 1 * (1 - z) + 4 * z * (0 - 1) by unfold B; ring]
  exact hd

lemma B_deriv (z : ℂ) : HasDerivAt B (-8) z := by
  have hd := ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (2 : ℂ))).const_mul
    (4 : ℂ)
  rw [show (-8 : ℂ) = 4 * (0 - 2 * 1) by norm_num]
  exact hd

lemma jet_analytic {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using ha
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

lemma jet_deriv {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z) (n : ℕ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f z) z := by
  rw [iteratedDeriv_succ]
  exact (jet_analytic ha n).differentiableAt.hasDerivAt

lemma jetExpr_deriv {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z) (n : ℕ) :
    HasDerivAt (jetExpr f n) (jetExpr f (n + 1) z) z := by
  have hd := (((A_deriv z).mul (jet_deriv ha (n + 2))).add
      (((B_deriv z).mul (jet_deriv ha (n + 1))).const_mul ((n : ℂ) + 1))).sub
      ((jet_deriv ha n).const_mul ((2 * (n : ℂ) + 1) ^ 2))
  rw [show jetExpr f (n + 1) z =
      B z * iteratedDeriv (n + 2) f z + A z * iteratedDeriv (n + 2 + 1) f z +
        ((n : ℂ) + 1) * (-8 * iteratedDeriv (n + 1) f z + B z * iteratedDeriv (n + 1 + 1) f z) -
        (2 * (n : ℂ) + 1) ^ 2 * iteratedDeriv (n + 1) f z by
    simp only [jetExpr, Nat.cast_add, Nat.cast_one]
    ring]
  exact hd

lemma ode_jet_eventually {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n (ode f) =ᶠ[𝓝 0] jetExpr f n := by
  induction n with
  | zero =>
    have h₁ : iteratedDeriv 1 f = deriv f := by
      rw [show 1 = 0 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero]
    have h₂ : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, h₁]
    apply Filter.Eventually.of_forall
    intro z
    simp [ode, jetExpr, iteratedDeriv_zero, h₁, h₂]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    filter_upwards [ih.deriv, ha.eventually_analyticAt] with z hz hza
    exact hz.trans (jetExpr_deriv hza n).deriv

lemma ode_jet {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n (ode f) 0 =
      4 * ((n : ℂ) + 1) * iteratedDeriv (n + 1) f 0 -
        (2 * (n : ℂ) + 1) ^ 2 * iteratedDeriv n f 0 := by
  rw [(ode_jet_eventually ha n).eq_of_nhds]
  simp [jetExpr, A, B]
  ring

lemma ode_analytic {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0) : AnalyticAt ℂ (ode f) 0 := by
  have hz : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
  have h₁ : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) 0 := analyticAt_const
  have h₂ : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) 0 := analyticAt_const
  have h₄ : AnalyticAt ℂ (fun _ : ℂ => (4 : ℂ)) 0 := analyticAt_const
  have hA : AnalyticAt ℂ A 0 := (h₄.mul hz).mul (h₁.sub hz)
  have hB : AnalyticAt ℂ B 0 := h₄.mul (h₁.sub (h₂.mul hz))
  exact ((hA.mul ha.deriv.deriv).add (hB.mul ha.deriv)).sub ha

lemma eq_of_jets {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hj : ∀ n : ℕ, iteratedDeriv n f 0 = iteratedDeriv n g 0) :
    f =ᶠ[𝓝 0] g := by
  have hs : (fun n : ℕ => iteratedDeriv n g 0 / (n.factorial : ℂ)) =
      (fun n : ℕ => iteratedDeriv n f 0 / (n.factorial : ℂ)) := by
    funext n
    rw [hj n]
  have hgs := hg.hasFPowerSeriesAt
  rw [hs] at hgs
  obtain ⟨r, hr⟩ := hf.hasFPowerSeriesAt
  obtain ⟨s, hs⟩ := hgs
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos,
    Metric.eball_mem_nhds (0 : ℂ) hs.r_pos] with z hzr hzs
  simpa only [zero_add] using (hr.sum hzr).trans (hs.sum hzs).symm

lemma omega_zero : Omega1 0 = 1 := by
  simpa [iteratedDeriv_zero, c, b] using series_jet omegaSeries 0

lemma omega_ode : ode Omega1 =ᶠ[𝓝 0] (fun _ => 0) := by
  have ha := omegaSeries.analyticAt
  have hz : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0 := analyticAt_const
  apply eq_of_jets (ode_analytic ha) hz
  intro n
  rw [iteratedDeriv_const, ite_self, ode_jet ha n, series_jet omegaSeries (n + 1),
    series_jet omegaSeries n, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  linear_combination (n.factorial : ℂ) * c_succ n

lemma ode_unique {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hval : f 0 = g 0) (hfode : ode f =ᶠ[𝓝 0] (fun _ => 0))
    (hgode : ode g =ᶠ[𝓝 0] (fun _ => 0)) : f =ᶠ[𝓝 0] g := by
  apply eq_of_jets hf hg
  intro n
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hval
  | succ n ih =>
    have h := (hfode.trans hgode.symm).iteratedDeriv n |>.eq_of_nhds
    rw [ode_jet hf n, ode_jet hg n, ih] at h
    have hc : (4 : ℂ) * ((n : ℂ) + 1) ≠ 0 := by
      apply mul_ne_zero (by norm_num)
      exact_mod_cast n.succ_ne_zero
    apply mul_left_cancel₀ hc
    linear_combination h

end LegendreProof

open LegendreProof

theorem OMA.solution : type_of% @OMA.S_mo_327572.main := by
  refine ⟨⟨omegaSeries.analyticAt, omega_zero, omega_ode⟩, ?_⟩
  intro G hG hG0 hGode
  exact ode_unique hG omegaSeries.analyticAt (hG0.trans omega_zero.symm) hGode omega_ode
