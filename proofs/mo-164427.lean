import OMAStatements.S_mo_164427
import Mathlib
-- Credit: @pankajarm
-- Proof: Lipschitz summation via Poisson summation (Mathlib) and a complex-parameter Gamma integral
-- (identity theorem), the real row via Hurwitz zeta with a removable singularity at s = 1,
-- and termwise branch-cut limits with dominated convergence for parts (2)/(3).

open OMA.S_mo_164427 Complex Filter Topology MeasureTheory Set

namespace OMA.P164427


lemma norm_cpow_exp (s x : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) * cexp (-(x * t))‖ = t ^ (s.re - 1) * Real.exp (-(x.re * t)) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  simp

lemma integrable_cpow_exp (s x : ℂ) (hs : 0 < s.re) (hx : 0 < x.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * cexp (-(x * t))) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s.re - 1) (b := x.re)
    (by linarith) one_pos hx
  refine Integrable.mono' hi ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact (continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht)))
    · fun_prop
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ (fun t ht => ?_)
    rw [norm_cpow_exp s x ht, Real.rpow_one, neg_mul]

lemma gammaC_aux_frequently (F H : ℂ → ℂ) (h : ∀ x : ℝ, 0 < x → F x = H x) :
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = H z := by
  intro hev
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds |>.congr (fun _ => rfl)
        |> fun h => by simpa using h
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have h1 := ht.eventually hev
  have h2 : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), 0 < x :=
    nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  exact hx1 (h x hx2)

lemma gammaC (s r : ℂ) (hs : 0 < s.re) (hr : 0 < r.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(r * t)) = (1 / r) ^ s * Gamma s := by
  let U : Set ℂ := {r | 0 < r.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF : DifferentiableOn ℂ (fun r : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(r * t))) U := by
    intro r0 hr0
    have hr0' : 0 < r0.re := hr0
    apply DifferentiableAt.differentiableWithinAt
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun r (t : ℝ) => (t : ℂ) ^ (s - 1) * cexp (-(r * t)))
      (F' := fun r (t : ℝ) => (t : ℂ) ^ (s - 1) * (cexp (-(r * t)) * (-(t : ℂ))))
      (x₀ := r0) (s := Metric.ball r0 (r0.re / 2))
      (bound := fun t => t ^ s.re * Real.exp (-(r0.re / 2) * t ^ (1 : ℝ)))
      (Metric.ball_mem_nhds _ (by linarith)) ?_ (integrable_cpow_exp s r0 hs hr0') ?_ ?_
      (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos (by linarith)) ?_
    · exact key.2.differentiableAt
    · refine Eventually.of_forall (fun r => ?_)
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.mul
      · exact (continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht)))
      · fun_prop
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.mul
      · exact (continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht)))
      · fun_prop
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ (fun t (ht : 0 < t) x hx => ?_)
      rw [← mul_assoc, norm_mul, norm_cpow_exp s x ht, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht, Real.rpow_one]
      have hxre : r0.re / 2 < x.re := by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have := Complex.abs_re_le_norm (x - r0)
        rw [Complex.sub_re] at this
        have := abs_lt.mp (lt_of_le_of_lt this hx)
        linarith
      calc t ^ (s.re - 1) * Real.exp (-(x.re * t)) * t
          = t ^ s.re * Real.exp (-(x.re * t)) := by
            rw [mul_comm _ t, ← mul_assoc, mul_comm t, ← Real.rpow_add_one (ne_of_gt ht)]
            ring_nf
        _ ≤ t ^ s.re * Real.exp (-(r0.re / 2) * t) := by
            gcongr
            nlinarith
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ (fun t (ht : 0 < t) x _ => ?_)
      apply HasDerivAt.const_mul
      have := ((hasDerivAt_id x).mul_const (t : ℂ)).neg.cexp
      simpa using this
  have hH : DifferentiableOn ℂ (fun r : ℂ => (1 / r) ^ s * Gamma s) U := by
    intro r0 hr0
    have hr0' : 0 < r0.re := hr0
    have hne : r0 ≠ 0 := by rintro rfl; simp at hr0'
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul_const
    apply DifferentiableAt.cpow_const
    · exact (differentiableAt_const _).div differentiableAt_id hne
    · rw [Complex.mem_slitPlane_iff]; left
      rw [one_div, Complex.inv_re]
      exact div_pos hr0' (Complex.normSq_pos.mpr hne)
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hF.analyticOnNhd hU)
    (hH.analyticOnNhd hU) hpre (show (1 : ℂ) ∈ U by simp [U]) ?_
  · exact heq hr
  · apply gammaC_aux_frequently
    intro x hx
    have := integral_cpow_mul_exp_neg_mul_Ioi hs hx
    simpa using this


lemma norm_one_div_cpow_le (w s : ℂ) (hw : w ≠ 0) :
    ‖1 / w ^ s‖ ≤ Real.exp (Real.pi * |s.im|) * ‖w‖ ^ (-s.re) := by
  rw [norm_div, norm_one, Complex.norm_cpow_of_ne_zero hw, one_div_div, Real.rpow_neg (norm_nonneg _),
    div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  calc arg w * s.im ≤ |arg w * s.im| := le_abs_self _
    _ = |arg w| * |s.im| := abs_mul _ _
    _ ≤ Real.pi * |s.im| := by gcongr; exact Complex.abs_arg_le_pi w

/-- the Poisson test function -/
noncomputable def pf (c s : ℂ) (t : ℝ) : ℂ := ((max t 0 : ℝ) : ℂ) ^ (s - 1) * cexp (-(c * t))

lemma pf_of_nonpos (c s : ℂ) (hs : 1 < s.re) {t : ℝ} (ht : t ≤ 0) : pf c s t = 0 := by
  have hs1 : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  simp [pf, max_eq_right ht, Complex.zero_cpow hs1]

lemma pf_of_pos (c s : ℂ) {t : ℝ} (ht : 0 < t) : pf c s t = (t : ℂ) ^ (s - 1) * cexp (-(c * t)) := by
  simp [pf, max_eq_left ht.le]

lemma pf_continuous (c s : ℂ) (hs : 1 < s.re) : Continuous (pf c s) := by
  unfold pf
  apply Continuous.mul
  · rw [continuous_iff_continuousAt]
    intro t
    have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (s - 1)) (max t 0) :=
      continuousAt_ofReal_cpow_const _ _ (Or.inl (by simp; linarith))
    exact h1.comp (f := fun x : ℝ => max x 0) (by fun_prop : Continuous fun x : ℝ => max x 0).continuousAt
  · fun_prop

lemma pf_fourier (c s : ℂ) (hc : 0 < c.re) (hs : 1 < s.re) (ξ : ℝ) :
    FourierTransform.fourier (pf c s) ξ = (1 / (c + 2 * Real.pi * I * ξ)) ^ s * Gamma s := by
  rw [Real.fourier_eq]
  have hre : 0 < (c + 2 * Real.pi * I * ξ).re := by simpa using hc
  rw [← gammaC s _ (by linarith) hre]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))]
  · refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [pf_of_pos c s ht, Circle.smul_def, Real.fourierChar_apply]
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · intro t ht
    simp only [mem_Ioi, not_lt] at ht
    rw [pf_of_nonpos c s hs ht, smul_zero]

lemma pf_decay (c s : ℂ) (hc : 0 < c.re) (hs : 1 < s.re) :
    (pf c s) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  rw [cocompact_eq_atBot_atTop, Asymptotics.isBigO_sup]
  constructor
  · apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    rw [pf_of_nonpos c s hs hx, norm_zero]; positivity
  · apply Asymptotics.IsBigO.of_bound 1
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s.re + 1) c.re hc
    filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (ge_mem_nhds one_pos)] with x hx hx1
    rw [pf_of_pos c s hx, norm_cpow_exp s c hx, one_mul, Real.norm_eq_abs,
      abs_of_pos hx, abs_of_pos (by positivity)]
    have e : x ^ (s.re - 1) = x ^ (s.re + 1) * x ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hx]; ring_nf
    rw [e, neg_mul] at *
    calc x ^ (s.re + 1) * x ^ (-(2 : ℝ)) * Real.exp (-(c.re * x))
        = (x ^ (s.re + 1) * Real.exp (-(c.re * x))) * x ^ (-(2 : ℝ)) := by ring
      _ ≤ 1 * x ^ (-(2 : ℝ)) := by gcongr
      _ = x ^ (-(2 : ℝ)) := one_mul _

lemma pf_fourier_decay (c s : ℂ) (hc : 0 < c.re) (hs : 2 < s.re) :
    (FourierTransform.fourier (pf c s)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound (Real.exp (Real.pi * |s.im|) * ‖Gamma s‖)
  have hK := (isCompact_closedBall (0 : ℝ) (max 1 |c.im|)).compl_mem_cocompact
  filter_upwards [hK] with x hx
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at hx
  have hx1 : 1 < |x| := lt_of_le_of_lt (le_max_left _ _) hx
  have hxc : |c.im| < |x| := lt_of_le_of_lt (le_max_right _ _) hx
  rw [pf_fourier c s hc (by linarith) x]
  set X := c + 2 * Real.pi * I * x with hX
  have hXre : 0 < X.re := by simpa [hX] using hc
  have hX0 : X ≠ 0 := by intro h; rw [h] at hXre; simp at hXre
  have hXim : X.im = c.im + 2 * Real.pi * x := by simp [hX]
  have hXn : |x| ≤ ‖X‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm X)
    rw [hXim]
    have hpi := Real.pi_gt_three
    have h2 : |2 * Real.pi * x| = 2 * Real.pi * |x| := by
      rw [abs_mul, abs_of_pos (by positivity)]
    have := abs_sub_abs_le_abs_sub (2 * Real.pi * x) (-c.im)
    rw [sub_neg_eq_add, abs_neg, h2, add_comm] at this
    nlinarith [abs_nonneg x]
  have hargX : X.arg ≠ Real.pi := by
    intro h; rw [Complex.arg_eq_pi_iff] at h; linarith [h.1]
  rw [one_div, Complex.inv_cpow _ _ hargX, ← one_div, norm_mul,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ |x| ^ (-(2:ℝ)))]
  calc ‖1 / X ^ s‖ * ‖Gamma s‖ ≤ Real.exp (Real.pi * |s.im|) * ‖X‖ ^ (-s.re) * ‖Gamma s‖ := by
        gcongr; exact norm_one_div_cpow_le X s hX0
    _ ≤ Real.exp (Real.pi * |s.im|) * |x| ^ (-(2 : ℝ)) * ‖Gamma s‖ := by
        gcongr
        calc ‖X‖ ^ (-s.re) ≤ |x| ^ (-s.re) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) hXn (by linarith)
          _ ≤ |x| ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    _ = _ := by ring

lemma poisson_core (c s : ℂ) (hc : 0 < c.re) (hs : 2 < s.re) :
    ∑' k : ℕ, ((k : ℂ) + 1) ^ (s - 1) * cexp (-(c * ((k : ℂ) + 1))) =
      ∑' m : ℤ, (1 / (c + 2 * Real.pi * I * m)) ^ s * Gamma s := by
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay (pf_continuous c s (by linarith))
    (by norm_num : (1 : ℝ) < 2) (pf_decay c s hc (by linarith)) (pf_fourier_decay c s hc hs) 0
  simp only [zero_add, fourier_coe_apply] at hP
  have e1 : ∑' n : ℤ, pf c s n = ∑' k : ℕ, ((k : ℂ) + 1) ^ (s - 1) * cexp (-(c * ((k : ℂ) + 1))) := by
    have hinj : Function.Injective (fun k : ℕ => ((k : ℤ) + 1)) := by
      intro a b h; simpa using h
    rw [← hinj.tsum_eq]
    · refine tsum_congr (fun k => ?_)
      rw [pf_of_pos c s (by positivity)]
      push_cast; rfl
    · intro n hn
      rw [Function.mem_support] at hn
      have hn' : 0 < n := by
        by_contra h
        push Not at h
        exact hn (pf_of_nonpos c s (by linarith) (by exact_mod_cast h))
      refine ⟨(n - 1).toNat, ?_⟩
      simp only
      omega
  rw [← e1, hP]
  refine tsum_congr (fun m => ?_)
  rw [pf_fourier c s hc (by linarith)]
  simp

lemma mul_cpow_of_arg (a b s : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.arg + b.arg ∈ Ioc (-Real.pi) Real.pi) : (a * b) ^ s = a ^ s * b ^ s := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha hb), Complex.cpow_def_of_ne_zero ha,
    Complex.cpow_def_of_ne_zero hb, (Complex.log_mul_eq_add_log_iff ha hb).mpr h, add_mul,
    Complex.exp_add]

/-- the rotation used in the Lipschitz formula -/
noncomputable def uu (w : ℂ) : ℂ := if 0 < w.im then -(2 * Real.pi * I) else 2 * Real.pi * I

/-- the Lipschitz-type expression for a row -/
noncomputable def rowR (w s : ℂ) : ℂ :=
  uu w ^ s * (Gamma s)⁻¹ * ∑' k : ℕ, ((k : ℂ) + 1) ^ (s - 1) * cexp (-(uu w * w * ((k : ℂ) + 1)))

lemma uu_ne_zero (w : ℂ) : uu w ≠ 0 := by
  unfold uu; split_ifs <;> simp [Real.pi_ne_zero, I_ne_zero]

lemma uu_mul_re (w : ℂ) (hw : w.im ≠ 0) : 0 < (uu w * w).re := by
  unfold uu
  split_ifs with h
  · simp; nlinarith [Real.pi_pos]
  · simp
    have : w.im < 0 := lt_of_le_of_ne (not_lt.mp h) hw
    nlinarith [Real.pi_pos]

lemma uu_arg_add (w : ℂ) (hw : w.im ≠ 0) (m : ℝ) :
    (uu w).arg + (w + m).arg ∈ Ioc (-Real.pi) Real.pi := by
  have hp := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg (w + m)
  have h2 := Complex.arg_le_pi (w + m)
  unfold uu
  split_ifs with h
  · have e : -(2 * (Real.pi : ℂ) * I) = ((2 * Real.pi : ℝ) : ℂ) * (-I) := by push_cast; ring
    rw [e, Complex.arg_real_mul _ (by positivity), Complex.arg_neg_I]
    have : 0 ≤ (w + m).arg := Complex.arg_nonneg_iff.mpr (by simp; linarith)
    constructor <;> linarith
  · have e : (2 * (Real.pi : ℂ) * I) = ((2 * Real.pi : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, Complex.arg_real_mul _ (by positivity), Complex.arg_I]
    have : (w + m).arg < 0 := Complex.arg_neg_iff.mpr (by
      simp; exact lt_of_le_of_ne (not_lt.mp h) hw)
    constructor <;> linarith

lemma row_eq (w s : ℂ) (hw : w.im ≠ 0) (hs : 2 < s.re) :
    ∑' m : ℤ, 1 / (w + m) ^ s = rowR w s := by
  have hG : Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hu := uu_ne_zero w
  have hus : uu w ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hcore := poisson_core (uu w * w) s (uu_mul_re w hw) hs
  -- express each Fourier term
  have hterm : ∀ m : ℤ, ∀ ε : ℤ, (ε = 1 ∨ ε = -1) →
      uu w * w + 2 * Real.pi * I * m = uu w * (w + ((ε * m : ℤ) : ℂ)) →
      (1 / (uu w * w + 2 * Real.pi * I * m)) ^ s = (uu w ^ s)⁻¹ * (1 / (w + ((ε * m : ℤ) : ℂ)) ^ s) := by
    intro m ε _ he
    have hwm : w + ((ε * m : ℤ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; exact hw this
    have hre : 0 < (uu w * w + 2 * Real.pi * I * m).re := by
      simpa using uu_mul_re w hw
    have harg : (uu w * w + 2 * Real.pi * I * m).arg ≠ Real.pi := by
      intro h; rw [Complex.arg_eq_pi_iff] at h; linarith [h.1]
    rw [one_div, Complex.inv_cpow _ _ harg, he]
    have := uu_arg_add w hw ((ε * m : ℤ) : ℝ)
    push_cast at this ⊢
    rw [mul_cpow_of_arg _ _ _ hu (by push_cast at hwm; exact hwm) this]
    rw [mul_inv, one_div]
  unfold rowR
  rw [hcore]
  unfold uu at hterm ⊢
  split_ifs with h
  · have hsum : ∑' m : ℤ, (1 / (-(2 * Real.pi * I) * w + 2 * Real.pi * I * m)) ^ s * Gamma s
        = Gamma s * ((-(2 * Real.pi * I)) ^ s)⁻¹ * ∑' m : ℤ, 1 / (w + m) ^ s := by
      rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
      simp only [Equiv.neg_apply]
      refine tsum_congr (fun m => ?_)
      have := hterm (-m) (-1) (Or.inr rfl) (by simp [h]; ring)
      simp only [h, if_true] at this
      rw [this]
      push_cast
      ring_nf
    rw [hsum]
    field_simp
  · have hsum : ∑' m : ℤ, (1 / ((2 * Real.pi * I) * w + 2 * Real.pi * I * m)) ^ s * Gamma s
        = Gamma s * ((2 * Real.pi * I) ^ s)⁻¹ * ∑' m : ℤ, 1 / (w + m) ^ s := by
      rw [← tsum_mul_left]
      refine tsum_congr (fun m => ?_)
      have := hterm m 1 (Or.inl rfl) (by simp [h]; ring)
      simp only [h, if_false] at this
      rw [this]
      push_cast
      ring_nf
    rw [hsum]
    have hus' : (2 * Real.pi * I : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; simp [Real.pi_ne_zero, I_ne_zero]
    field_simp

lemma lat_lower (τ : ℂ) (hτ : τ.im ≠ 0) :
    ∃ c > 0, ∀ x : Fin 2 → ℤ, c * ‖x‖ ≤ ‖((x 1 : ℤ) : ℂ) + ((x 0 : ℤ) : ℂ) * τ‖ := by
  rcases lt_or_gt_of_ne hτ with h | h
  · let w : UpperHalfPlane := ⟨(starRingEnd ℂ) τ, by simpa using h⟩
    refine ⟨EisensteinSeries.r w, EisensteinSeries.r_pos w, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    have := EisensteinSeries.r_mul_max_le w hx
    have e : ‖((x 1 : ℤ) : ℂ) + ((x 0 : ℤ) : ℂ) * τ‖ = ‖((x 0 : ℤ) : ℂ) * (w : ℂ) + ((x 1 : ℤ) : ℂ)‖ := by
      rw [← Complex.norm_conj]
      simp [w, add_comm]
    rw [e]; exact this
  · let w : UpperHalfPlane := ⟨τ, h⟩
    refine ⟨EisensteinSeries.r w, EisensteinSeries.r_pos w, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    have := EisensteinSeries.r_mul_max_le w hx
    have e : ‖((x 1 : ℤ) : ℂ) + ((x 0 : ℤ) : ℂ) * τ‖ = ‖((x 0 : ℤ) : ℂ) * (w : ℂ) + ((x 1 : ℤ) : ℂ)‖ := by
      simp [w, add_comm]
    rw [e]; exact this

lemma part_zero (τ : ℂ) (hτ : τ.im ≠ 0) (z s : ℂ) (hs : 2 < s.re) :
    Summable (fun p : ℤ × ℤ => ‖1 / (z + p.1 + p.2 * τ) ^ s‖) := by
  obtain ⟨c, hc, hcx⟩ := lat_lower τ hτ
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ := (finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ)
  rw [← e.summable_iff]
  have hg : Summable fun x : Fin 2 → ℤ =>
      Real.exp (Real.pi * |s.im|) * (c / 2) ^ (-s.re) * ‖x‖ ^ (-s.re) :=
    (EisensteinSeries.summable_one_div_norm_rpow hs).mul_left _
  refine Summable.of_norm_bounded_eventually hg ?_
  have hfin : (Metric.closedBall (0 : Fin 2 → ℤ) (2 * ‖z‖ / c)).Finite :=
    (isCompact_closedBall _ _).finite_of_discrete
  filter_upwards [hfin.compl_mem_cofinite] with x hx
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  rw [div_lt_iff₀ hc] at hx
  have hxpos : 0 < ‖x‖ := by
    rcases (norm_nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h] at hx; nlinarith [norm_nonneg z]
  have hw : c * ‖x‖ / 2 ≤ ‖z + (((e x).1 : ℤ) : ℂ) + (((e x).2 : ℤ) : ℂ) * τ‖ := by
    have h1 := hcx x
    have h2 : ‖((x 1 : ℤ) : ℂ) + ((x 0 : ℤ) : ℂ) * τ‖ ≤ ‖z + (((e x).1 : ℤ) : ℂ) + (((e x).2 : ℤ) : ℂ) * τ‖ + ‖z‖ := by
      have : ((x 1 : ℤ) : ℂ) + ((x 0 : ℤ) : ℂ) * τ = (z + (((e x).1 : ℤ) : ℂ) + (((e x).2 : ℤ) : ℂ) * τ) - z := by
        simp [e]; ring
      rw [this]; exact norm_sub_le _ _
    linarith
  have hwpos : 0 < c * ‖x‖ / 2 := by positivity
  have hw0 : z + (((e x).1 : ℤ) : ℂ) + (((e x).2 : ℤ) : ℂ) * τ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hw; linarith
  rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (norm_nonneg _)]
  refine (norm_one_div_cpow_le _ s hw0).trans ?_
  rw [mul_assoc]
  gcongr
  rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
  rw [show c / 2 * ‖x‖ = c * ‖x‖ / 2 by ring]
  exact Real.rpow_le_rpow_of_nonpos hwpos hw (by linarith)



/-- the real-row expression -/
noncomputable def Er (a : ℝ) (s : ℂ) : ℂ :=
  HurwitzZeta.hurwitzZeta a s + cexp (-(Real.pi * I * s)) * HurwitzZeta.hurwitzZeta (1 - a : ℝ) s

lemma real_row (x : ℝ) (hx : Int.fract x ≠ 0) (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun m : ℤ => 1 / ((x : ℂ) + m) ^ s) (Er (Int.fract x) s) := by
  set a := Int.fract x with ha
  have ha0 : 0 < a := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
  have ha1 : a < 1 := Int.fract_lt_one x
  rw [← (Equiv.subRight ⌊x⌋).hasSum_iff]
  have hxe : ∀ j : ℤ, (x : ℂ) + ((j - ⌊x⌋ : ℤ) : ℂ) = (a : ℂ) + j := by
    intro j; rw [ha, Int.fract]; push_cast; ring
  have e1 : ((fun m : ℤ => 1 / ((x : ℂ) + m) ^ s) ∘ (Equiv.subRight ⌊x⌋)) =
      fun j : ℤ => 1 / ((a : ℂ) + j) ^ s := by
    funext j; simp only [Function.comp_apply, Equiv.subRight_apply]; rw [hxe]
  rw [e1]
  apply HasSum.of_nat_of_neg_add_one
  · have := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := a) ⟨ha0.le, ha1.le⟩ hs
    convert this using 2 with n
    push_cast; ring_nf
  · have := (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := 1 - a)
      ⟨by linarith, by linarith⟩ hs).mul_left (cexp (-(Real.pi * I * s)))
    show HasSum (fun n : ℕ => 1 / ((a : ℂ) + ((-((n : ℤ) + 1) : ℤ) : ℂ)) ^ s) _
    have e3 : (fun n : ℕ => 1 / ((a : ℂ) + ((-((n : ℤ) + 1) : ℤ) : ℂ)) ^ s) =
        fun i : ℕ => cexp (-(Real.pi * I * s)) * (1 / ((i : ℂ) + ((1 - a : ℝ) : ℂ)) ^ s) := by
      funext n
      have hy : (0 : ℝ) < n + (1 - a) := by positivity
      have e2 : (a : ℂ) + ((-((n : ℤ) + 1) : ℤ) : ℂ) = ((-(n + (1 - a)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [e2, Complex.ofReal_cpow_of_nonpos (by linarith)]
      push_cast
      rw [neg_neg, one_div, one_div, mul_inv, mul_comm, ← Complex.exp_neg]
    rw [e3]; exact this

/-- the entire continuation of the real row -/
noncomputable def ErE (a : ℝ) : ℂ → ℂ := Function.update (Er a) 1 (limUnder (𝓝[≠] 1) (Er a))

lemma ErE_differentiable (a : ℝ) : Differentiable ℂ (ErE a) := by
  rw [← differentiableOn_univ]
  apply Complex.differentiableOn_update_limUnder_of_isLittleO Filter.univ_mem
  · intro z hz
    have hz1 : z ≠ 1 := hz.2
    apply DifferentiableAt.differentiableWithinAt
    unfold Er
    apply DifferentiableAt.add (HurwitzZeta.differentiableAt_hurwitzZeta _ hz1)
    apply DifferentiableAt.mul (by fun_prop) (HurwitzZeta.differentiableAt_hurwitzZeta _ hz1)
  · rw [Asymptotics.isLittleO_iff_tendsto']
    · have h1 := HurwitzZeta.hurwitzZeta_residue_one (a : UnitAddCircle)
      have h2 := HurwitzZeta.hurwitzZeta_residue_one ((1 - a : ℝ) : UnitAddCircle)
      have h3 : Tendsto (fun z : ℂ => cexp (-(Real.pi * I * z))) (𝓝[≠] 1)
          (𝓝 (cexp (-(Real.pi * I * 1)))) :=
        ((by fun_prop : Continuous fun z : ℂ => cexp (-(Real.pi * I * z))).tendsto 1).mono_left
          nhdsWithin_le_nhds
      have h4 : Tendsto (fun z : ℂ => (z - 1) * Er a 1) (𝓝[≠] 1) (𝓝 ((1 - 1) * Er a 1)) :=
        (((continuous_id.sub continuous_const).mul continuous_const).tendsto 1).mono_left
          nhdsWithin_le_nhds
      have h5 := (h1.add (h3.mul h2)).sub h4
      have hL : (1 : ℂ) + cexp (-(Real.pi * I * 1)) * 1 - (1 - 1) * Er a 1 = 0 := by
        simp only [mul_one, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      rw [hL] at h5
      refine h5.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [div_inv_eq_mul]
      unfold Er
      ring
    · filter_upwards [self_mem_nhdsWithin] with z hz
      intro h
      exact absurd h (inv_ne_zero (sub_ne_zero.mpr hz))

lemma ErE_eq (a : ℝ) (s : ℂ) (hs : s ≠ 1) : ErE a s = Er a s := by
  simp [ErE, Function.update, hs]


lemma kterm_norm (c s : ℂ) (k : ℕ) :
    ‖((k : ℂ) + 1) ^ (s - 1) * cexp (-(c * ((k : ℂ) + 1)))‖ =
      ((k : ℝ) + 1) ^ (s.re - 1) * Real.exp (-(c.re * ((k : ℝ) + 1))) := by
  have := norm_cpow_exp s c (t := (k : ℝ) + 1) (by positivity)
  push_cast at this; exact this

lemma summable_kbound (A : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ A * Real.exp (-(δ * ((k : ℝ) + 1)))) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul A hδ)
  refine h.congr (fun k => ?_)
  push_cast; ring_nf

lemma kterm_le (c s : ℂ) (A : ℕ) (hA : s.re - 1 ≤ A) {δ : ℝ} (hc : δ ≤ c.re) (k : ℕ) :
    ‖((k : ℂ) + 1) ^ (s - 1) * cexp (-(c * ((k : ℂ) + 1)))‖ ≤
      ((k : ℝ) + 1) ^ A * Real.exp (-(δ * ((k : ℝ) + 1))) := by
  rw [kterm_norm]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  gcongr
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hk hA

/-- the `k`-series in the Lipschitz formula -/
noncomputable def ksum (c s : ℂ) : ℂ := ∑' k : ℕ, ((k : ℂ) + 1) ^ (s - 1) * cexp (-(c * ((k : ℂ) + 1)))

lemma rowR_eq_ksum (w s : ℂ) : rowR w s = uu w ^ s * (Gamma s)⁻¹ * ksum (uu w * w) s := rfl

lemma re_lt_of_mem_ball {s s0 : ℂ} {r : ℝ} (hs : s ∈ Metric.ball s0 r) :
    s.re < s0.re + r ∧ |s.im| < |s0.im| + r := by
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have h1 := Complex.abs_re_le_norm (s - s0)
  have h2 := Complex.abs_im_le_norm (s - s0)
  rw [Complex.sub_re] at h1; rw [Complex.sub_im] at h2
  have h3 := abs_lt.mp (lt_of_le_of_lt h1 hs)
  have h4 := lt_of_le_of_lt h2 hs
  constructor
  · linarith
  · have := abs_sub_abs_le_abs_sub s.im s0.im
    linarith

lemma ksum_differentiable (c : ℂ) (hc : 0 < c.re) : Differentiable ℂ (ksum c) := by
  intro s0
  have hd : DifferentiableOn ℂ (ksum c) (Metric.ball s0 1) := by
    apply differentiableOn_tsum_of_summable_norm (summable_kbound ⌈s0.re⌉₊ hc) _ Metric.isOpen_ball
    · intro k s hs
      apply kterm_le c s _ _ le_rfl k
      have := (re_lt_of_mem_ball hs).1
      have := Nat.le_ceil s0.re
      linarith
    · intro k
      apply Differentiable.differentiableOn
      apply Differentiable.mul
      · apply Differentiable.const_cpow (differentiable_id.sub_const 1)
        left; exact_mod_cast (Nat.succ_ne_zero k)
      · fun_prop
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

lemma rowR_differentiable (w : ℂ) (hw : w.im ≠ 0) : Differentiable ℂ (rowR w) := by
  have h1 : Differentiable ℂ (fun s : ℂ => uu w ^ s) :=
    differentiable_id.const_cpow (Or.inl (uu_ne_zero w))
  have h2 := Complex.differentiable_one_div_Gamma
  have h3 := ksum_differentiable _ (uu_mul_re w hw)
  exact (h1.mul h2).mul h3

lemma norm_uu (w : ℂ) : ‖uu w‖ = 2 * Real.pi := by
  unfold uu; split_ifs <;> simp [abs_of_pos Real.pi_pos]

lemma norm_uu_cpow (w s : ℂ) : ‖uu w ^ s‖ ≤ (2 * Real.pi) ^ s.re * Real.exp (Real.pi * |s.im|) := by
  rw [Complex.norm_cpow_of_ne_zero (uu_ne_zero w), div_eq_mul_inv, ← Real.exp_neg, norm_uu]
  gcongr
  calc -((uu w).arg * s.im) ≤ |(uu w).arg * s.im| := neg_le_abs _
    _ = |(uu w).arg| * |s.im| := abs_mul _ _
    _ ≤ Real.pi * |s.im| := by gcongr; exact Complex.abs_arg_le_pi _

lemma uu_mul_re_eq (w : ℂ) (hw : w.im ≠ 0) : (uu w * w).re = 2 * Real.pi * |w.im| := by
  unfold uu
  split_ifs with h
  · simp [abs_of_pos h]
  · have : w.im < 0 := lt_of_le_of_ne (not_lt.mp h) hw
    simp [abs_of_neg this]

/-- the entire function attached to row `n` -/
noncomputable def Rn (τ z : ℂ) (n : ℤ) (s : ℂ) : ℂ :=
  if (z + n * τ).im = 0 then ErE (Int.fract (z + n * τ).re) s else rowR (z + n * τ) s

lemma Rn_differentiable (τ z : ℂ) (n : ℤ) : Differentiable ℂ (Rn τ z n) := by
  unfold Rn
  split_ifs with h
  · exact ErE_differentiable _
  · exact rowR_differentiable _ h

lemma Rn_eq (τ z : ℂ) (hz : z ∉ lattice τ) (n : ℤ) (s : ℂ) (hs : 2 < s.re) :
    ∑' m : ℤ, 1 / (z + m + n * τ) ^ s = Rn τ z n s := by
  unfold Rn
  split_ifs with h
  · set x := (z + n * τ).re with hx
    have hw : z + n * τ = (x : ℂ) := Complex.ext (by simp [x]) (by simp [h])
    have hfr : Int.fract x ≠ 0 := by
      intro h0
      apply hz
      rw [Int.fract, sub_eq_zero] at h0
      refine ⟨⌊x⌋, -n, ?_⟩
      have : z = (x : ℂ) - n * τ := by rw [← hw]; ring
      have h0' : (x : ℂ) = ((⌊x⌋ : ℤ) : ℂ) := by exact_mod_cast h0
      rw [this, h0']; push_cast; ring
    have hs1 : s ≠ 1 := by intro h1; rw [h1] at hs; norm_num at hs
    rw [ErE_eq _ _ hs1, ← (real_row x hfr s (by linarith)).tsum_eq]
    refine tsum_congr (fun m => ?_)
    rw [show z + (m : ℂ) + n * τ = (x : ℂ) + m by rw [← hw]; ring]
  · rw [← row_eq _ s h hs]
    refine tsum_congr (fun m => ?_)
    ring_nf

lemma summable_exp_abs {ε : ℝ} (hε : 0 < ε) : Summable (fun n : ℤ => Real.exp (-(ε * |(n : ℝ)|))) := by
  have hg : Summable (fun n : ℕ => Real.exp (-ε) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le ((by simpa using Real.exp_lt_exp.mpr (show -ε < 0 by linarith))) |>.congr
      (fun _ => rfl)
  apply Summable.of_nat_of_neg
  · refine hg.congr (fun n => ?_)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; rw [abs_of_nonneg (by positivity)]; ring
  · refine hg.congr (fun n => ?_)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; ring

lemma Rn_bound (τ z : ℂ) (hτ : τ.im ≠ 0) (s0 : ℂ) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ᶠ n in cofinite, ∀ s ∈ Metric.ball s0 1, ‖Rn τ z n s‖ ≤ u n := by
  obtain ⟨B1, hB1⟩ := (isCompact_closedBall s0 1).exists_bound_of_continuousOn
    (Complex.differentiable_one_div_Gamma.continuous.continuousOn)
  set ε := Real.pi * |τ.im| / 2 with hε
  have hτ' : 0 < |τ.im| := abs_pos.mpr hτ
  have hεpos : 0 < ε := by positivity
  set A := ⌈s0.re⌉₊
  set S := ∑' k : ℕ, ((k : ℝ) + 1) ^ A * Real.exp (-(ε * ((k : ℝ) + 1)))
  set K := (2 * Real.pi) ^ (s0.re + 1) * Real.exp (Real.pi * (|s0.im| + 1)) * B1
  refine ⟨fun n => K * S * Real.exp (-(ε * |(n : ℝ)|)), (summable_exp_abs hεpos).mul_left _, ?_⟩
  -- the cofinite set
  set M : ℕ := ⌈(2 * |z.im| + 1) / |τ.im|⌉₊ + 1
  have hfin : {n : ℤ | ¬ (1 ≤ |(n : ℝ)| ∧ 2 * |z.im| ≤ |(n : ℝ)| * |τ.im|)} ⊆ Icc (-(M : ℤ)) M := by
    intro n hn
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hn
    have hM : (2 * |z.im| + 1) / |τ.im| ≤ ⌈(2 * |z.im| + 1) / |τ.im|⌉₊ := Nat.le_ceil _
    have key : |(n : ℝ)| < M := by
      rcases hn with h | h
      · have : (0 : ℝ) ≤ ⌈(2 * |z.im| + 1) / |τ.im|⌉₊ := by positivity
        push_cast [M]; linarith
      · have h2 : |(n : ℝ)| < (2 * |z.im| + 1) / |τ.im| := by
          rw [lt_div_iff₀ hτ']; linarith
        push_cast [M]; linarith
    rw [abs_lt] at key
    constructor
    · have := key.1; exact_mod_cast this.le
    · have := key.2; exact_mod_cast this.le
  have hcof : ∀ᶠ n : ℤ in cofinite, 1 ≤ |(n : ℝ)| ∧ 2 * |z.im| ≤ |(n : ℝ)| * |τ.im| :=
    Filter.eventually_cofinite.mpr ((Set.finite_Icc _ _).subset hfin)
  filter_upwards [hcof] with n hn s hs
  obtain ⟨hn1, hn2⟩ := hn
  have hwim : 2 * ε * |(n : ℝ)| ≤ 2 * Real.pi * |(z + n * τ).im| := by
    have e : (z + n * τ).im = z.im + n * τ.im := by simp
    rw [e]
    have : |(n : ℝ)| * |τ.im| - |z.im| ≤ |z.im + n * τ.im| := by
      have := abs_sub_abs_le_abs_sub ((n : ℝ) * τ.im) (-z.im)
      rw [sub_neg_eq_add, abs_neg, abs_mul, add_comm] at this
      exact this
    rw [hε]
    nlinarith [Real.pi_pos]
  have hw0 : (z + n * τ).im ≠ 0 := by
    intro h0; rw [h0, abs_zero, mul_zero] at hwim
    have : 0 < 2 * ε * |(n : ℝ)| := by positivity
    linarith
  have hRn : Rn τ z n s = rowR (z + n * τ) s := by unfold Rn; rw [if_neg hw0]
  rw [hRn, rowR_eq_ksum, norm_mul, norm_mul]
  obtain ⟨hsre, hsim⟩ := re_lt_of_mem_ball hs
  have hb1 : ‖uu (z + n * τ) ^ s‖ ≤ (2 * Real.pi) ^ (s0.re + 1) * Real.exp (Real.pi * (|s0.im| + 1)) := by
    refine (norm_uu_cpow _ s).trans ?_
    have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le this hsre.le)
      (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (by positivity) (by positivity)
  have hb2 : ‖(Gamma s)⁻¹‖ ≤ B1 := hB1 s (Metric.ball_subset_closedBall hs)
  have hb3 : ‖ksum (uu (z + n * τ) * (z + n * τ)) s‖ ≤ S * Real.exp (-(ε * |(n : ℝ)|)) := by
    have hc : 2 * ε * |(n : ℝ)| ≤ (uu (z + n * τ) * (z + n * τ)).re := by
      rw [uu_mul_re_eq _ hw0]; exact hwim
    have hδ : 0 < 2 * ε * |(n : ℝ)| := by positivity
    have hA : s.re - 1 ≤ (A : ℝ) := by have := Nat.le_ceil s0.re; linarith
    refine tsum_of_norm_bounded (summable_kbound A hδ).hasSum (kterm_le _ s A hA hc) |>.trans ?_
    rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun k => ?_) (summable_kbound A hδ)
      ((summable_kbound A hεpos).mul_right _)
    have e : ∀ a b c : ℝ, a * Real.exp b * Real.exp c = a * Real.exp (b + c) := by
      intros; rw [mul_assoc, ← Real.exp_add]
    rw [e]
    gcongr
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
    nlinarith [mul_nonneg (mul_nonneg hεpos.le (sub_nonneg.mpr hn1)) (by positivity : (0:ℝ) ≤ (k:ℝ)+1),
      mul_nonneg (mul_nonneg hεpos.le (sub_nonneg.mpr hk)) (abs_nonneg (n:ℝ))]
  have hB1nn : 0 ≤ B1 := le_trans (norm_nonneg _) hb2
  calc ‖uu (z + n * τ) ^ s‖ * ‖(Gamma s)⁻¹‖ * ‖ksum (uu (z + n * τ) * (z + n * τ)) s‖
      ≤ ((2 * Real.pi) ^ (s0.re + 1) * Real.exp (Real.pi * (|s0.im| + 1))) * B1 *
          (S * Real.exp (-(ε * |(n : ℝ)|))) := by gcongr
    _ = K * S * Real.exp (-(ε * |(n : ℝ)|)) := by ring

lemma part_one (τ : ℂ) (hτ : τ.im ≠ 0) (z : ℂ) (hz : z ∉ lattice τ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s : ℂ, 2 < s.re → G s = latticeZeta τ z s := by
  refine ⟨fun s => ∑' n : ℤ, Rn τ z n s, ?_, ?_⟩
  · intro s0
    obtain ⟨u, hu, hb⟩ := Rn_bound τ z hτ s0
    have hT := tendstoUniformlyOn_tsum_of_cofinite_eventually hu hb
    have hd := hT.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall (fun t => (Differentiable.fun_sum
        (fun i _ => Rn_differentiable τ z i)).differentiableOn)) Metric.isOpen_ball
    exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
  · intro s hs
    unfold latticeZeta
    have hsum := (part_zero τ hτ z s hs).of_norm
    let f : ℤ × ℤ → ℂ := fun p => 1 / (z + p.2 + p.1 * τ) ^ s
    have e1 : ∑' p : ℤ × ℤ, 1 / (z + p.1 + p.2 * τ) ^ s = ∑' p, f p :=
      (Equiv.prodComm ℤ ℤ).tsum_eq f
    have hf : Summable f := (Equiv.prodComm ℤ ℤ).summable_iff.mpr hsum
    rw [e1, Summable.tsum_prod' hf (fun n => hf.prod_factor n)]
    refine tsum_congr (fun n => ?_)
    exact (Rn_eq τ z hz n s hs).symm

lemma exists_pos_le_of_cofinite {ι : Type*} (D : ι → ℝ) (hD : ∀ i, 0 < D i)
    (hev : ∀ᶠ i in cofinite, 1 ≤ D i) : ∃ δ > 0, ∀ i, δ ≤ D i := by
  have hfin : {i | ¬ 1 ≤ D i}.Finite := Filter.eventually_cofinite.mp hev
  rcases hfin.toFinset.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun i => ?_⟩
    by_contra hc
    have : i ∈ hfin.toFinset := by simp only [Set.Finite.mem_toFinset]; exact fun h' => hc h'
    rw [h] at this; simp at this
  · obtain ⟨a, _, hmin⟩ := hfin.toFinset.exists_min_image D h
    refine ⟨min 1 (D a), lt_min one_pos (hD a), fun i => ?_⟩
    by_cases hi : 1 ≤ D i
    · exact (min_le_left _ _).trans hi
    · exact (min_le_right _ _).trans (hmin i (by simp only [Set.Finite.mem_toFinset]; exact hi))

lemma lat_ne_zero (τ z : ℂ) (hz : z ∉ lattice τ) (p : ℤ × ℤ) : z + p.1 + p.2 * τ ≠ 0 := by
  intro h; apply hz; refine ⟨-p.1, -p.2, ?_⟩; push_cast; linear_combination h

lemma loc_bound (τ : ℂ) (hτ : τ.im ≠ 0) (z₀ : ℂ) (hz₀ : z₀ ∉ lattice τ) (s : ℂ) (hs : 2 < s.re) :
    ∃ ρ > 0, ∃ bound : ℤ × ℤ → ℝ, Summable bound ∧ ∀ w ∈ Metric.ball z₀ ρ, ∀ p : ℤ × ℤ,
      w + p.1 + p.2 * τ ≠ 0 ∧ ‖1 / (w + p.1 + p.2 * τ) ^ s‖ ≤ bound p := by
  let D : ℤ × ℤ → ℝ := fun p => ‖z₀ + p.1 + p.2 * τ‖
  have hD : ∀ p, 0 < D p := fun p => norm_pos_iff.mpr (lat_ne_zero τ z₀ hz₀ p)
  have hg : Summable (fun p => D p ^ (-s.re)) := by
    have := part_zero τ hτ z₀ (s.re : ℂ) (by simpa using hs)
    refine this.congr (fun p => ?_)
    rw [norm_div, norm_one, Complex.norm_cpow_of_ne_zero (lat_ne_zero τ z₀ hz₀ p)]
    simp [D, Real.rpow_neg (norm_nonneg _)]
  have hev : ∀ᶠ p in cofinite, 1 ≤ D p := by
    filter_upwards [hg.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)] with p hp
    by_contra h; push Not at h
    have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hD p) h.le (by linarith : -s.re ≤ 0)
    linarith
  obtain ⟨δ, hδ, hδD⟩ := exists_pos_le_of_cofinite D hD hev
  refine ⟨δ / 2, by positivity, fun p => Real.exp (Real.pi * |s.im|) * (2 ^ s.re * D p ^ (-s.re)),
    (hg.mul_left _).mul_left _, fun w hw p => ?_⟩
  have hwd : D p / 2 ≤ ‖w + p.1 + p.2 * τ‖ := by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 : D p ≤ ‖w + p.1 + p.2 * τ‖ + ‖w - z₀‖ := by
      have : z₀ + p.1 + p.2 * τ = (w + p.1 + p.2 * τ) - (w - z₀) := by ring
      simp only [D]; rw [this]; exact norm_sub_le _ _
    linarith [hδD p]
  have hpos : 0 < D p / 2 := by linarith [hD p]
  have hne : w + p.1 + p.2 * τ ≠ 0 := by
    intro h; rw [h, norm_zero] at hwd; linarith
  refine ⟨hne, (norm_one_div_cpow_le _ s hne).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  calc ‖w + p.1 + p.2 * τ‖ ^ (-s.re) ≤ (D p / 2) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos hpos hwd (by linarith)
    _ = 2 ^ s.re * D p ^ (-s.re) := by
        rw [Real.div_rpow (hD p).le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]

lemma cpow_inv_cwa (s ζ0 : ℂ) (h0 : ζ0 ≠ 0) :
    ContinuousWithinAt (fun ζ : ℂ => 1 / ζ ^ s) {ζ | ζ0.im ≤ ζ.im} ζ0 := by
  by_cases hsl : ζ0 ∈ slitPlane
  · apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.div (continuousAt_cpow_const hsl)
      (by rw [Ne, Complex.cpow_eq_zero_iff]; tauto)
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hsl
    have hre : ζ0.re < 0 := lt_of_le_of_ne hsl.1 (fun h => h0 (Complex.ext h hsl.2))
    have hset : {ζ : ℂ | ζ0.im ≤ ζ.im} = {ζ | 0 ≤ ζ.im} := by rw [hsl.2]
    rw [hset]
    have hlog := Complex.continuousWithinAt_log_of_re_neg_of_im_zero hre hsl.2
    have hexp : ContinuousWithinAt (fun ζ => 1 / cexp (Complex.log ζ * s)) {ζ | 0 ≤ ζ.im} ζ0 :=
      continuousWithinAt_const.div ((Complex.continuous_exp.continuousAt).comp_continuousWithinAt
        (hlog.mul continuousWithinAt_const)) (Complex.exp_ne_zero _)
    refine hexp.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds h0)] with ζ hζ
      rw [Complex.cpow_def_of_ne_zero hζ]
    · rw [Complex.cpow_def_of_ne_zero h0]

lemma cpow_inv_below (s ζ0 : ℂ) (hre : ζ0.re < 0) (him : ζ0.im = 0) :
    Tendsto (fun ζ : ℂ => 1 / ζ ^ s) (𝓝[{ζ | ζ.im < 0}] ζ0)
      (𝓝 (1 / cexp ((Real.log ‖ζ0‖ - Real.pi * I) * s))) := by
  have h0 : ζ0 ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hlog := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him
  have h1 : Tendsto (fun ζ => 1 / cexp (Complex.log ζ * s)) (𝓝[{ζ | ζ.im < 0}] ζ0)
      (𝓝 (1 / cexp ((Real.log ‖ζ0‖ - Real.pi * I) * s))) :=
    tendsto_const_nhds.div ((Complex.continuous_exp.tendsto _).comp (hlog.mul_const s))
      (Complex.exp_ne_zero _)
  refine h1.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds h0)] with ζ hζ
  rw [Complex.cpow_def_of_ne_zero hζ]

lemma jump_eq (s ζ0 : ℂ) (hre : ζ0.re < 0) (him : ζ0.im = 0) :
    1 / cexp ((Real.log ‖ζ0‖ - Real.pi * I) * s) =
      1 / ζ0 ^ s + 2 * I * Complex.sin (Real.pi * s) / ((‖ζ0‖ : ℝ) : ℂ) ^ s := by
  have h0 : ζ0 ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have ha : (0 : ℝ) < ‖ζ0‖ := norm_pos_iff.mpr h0
  have hlog : Complex.log ζ0 = Real.log ‖ζ0‖ + Real.pi * I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩]
  rw [Complex.cpow_def_of_ne_zero h0, hlog,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), ← Complex.ofReal_log ha.le,
    Complex.sin]
  set L : ℂ := (Real.log ‖ζ0‖ : ℂ)
  rw [show (L - Real.pi * I) * s = L * s + -(Real.pi * s * I) by ring,
    show (L + Real.pi * I) * s = L * s + Real.pi * s * I by ring,
    show -(Real.pi * s) * I = -(Real.pi * s * I) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_neg]
  have h1 := Complex.exp_ne_zero (L * s)
  have h2 := Complex.exp_ne_zero (Real.pi * s * I)
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

lemma term_cwa (s z₀ c : ℂ) (h0 : z₀ + c ≠ 0) :
    ContinuousWithinAt (fun w : ℂ => 1 / (w + c) ^ s) {w | z₀.im ≤ w.im} z₀ := by
  have h := cpow_inv_cwa s (z₀ + c) h0
  have hf : ContinuousWithinAt (fun w : ℂ => w + c) {w | z₀.im ≤ w.im} z₀ :=
    (continuous_id.add continuous_const).continuousWithinAt
  exact ContinuousWithinAt.comp (f := fun w : ℂ => w + c) (x := z₀) h hf
    (fun w (hw : z₀.im ≤ w.im) => show (z₀ + c).im ≤ (w + c).im by simp only [add_im]; linarith)

lemma term_below (s z₀ c : ℂ) (hre : (z₀ + c).re < 0) (him : (z₀ + c).im = 0) :
    Tendsto (fun w : ℂ => 1 / (w + c) ^ s) (𝓝[{w | w.im < z₀.im}] z₀)
      (𝓝 (1 / (z₀ + c) ^ s + 2 * I * Complex.sin (Real.pi * s) / ((‖z₀ + c‖ : ℝ) : ℂ) ^ s)) := by
  rw [← jump_eq s _ hre him]
  apply (cpow_inv_below s _ hre him).comp
  rw [tendsto_nhdsWithin_iff]
  constructor
  · exact ((continuous_id.add continuous_const).tendsto z₀).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w (hw : w.im < z₀.im)
    have := him; simp only [add_im] at this
    show (w + c).im < 0
    simp only [add_im]; linarith

open Classical in
/-- the jump of the term `p` across the cut -/
noncomputable def Jp (τ s z₀ : ℂ) (p : ℤ × ℤ) : ℂ :=
  if z₀ + p.1 + p.2 * τ ∈ slitPlane then 0
  else 2 * I * Complex.sin (Real.pi * s) / ((‖z₀ + p.1 + p.2 * τ‖ : ℝ) : ℂ) ^ s

lemma part_three_above (τ : ℂ) (hτ : τ.im ≠ 0) (s : ℂ) (hs : 2 < s.re) (z₀ : ℂ)
    (hz₀ : z₀ ∉ lattice τ) :
    Tendsto (fun w => latticeZeta τ w s) (𝓝[{w | z₀.im ≤ w.im}] z₀) (𝓝 (latticeZeta τ z₀ s)) := by
  obtain ⟨ρ, hρ, bound, hb, hbd⟩ := loc_bound τ hτ z₀ hz₀ s hs
  unfold latticeZeta
  apply tendsto_tsum_of_dominated_convergence hb
  · intro p
    have h := term_cwa s z₀ (p.1 + p.2 * τ) (by rw [← add_assoc]; exact lat_ne_zero τ z₀ hz₀ p)
    simp only [← add_assoc] at h
    exact h.tendsto
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hρ)] with w hw p
    exact (hbd w hw p).2

lemma part_three_below_aux (τ : ℂ) (hτ : τ.im ≠ 0) (s : ℂ) (hs : 2 < s.re) (z₀ : ℂ)
    (hz₀ : z₀ ∉ lattice τ) :
    Tendsto (fun w => latticeZeta τ w s) (𝓝[{w | w.im < z₀.im}] z₀)
      (𝓝 (∑' p : ℤ × ℤ, (1 / (z₀ + p.1 + p.2 * τ) ^ s + Jp τ s z₀ p))) := by
  obtain ⟨ρ, hρ, bound, hb, hbd⟩ := loc_bound τ hτ z₀ hz₀ s hs
  unfold latticeZeta
  apply tendsto_tsum_of_dominated_convergence hb
  · intro p
    have h0 := lat_ne_zero τ z₀ hz₀ p
    unfold Jp
    split_ifs with hsl
    · rw [add_zero]
      have : ContinuousAt (fun w : ℂ => 1 / (w + p.1 + p.2 * τ) ^ s) z₀ := by
        have hc : ContinuousAt (fun w : ℂ => w + p.1 + p.2 * τ) z₀ := by fun_prop
        exact continuousAt_const.div (ContinuousAt.comp (f := fun w : ℂ => w + p.1 + p.2 * τ) (x := z₀)
          (continuousAt_cpow_const hsl) hc)
          (by rw [Ne, Complex.cpow_eq_zero_iff]; tauto)
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hsl
      have hre : (z₀ + p.1 + p.2 * τ).re < 0 :=
        lt_of_le_of_ne hsl.1 (fun h => h0 (Complex.ext h hsl.2))
      rw [add_assoc] at hre hsl
      have h := term_below s z₀ (p.1 + p.2 * τ) hre hsl.2
      simp only [← add_assoc] at h
      exact h
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hρ)] with w hw p
    exact (hbd w hw p).2

lemma hurwitz_hasSum' (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun j : ℕ => 1 / ((a : ℂ) + j) ^ s) (HurwitzZeta.hurwitzZeta a s) := by
  have := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := a) ⟨ha0, ha1⟩ hs
  have e : (fun j : ℕ => 1 / ((a : ℂ) + j) ^ s) = fun j : ℕ => 1 / ((j : ℂ) + a) ^ s := by
    funext j; rw [add_comm]
  rw [e]; exact this

lemma fract_ne (τ z₀ : ℂ) (hz₀ : z₀ ∉ lattice τ) (n0 : ℤ) (hn0 : (z₀ + n0 * τ).im = 0) :
    Int.fract (-(z₀ + n0 * τ).re) ≠ 0 := by
  set x := (z₀ + n0 * τ).re with hx
  have hxz : z₀ + n0 * τ = (x : ℂ) := Complex.ext (by simp [x]) (by simpa using hn0)
  intro h0
  apply hz₀
  rw [Int.fract, sub_eq_zero] at h0
  refine ⟨-⌊-x⌋, -n0, ?_⟩
  have h1 : z₀ = (x : ℂ) - n0 * τ := by rw [← hxz]; ring
  have h2 : x = -((⌊-x⌋ : ℤ) : ℝ) := by linarith
  have h0' : (x : ℂ) = -((⌊-x⌋ : ℤ) : ℂ) := by
    rw [h2]; push_cast; ring_nf
    simp
  rw [h1, h0']; push_cast; ring

lemma jump_hasSum (τ : ℂ) (hτ : τ.im ≠ 0) (s : ℂ) (hs : 2 < s.re) (z₀ : ℂ) (hz₀ : z₀ ∉ lattice τ)
    (n0 : ℤ) (hn0 : (z₀ + n0 * τ).im = 0) :
    HasSum (Jp τ s z₀) (2 * I * Complex.sin (Real.pi * s) *
      ∑' j : ℕ, 1 / (((Int.fract (-(z₀ + n0 * τ).re) : ℝ) : ℂ) + j) ^ s) := by
  have hfr := fract_ne τ z₀ hz₀ n0 hn0
  set x := (z₀ + n0 * τ).re with hx
  set a := Int.fract (-x) with ha
  have hxz : z₀ + n0 * τ = (x : ℂ) := Complex.ext (by simp [x]) (by simpa using hn0)
  have ha0' : 0 < a := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hfr)
  have ha1 : a < 1 := Int.fract_lt_one _
  have hH := hurwitz_hasSum' a ha0'.le ha1.le s (by linarith)
  rw [hH.tsum_eq]
  let g : ℕ → ℤ × ℤ := fun j => (⌊-x⌋ - j, n0)
  have hg : Function.Injective g := by
    intro i j h; simp only [g, Prod.mk.injEq] at h; omega
  have hval : ∀ j : ℕ, z₀ + ((g j).1 : ℂ) + ((g j).2 : ℂ) * τ = ((-(a + j) : ℝ) : ℂ) := by
    intro j
    have : z₀ + (((⌊-x⌋ - j : ℤ)) : ℂ) + (n0 : ℂ) * τ = (x : ℂ) + ((⌊-x⌋ - j : ℤ) : ℂ) := by
      rw [← hxz]; ring
    simp only [g]
    rw [this, ha, Int.fract]; push_cast; ring
  rw [← hg.hasSum_iff]
  · have e : Jp τ s z₀ ∘ g = fun j : ℕ => 2 * I * Complex.sin (Real.pi * s) * (1 / ((a : ℂ) + j) ^ s) := by
      funext j
      have hpos : (0 : ℝ) < a + j := by positivity
      show Jp τ s z₀ (g j) = _
      unfold Jp
      rw [hval j, if_neg]
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), neg_neg]
        push_cast; ring
      · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff]
        constructor
        · simp only [Complex.ofReal_re]; linarith
        · simp
    rw [e]; exact hH.mul_left _
  · intro p hp
    unfold Jp
    rw [if_pos]
    by_contra hsl
    apply hp
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hsl
    have him : (z₀ + p.1 + p.2 * τ).im = ((p.2 : ℝ) - n0) * τ.im := by
      have := hn0; simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero] at this ⊢
      linarith
    rw [him] at hsl
    have hp2 : p.2 = n0 := by
      rcases mul_eq_zero.mp hsl.2 with h | h
      · exact_mod_cast sub_eq_zero.mp h
      · exact absurd h hτ
    have hne := lat_ne_zero τ z₀ hz₀ p
    have hre : (z₀ + p.1 + p.2 * τ).re = x + p.1 := by
      rw [hp2, hx]; simp; ring
    have hre' : x + p.1 < 0 := by
      rw [← hre]
      refine lt_of_le_of_ne hsl.1 (fun h => hne (Complex.ext h ?_))
      rw [him, hp2]; simp
    have hle : p.1 ≤ ⌊-x⌋ := Int.le_floor.mpr (by linarith)
    refine ⟨(⌊-x⌋ - p.1).toNat, ?_⟩
    simp only [g]
    ext
    · simp only; omega
    · simp only; exact hp2.symm

lemma part_three (τ : ℂ) (hτ : τ.im ≠ 0) (s : ℂ) (hs : 2 < s.re) (z₀ : ℂ) (hz₀ : z₀ ∉ lattice τ)
    (n : ℤ) (hn : (z₀ + n * τ).im = 0) :
    Tendsto (fun w => latticeZeta τ w s) (𝓝[{w | z₀.im ≤ w.im}] z₀) (𝓝 (latticeZeta τ z₀ s)) ∧
    Tendsto (fun w => latticeZeta τ w s) (𝓝[{w | w.im < z₀.im}] z₀)
      (𝓝 (latticeZeta τ z₀ s + 2 * I * Complex.sin (Real.pi * s) *
        ∑' j : ℕ, 1 / (((Int.fract (-(z₀ + n * τ).re) : ℝ) : ℂ) + j) ^ s)) := by
  refine ⟨part_three_above τ hτ s hs z₀ hz₀, ?_⟩
  have h := part_three_below_aux τ hτ s hs z₀ hz₀
  have hJ := jump_hasSum τ hτ s hs z₀ hz₀ n hn
  have hT : Summable (fun p : ℤ × ℤ => 1 / (z₀ + p.1 + p.2 * τ) ^ s) :=
    (part_zero τ hτ z₀ s hs).of_norm
  rw [Summable.tsum_add hT hJ.summable, hJ.tsum_eq] at h
  exact h

lemma hz_ne_zero (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (s : ℂ) (hs : 2 < s.re) :
    ∑' j : ℕ, 1 / ((a : ℂ) + j) ^ s ≠ 0 := by
  have hH := hurwitz_hasSum' a ha0.le ha1.le s (by linarith)
  rw [hH.summable.tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  set σ := s.re with hσ
  have hn0 : ‖1 / (a : ℂ) ^ s‖ = a ^ (-σ) := by
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos ha0, Real.rpow_neg ha0.le, one_div]
  have hterm : ∀ j : ℕ, ‖1 / ((a : ℂ) + ((j : ℂ) + 1)) ^ s‖ ≤ a ^ (-σ) * (1 / ((j : ℝ) + 2) ^ 2) := by
    intro j
    have hpos : (0 : ℝ) < a + j + 1 := by positivity
    have e : (a : ℂ) + ((j : ℂ) + 1) = ((a + j + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos hpos, one_div,
      ← Real.rpow_neg hpos.le]
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have h1 : a * ((j : ℝ) + 2) ≤ a + j + 1 := by nlinarith
    have h2 : (0 : ℝ) < a * ((j : ℝ) + 2) := by positivity
    calc (a + j + 1) ^ (-σ) ≤ (a * ((j : ℝ) + 2)) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos h2 h1 (by linarith)
      _ = a ^ (-σ) * ((j : ℝ) + 2) ^ (-σ) := Real.mul_rpow ha0.le (by positivity)
      _ ≤ a ^ (-σ) * ((j : ℝ) + 2) ^ (-(2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ha0.le _)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = a ^ (-σ) * (1 / ((j : ℝ) + 2) ^ 2) := by
          rw [Real.rpow_neg (by positivity : (0:ℝ) ≤ (j:ℝ) + 2) (2:ℝ), Real.rpow_two, one_div]
  have hz2 : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    norm_num at this
    simp only [one_div]; exact this
  have hbound := tsum_of_norm_bounded (hz2.mul_left (a ^ (-σ))) hterm
  have hpi : Real.pi ^ 2 / 6 - 1 < 1 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hapos : 0 < a ^ (-σ) := Real.rpow_pos_of_pos ha0 _
  intro h
  have : ‖1 / (a : ℂ) ^ s‖ ≤ ‖∑' j : ℕ, 1 / ((a : ℂ) + ((j : ℂ) + 1)) ^ s‖ := by
    rw [add_eq_zero_iff_eq_neg.mp h, norm_neg]
  rw [hn0] at this
  nlinarith

lemma part_two (τ : ℂ) (hτ : τ.im ≠ 0) (s : ℂ) (hs : 2 < s.re) (z₀ : ℂ) (hz₀ : z₀ ∉ lattice τ) :
    AnalyticAt ℂ (fun w => latticeZeta τ w s) z₀ ↔
      ((∃ k : ℤ, s = k) ∨ ∀ n : ℤ, z₀.im ≠ n * τ.im) := by
  constructor
  · intro han
    by_contra hcon
    push Not at hcon
    obtain ⟨hk, n, hn⟩ := hcon
    have hn0 : (z₀ + ((-n : ℤ) : ℂ) * τ).im = 0 := by simp [hn]
    have hb := (part_three τ hτ s hs z₀ hz₀ (-n) hn0).2
    have hc : Tendsto (fun w => latticeZeta τ w s) (𝓝[{w | w.im < z₀.im}] z₀)
        (𝓝 (latticeZeta τ z₀ s)) :=
      han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have : NeBot (𝓝[{w : ℂ | w.im < z₀.im}] z₀) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro ε hε
      refine ⟨z₀ - ((ε / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
      · show (z₀ - ((ε / 2 : ℝ) : ℂ) * I).im < z₀.im
        simp; linarith
      · rw [dist_eq_norm]
        simp [abs_of_pos hε]
        linarith
    have heq := tendsto_nhds_unique hc hb
    have hJ : 2 * I * Complex.sin (Real.pi * s) *
        ∑' j : ℕ, 1 / (((Int.fract (-(z₀ + ((-n : ℤ) : ℂ) * τ).re) : ℝ) : ℂ) + j) ^ s = 0 := by
      linear_combination -heq
    have hsin : Complex.sin (Real.pi * s) ≠ 0 := by
      rw [Ne, Complex.sin_eq_zero_iff]
      rintro ⟨k, hk'⟩
      apply hk k
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      apply mul_left_cancel₀ hpi
      rw [hk']; ring
    have hfr := fract_ne τ z₀ hz₀ (-n) hn0
    have hpos : 0 < Int.fract (-(z₀ + ((-n : ℤ) : ℂ) * τ).re) :=
      lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hfr)
    have hH := hz_ne_zero _ hpos (Int.fract_lt_one _) s hs
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    exact mul_ne_zero (mul_ne_zero h2I hsin) hH hJ
  · rintro (⟨k, rfl⟩ | hlines)
    · obtain ⟨ρ, hρ, bound, hb, hbd⟩ := loc_bound τ hτ z₀ hz₀ (k : ℂ) hs
      have hd : DifferentiableOn ℂ (fun w => latticeZeta τ w (k : ℂ)) (Metric.ball z₀ ρ) := by
        unfold latticeZeta
        apply differentiableOn_tsum_of_summable_norm hb _ Metric.isOpen_ball
          (fun p w hw => (hbd w hw p).2)
        intro p w hw
        apply DifferentiableAt.differentiableWithinAt
        have hne := (hbd w hw p).1
        simp only [Complex.cpow_intCast]
        exact (differentiableAt_const _).div
          ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + p.1 + p.2 * τ) w).zpow (Or.inl hne))
          (zpow_ne_zero _ hne)
      exact hd.analyticAt (Metric.ball_mem_nhds z₀ hρ)
    · obtain ⟨ρ, hρ, bound, hb, hbd⟩ := loc_bound τ hτ z₀ hz₀ s hs
      have hτ' : 0 < |τ.im| := abs_pos.mpr hτ
      let D : ℤ → ℝ := fun n => |z₀.im + n * τ.im|
      have hD : ∀ n, 0 < D n := by
        intro n; apply abs_pos.mpr; intro h; apply hlines (-n); push_cast; linarith
      have hev : ∀ᶠ n in cofinite, 1 ≤ D n := by
        have hfin : {n : ℤ | ¬ 1 ≤ D n} ⊆
            Icc (-(⌈(|z₀.im| + 1) / |τ.im|⌉₊ : ℤ)) (⌈(|z₀.im| + 1) / |τ.im|⌉₊ : ℤ) := by
          intro n hn
          have hn' : D n < 1 := not_le.mp hn
          have h1 : |(n : ℝ)| * |τ.im| - |z₀.im| ≤ D n := by
            have := abs_sub_abs_le_abs_sub ((n : ℝ) * τ.im) (-z₀.im)
            rw [sub_neg_eq_add, abs_neg, abs_mul, add_comm] at this; exact this
          have h2 : |(n : ℝ)| < (|z₀.im| + 1) / |τ.im| := by rw [lt_div_iff₀ hτ']; linarith
          have h3 : (|z₀.im| + 1) / |τ.im| ≤ (⌈(|z₀.im| + 1) / |τ.im|⌉₊ : ℝ) := Nat.le_ceil _
          have key : |(n : ℝ)| < (⌈(|z₀.im| + 1) / |τ.im|⌉₊ : ℝ) := by linarith
          rw [abs_lt] at key
          constructor
          · have := key.1; exact_mod_cast this.le
          · have := key.2; exact_mod_cast this.le
        exact Filter.eventually_cofinite.mpr ((Set.finite_Icc _ _).subset hfin)
      obtain ⟨r, hr, hrD⟩ := exists_pos_le_of_cofinite D hD hev
      have hsub : Metric.ball z₀ (min ρ r) ⊆ Metric.ball z₀ ρ :=
        Metric.ball_subset_ball (min_le_left _ _)
      have hd : DifferentiableOn ℂ (fun w => latticeZeta τ w s) (Metric.ball z₀ (min ρ r)) := by
        unfold latticeZeta
        apply differentiableOn_tsum_of_summable_norm hb _ Metric.isOpen_ball
          (fun p w hw => (hbd w (hsub hw) p).2)
        intro p w hw
        apply DifferentiableAt.differentiableWithinAt
        have hne := (hbd w (hsub hw) p).1
        have hslit : w + p.1 + p.2 * τ ∈ slitPlane := by
          rw [Complex.mem_slitPlane_iff]; right
          have hw' : |w.im - z₀.im| < r := by
            rw [Metric.mem_ball, dist_eq_norm] at hw
            have := Complex.abs_im_le_norm (w - z₀)
            rw [Complex.sub_im] at this
            linarith [min_le_right ρ r]
          have hDp := hrD p.2
          simp only [D] at hDp
          intro h0
          simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero] at h0
          have : z₀.im + p.2 * τ.im = -(w.im - z₀.im) := by linarith
          rw [this, abs_neg] at hDp
          linarith
        exact (differentiableAt_const _).div
          ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + p.1 + p.2 * τ) w).cpow_const hslit)
          (by rw [Ne, Complex.cpow_eq_zero_iff]; tauto)
      exact hd.analyticAt (Metric.ball_mem_nhds z₀ (lt_min hρ hr))
end OMA.P164427

theorem OMA.solution : type_of% @OMA.S_mo_164427.main := by
  intro τ hτ
  exact ⟨fun z _ s hs => OMA.P164427.part_zero τ hτ z s hs,
    fun z hz => OMA.P164427.part_one τ hτ z hz,
    fun s hs z hz => OMA.P164427.part_two τ hτ s hs z hz,
    fun s hs z₀ hz₀ n hn => OMA.P164427.part_three τ hτ s hs z₀ hz₀ n hn⟩
