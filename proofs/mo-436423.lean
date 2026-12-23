import OMAStatements.S_mo_436423

-- Credit: @kent234535

open MeasureTheory Filter Topology Set Real OMA.S_mo_436423

namespace OMA.P_mo_436423

/-! ## Section 1: Elementary Calculus & Integrability Helpers -/

lemma deriv_hasDerivAt_of_contDiff2 {u : ℝ → ℝ} (hC2 : ContDiff ℝ 2 u) (x : ℝ) :
    HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
  have h1 : ContDiff ℝ 1 u := hC2.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hC2).2.2
  refine ⟨(h1.differentiable (by norm_num) x).hasDerivAt, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hd1.differentiable (by norm_num) x).hasDerivAt

lemma continuous_derivs_of_contDiff2 {u : ℝ → ℝ} (hC2 : ContDiff ℝ 2 u) :
    Continuous u ∧ Continuous (deriv u) ∧ Continuous (iteratedDeriv 2 u) := by
  have hd1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hC2).2.2
  have hd1' : ContDiff ℝ ((0 : ℕ) + 1) (deriv u) := by simpa using hd1
  have hd2 : Continuous (deriv (deriv u)) := (contDiff_succ_iff_deriv.mp hd1').2.2.continuous
  refine ⟨hC2.continuous, hd1.continuous, ?_⟩
  have heq : iteratedDeriv 2 u = deriv (deriv u) := by
    funext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [heq]
  exact hd2

lemma hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => f t ^ 2) (2 * f x * f') x := by
  have h : HasDerivAt (fun t => f t * f t) (f' * f x + f x * f') x := hf.mul hf
  have heq : (fun t => f t ^ 2) = fun t => f t * f t := funext fun t => sq (f t)
  rw [heq]
  exact h.congr_deriv (by ring)

lemma hasDerivAt_neg_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' (-x)) :
    HasDerivAt (fun t => f (-t)) (-f') x := by
  have h : HasDerivAt (f ∘ Neg.neg) (f' * (-1)) x := hf.comp x (hasDerivAt_neg x)
  exact h.congr_deriv (by ring)

lemma hasDerivAt_neg_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => -f t) (-f') x := hf.neg

lemma hasDerivAt_exp_mul {c x : ℝ} :
    HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * x)) x := by
  have h : HasDerivAt (Real.exp ∘ fun s => c * s) (Real.exp (c * x) * (c * 1)) x :=
    (Real.hasDerivAt_exp (c * x)).comp x ((hasDerivAt_id x).const_mul c)
  exact h.congr_deriv (by ring)

lemma intOn_add {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) :
    IntegrableOn (fun x => f x + g x) s := hf.add hg

lemma intOn_sub {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) :
    IntegrableOn (fun x => f x - g x) s := hf.sub hg

lemma intOn_const_mul {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s) (c : ℝ) :
    IntegrableOn (fun x => c * f x) s := hf.const_mul c

lemma intOn_div_const {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IntegrableOn f s) (c : ℝ) :
    IntegrableOn (fun x => f x / c) s := hf.div_const c

lemma int_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => f x + g x) := hf.add hg

lemma int_div_const {f : ℝ → ℝ} (hf : Integrable f) (c : ℝ) :
    Integrable (fun x => f x / c) := hf.div_const c

/-- FTC on `Ioi a` (`a : ℝ`) for a `C¹` antiderivative with finite limit at `+∞`. -/
lemma ftc_Ioi {F f : ℝ → ℝ} {a L_inf : ℝ}
    (hderiv : ∀ x ≥ a, HasDerivAt F (f x) x)
    (hcont : ContinuousOn f (Ici a))
    (hint : IntegrableOn f (Ioi a))
    (h_inf : Tendsto F atTop (𝓝 L_inf)) :
    ∫ x in Ioi a, f x = L_inf - F a := by
  have h1 : Tendsto (fun R : ℝ => ∫ x in a..R, f x) atTop (𝓝 (∫ x in Ioi a, f x)) :=
    intervalIntegral_tendsto_integral_Ioi a hint tendsto_id
  have h2 : Tendsto (fun R : ℝ => ∫ x in a..R, f x) atTop (𝓝 (L_inf - F a)) := by
    have hsub : Tendsto (fun R : ℝ => F R - F a) atTop (𝓝 (L_inf - F a)) := h_inf.sub_const (F a)
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop a] with R hR
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ?_
    · rw [uIcc_of_le hR] at hx
      exact hderiv x hx.1
    · exact (hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR
  exact tendsto_nhds_unique h1 h2

/-- Improper integral continuity as lower endpoint approaches `0⁺`. -/
lemma tendsto_integral_Ioi_right {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi (0 : ℝ))) :
    Tendsto (fun η : ℝ => ∫ x in Ioi η, f x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Ioi (0 : ℝ), f x)) := by
  have hrew : ∀ η > (0 : ℝ), ∫ x in Ioi η, f x = ∫ x, (Ioi η).indicator f x :=
    fun η _ => (integral_indicator measurableSet_Ioi).symm
  rw [← integral_indicator measurableSet_Ioi]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun η x => (Ioi η).indicator f x) (fun x => ‖(Ioi (0 : ℝ)).indicator f x‖)
    ?_ ?_ ?_ ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact ((hint.mono_set (Ioi_subset_Ioi (le_of_lt hη))).integrable_indicator measurableSet_Ioi).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    refine Eventually.of_forall fun x => ?_
    by_cases hx : η < x
    · have hx0 : (0 : ℝ) < x := lt_trans hη hx
      simp only [Set.indicator_of_mem (show x ∈ Ioi η from hx),
        Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx0), le_rfl]
    · simp only [Set.indicator_of_notMem (show x ∉ Ioi η from hx), norm_zero, norm_nonneg]
  · exact (hint.integrable_indicator measurableSet_Ioi).norm
  · refine Eventually.of_forall fun x => ?_
    by_cases hx0 : (0 : ℝ) < x
    · have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), (Ioi η).indicator f x = (Ioi (0 : ℝ)).indicator f x := by
        have hmem : Ioo (0 : ℝ) x ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hx0
        filter_upwards [hmem] with η hη
        simp only [Set.indicator_of_mem (show x ∈ Ioi η from hη.2),
          Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx0)]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    · have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), (Ioi η).indicator f x = (Ioi (0 : ℝ)).indicator f x := by
        filter_upwards [self_mem_nhdsWithin] with η hη
        have hη' : (0 : ℝ) < η := hη
        have hxη : ¬ (η < x) := by linarith
        simp only [Set.indicator_of_notMem (show x ∉ Ioi η from hxη),
          Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx0)]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact (hrew η hη).symm

/-- FTC on `Ioi 0` when the derivative exists on `(0, ∞)` and `F` has limits at `0⁺` and `+∞`. -/
lemma ftc_Ioi_zero {F f : ℝ → ℝ} {L₀ L_inf : ℝ}
    (hderiv : ∀ x > 0, HasDerivAt F (f x) x)
    (hcont : ContinuousOn f (Ioi 0))
    (hint : IntegrableOn f (Ioi 0))
    (h0 : Tendsto F (𝓝[>] 0) (𝓝 L₀))
    (h_inf : Tendsto F atTop (𝓝 L_inf)) :
    ∫ x in Ioi (0 : ℝ), f x = L_inf - L₀ := by
  have h1 : Tendsto (fun η : ℝ => ∫ x in Ioi η, f x) (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, f x)) :=
    tendsto_integral_Ioi_right hint
  have h2 : Tendsto (fun η : ℝ => L_inf - F η) (𝓝[>] 0) (𝓝 (L_inf - L₀)) :=
    tendsto_const_nhds.sub h0
  have heq : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∫ x in Ioi η, f x = L_inf - F η := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη' : (0 : ℝ) < η := hη
    exact ftc_Ioi (fun x hx => hderiv x (lt_of_lt_of_le hη' hx))
      (hcont.mono fun x hx => lt_of_lt_of_le hη' (show η ≤ x from hx))
      (hint.mono_set (Ioi_subset_Ioi (le_of_lt hη'))) h_inf
  exact tendsto_nhds_unique h1 (h2.congr' (heq.mono fun _ h => h.symm))

/-- Elementary quadratic-discriminant Cauchy–Schwarz on `Ioi 0`. -/
lemma integral_mul_sq_le_Ioi {f g : ℝ → ℝ}
    (hf2 : IntegrableOn (fun x => f x ^ 2) (Ioi (0 : ℝ)))
    (hg2 : IntegrableOn (fun x => g x ^ 2) (Ioi (0 : ℝ)))
    (hfg : IntegrableOn (fun x => f x * g x) (Ioi (0 : ℝ))) :
    (∫ x in Ioi (0 : ℝ), f x * g x) ^ 2 ≤
      (∫ x in Ioi (0 : ℝ), f x ^ 2) * (∫ x in Ioi (0 : ℝ), g x ^ 2) := by
  set A := ∫ x in Ioi (0 : ℝ), f x ^ 2
  set B := ∫ x in Ioi (0 : ℝ), f x * g x
  set C := ∫ x in Ioi (0 : ℝ), g x ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), (t * f x - g x) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => (t ^ 2 * (f x ^ 2) - 2 * t * (f x * g x)) + g x ^ 2 := by
      funext x; ring
    rw [hexp] at hnn
    have h1 : IntegrableOn (fun x => t ^ 2 * f x ^ 2) (Ioi (0 : ℝ)) := intOn_const_mul hf2 (t ^ 2)
    have h2 : IntegrableOn (fun x => 2 * t * (f x * g x)) (Ioi (0 : ℝ)) := intOn_const_mul hfg (2 * t)
    rw [integral_add (intOn_sub h1 h2) hg2, integral_sub h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · rw [← hA0] at hquad
    have hB0 : B = 0 := by
      by_contra hne
      have h1 := hquad (C / (2 * B) + 1)
      have h2 := hquad (C / (2 * B) - 1)
      have hprod : 2 * (C / (2 * B) + 1) * B = C + 2 * B := by field_simp [hne]
      have hprod2 : 2 * (C / (2 * B) - 1) * B = C - 2 * B := by field_simp [hne]
      have : 0 ≤ -2 * B := by linarith
      have : 0 ≤ 2 * B := by linarith
      exact hne (by linarith)
    rw [hB0, ← hA0]; norm_num
  · have h := hquad (B / A)
    have heq : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [ne_of_gt hApos]; ring
    rw [heq, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

lemma abs_integral_mul_le_sqrt_Ioi {f g : ℝ → ℝ}
    (hf2 : IntegrableOn (fun x => f x ^ 2) (Ioi (0 : ℝ)))
    (hg2 : IntegrableOn (fun x => g x ^ 2) (Ioi (0 : ℝ)))
    (hfg : IntegrableOn (fun x => f x * g x) (Ioi (0 : ℝ))) :
    |∫ x in Ioi (0 : ℝ), f x * g x| ≤
      Real.sqrt ((∫ x in Ioi (0 : ℝ), f x ^ 2) * (∫ x in Ioi (0 : ℝ), g x ^ 2)) := by
  have hsq := integral_mul_sq_le_Ioi hf2 hg2 hfg
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Simple polynomial vs exponential bounds on `[0, ∞)`. -/
lemma mul_exp_le_of_nonneg {x c : ℝ} (_hx : 0 ≤ x) (hc : 0 < c) :
    x * Real.exp (-(c * x)) ≤ 1 / c := by
  have h1 : c * x + 1 ≤ Real.exp (c * x) := Real.add_one_le_exp (c * x)
  have h2 : c * x ≤ Real.exp (c * x) := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hc]
  nlinarith

lemma sq_exp_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-x / 4) ≤ 64 := by
  have h1 : x / 8 + 1 ≤ Real.exp (x / 8) := Real.add_one_le_exp (x / 8)
  have h2 : x / 8 ≤ Real.exp (x / 8) := by linarith
  have hsq : (x / 8) ^ 2 ≤ Real.exp (x / 8) ^ 2 := by nlinarith
  have hexp : Real.exp (x / 8) ^ 2 = Real.exp (x / 4) := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [hexp] at hsq
  have hneg : Real.exp (-x / 4) = (Real.exp (x / 4))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

lemma integrableOn_exp_neg_quarter (a : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x / 4)) (Ioi a) := by
  have heq : (fun x : ℝ => Real.exp (-x / 4)) = fun x : ℝ => Real.exp (-(1 / 4 : ℝ) * x) := by
    funext x; congr 1; ring
  rw [heq]
  exact integrableOn_exp_mul_Ioi (by norm_num) a

lemma integrableOn_exp_neg_half (a : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x / 2)) (Ioi a) := by
  have heq : (fun x : ℝ => Real.exp (-x / 2)) = fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x) := by
    funext x; congr 1; ring
  rw [heq]
  exact integrableOn_exp_mul_Ioi (by norm_num) a

lemma integrableOn_inv_sqrt_Ioc : IntegrableOn (fun x : ℝ => 1 / Real.sqrt x) (Ioc (0 : ℝ) 1) := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp h1
  refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioc
  dsimp only
  have hx0 : 0 ≤ x := le_of_lt hx.1
  rw [Real.rpow_neg hx0, ← Real.sqrt_eq_rpow, one_div]

/-! ## Section 2: Reflection, Exponential Decay, Uniqueness, Parity & Orthogonality -/

lemma eigen_integrable_sq {u : ℝ → ℝ} {E : ℝ} (hu : IsNormEigen u E) :
    Integrable (fun x : ℝ => u x ^ 2) := by
  by_contra h
  have h0 := integral_undef h
  linarith [hu.2.2]

lemma eigen_neg {u : ℝ → ℝ} {E : ℝ} (hu : IsNormEigen u E) :
    IsNormEigen (fun x => -u x) E := by
  refine ⟨hu.1.neg, fun x => ?_, ?_⟩
  · have h2 : iteratedDeriv 2 (fun t => -u t) x = -iteratedDeriv 2 u x := by
      have : (fun t => -u t) = -u := rfl
      rw [this, iteratedDeriv_neg]
    rw [h2]
    linarith [hu.2.1 x]
  · simpa only [neg_sq] using hu.2.2

lemma eigen_reflect {u : ℝ → ℝ} {E : ℝ} (hu : IsNormEigen u E) :
    IsNormEigen (fun x => u (-x)) E := by
  have hC2 : ContDiff ℝ 2 (fun x => u (-x)) := hu.1.comp contDiff_neg
  refine ⟨hC2, fun x => ?_, ?_⟩
  · have hd1 : deriv (fun t => u (-t)) = fun t => -deriv u (-t) := by
      funext t
      exact (hasDerivAt_neg_comp (deriv_hasDerivAt_of_contDiff2 hu.1 (-t)).1).deriv
    have h2 : iteratedDeriv 2 (fun t => u (-t)) x = iteratedDeriv 2 u (-x) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      have h1 := hasDerivAt_neg_fun (hasDerivAt_neg_comp (deriv_hasDerivAt_of_contDiff2 hu.1 (-x)).2)
      simpa only [neg_neg] using h1.deriv
    rw [h2]
    have hode := hu.2.1 (-x)
    rw [abs_neg] at hode
    exact hode
  · rw [integral_neg_eq_self (fun x => u x ^ 2) volume, hu.2.2]

/-- Exponential decay of `u` and `u'` on `[0, ∞)` for any normalized eigenfunction. -/
lemma eigen_exp_decay_pos {u : ℝ → ℝ} {E : ℝ} (hu : IsNormEigen u E) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x →
      |u x| ≤ C * Real.exp (-x / 4) ∧ |deriv u x| ≤ C * Real.exp (-x / 4) := by
  rcases continuous_derivs_of_contDiff2 hu.1 with ⟨hcu, hcdu, hcd2u⟩
  have hint_sq : Integrable (fun x => u x ^ 2) := eigen_integrable_sq hu
  let R₀ : ℝ := (max 0 E + 1) ^ 2
  have hR₀_ge1 : (1 : ℝ) ≤ R₀ := by
    have : 0 ≤ max 0 E := le_max_left 0 E
    nlinarith
  have hpot : ∀ x ≥ R₀, (1 : ℝ) ≤ Real.sqrt |x| - E := by
    intro x hx
    have hxpos : 0 ≤ x := by linarith
    rw [abs_of_nonneg hxpos]
    have hsq : max 0 E + 1 ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by linarith [le_max_left 0 E] : 0 ≤ max 0 E + 1)]
      exact Real.sqrt_le_sqrt hx
    linarith [le_max_right 0 E]
  -- Step 1: `g(x) = u(x)^2`, `q(x) = exp (-x) * (g'(x) + g(x))` is nondecreasing on `[R₀, ∞)`.
  let g : ℝ → ℝ := fun x => u x ^ 2
  let g' : ℝ → ℝ := fun x => 2 * u x * deriv u x
  let q : ℝ → ℝ := fun x => Real.exp (-x) * (g' x + g x)
  have hq_deriv : ∀ x : ℝ, HasDerivAt q
      (Real.exp (-x) * (2 * deriv u x ^ 2 + (2 * (Real.sqrt |x| - E) - 1) * u x ^ 2)) x := by
    intro x
    rcases deriv_hasDerivAt_of_contDiff2 hu.1 x with ⟨hdu, hd2u⟩
    have hg1 : HasDerivAt g (g' x) x := hasDerivAt_sq hdu
    have hg2 : HasDerivAt g' (2 * deriv u x ^ 2 + 2 * u x * iteratedDeriv 2 u x) x :=
      ((hdu.const_mul 2).mul hd2u).congr_deriv (by ring)
    have hexp : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x :=
      hasDerivAt_neg_comp (Real.hasDerivAt_exp (-x))
    refine (hexp.mul (hg2.add hg1)).congr_deriv ?_
    have hode : iteratedDeriv 2 u x = (Real.sqrt |x| - E) * u x := by linarith [hu.2.1 x]
    rw [hode]
    dsimp only [Pi.add_apply, g, g']
    ring
  have hq_mono : MonotoneOn q (Ici R₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici R₀) ?_ ?_ ?_
    · exact (fun x _ => (hq_deriv x).continuousAt.continuousWithinAt)
    · exact fun x _ => (hq_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxR : R₀ ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      rw [(hq_deriv x).deriv]
      have hp := hpot x hxR
      have hexp : 0 ≤ Real.exp (-x) := le_of_lt (Real.exp_pos _)
      have hinner : 0 ≤ 2 * deriv u x ^ 2 + (2 * (Real.sqrt |x| - E) - 1) * u x ^ 2 := by
        nlinarith [sq_nonneg (deriv u x), sq_nonneg (u x)]
      exact mul_nonneg hexp hinner
  -- Step 2: `q(x) ≤ 0` for all `x ≥ R₀`, else `g(x) → +∞`, contradicting `∫ g = 1`.
  have hq_le : ∀ x ≥ R₀, q x ≤ 0 := by
    intro x₀ hx₀
    by_contra hpos
    push Not at hpos
    set c := q x₀
    have hc : 0 < c := hpos
    have hF_deriv : ∀ x : ℝ, HasDerivAt (fun t => Real.exp t * g t) (Real.exp (2 * x) * q x) x := by
      intro x
      have hdu := (deriv_hasDerivAt_of_contDiff2 hu.1 x).1
      have hg1 : HasDerivAt g (g' x) x := hasDerivAt_sq hdu
      refine ((Real.hasDerivAt_exp x).mul hg1).congr_deriv ?_
      have hexp2 : Real.exp (2 * x) * Real.exp (-x) = Real.exp x := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [q]
      calc Real.exp x * g x + Real.exp x * g' x
          = Real.exp x * (g' x + g x) := by ring
        _ = (Real.exp (2 * x) * Real.exp (-x)) * (g' x + g x) := by rw [hexp2]
        _ = Real.exp (2 * x) * (Real.exp (-x) * (g' x + g x)) := by ring
    have hlow : ∀ x ≥ x₀, (c / 2) * Real.exp x - (c / 2) * Real.exp (2 * x₀) ≤ g x := by
      intro x hx
      have hdiff_deriv : ∀ t : ℝ, HasDerivAt
          (fun s => Real.exp s * g s - (c / 2) * Real.exp (2 * s))
          (Real.exp (2 * t) * (q t - c)) t := by
        intro t
        have h2 : HasDerivAt (fun s => (c / 2) * Real.exp (2 * s)) (c * Real.exp (2 * t)) t :=
          ((hasDerivAt_exp_mul (c := 2) (x := t)).const_mul (c / 2)).congr_deriv (by ring)
        exact ((hF_deriv t).sub h2).congr_deriv (by ring)
      have hmono : MonotoneOn (fun s => Real.exp s * g s - (c / 2) * Real.exp (2 * s)) (Ici x₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici x₀)
          (fun t _ => (hdiff_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hdiff_deriv t).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        have htx : x₀ ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        rw [(hdiff_deriv t).deriv]
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (sub_nonneg.mpr (hq_mono hx₀ (le_trans hx₀ htx) htx))
      have hge := hmono self_mem_Ici hx hx
      have hge' : (c / 2) * Real.exp (2 * x) - (c / 2) * Real.exp (2 * x₀) ≤ Real.exp x * g x := by
        have h0 : 0 ≤ Real.exp x₀ * g x₀ := mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
        linarith
      have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; congr 1; ring
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp (by linarith)
      have hexp_pos : 0 < Real.exp x := Real.exp_pos x
      have hmul : ((c / 2) * Real.exp x - (c / 2) * Real.exp (2 * x₀)) * Real.exp x ≤ g x * Real.exp x := by
        have hterm : (c / 2) * Real.exp (2 * x₀) ≤ (c / 2) * Real.exp (2 * x₀) * Real.exp x :=
          le_mul_of_one_le_right (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))) hexp_ge1
        nlinarith [h2x]
      exact le_of_mul_le_mul_right hmul hexp_pos
    -- Pick `X ≥ x₀` with `(c / 2) * exp X ≥ 1 + (c / 2) * exp (2 * x₀)`.
    let M := 1 + (c / 2) * Real.exp (2 * x₀)
    have hM_pos : 0 < M := by positivity
    let X := max x₀ (Real.log (2 * M / c))
    have hX_ge : ∀ x ∈ Ioc X (X + 2), (1 : ℝ) ≤ g x := by
      intro x hx
      have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) (le_of_lt hx.1)
      have hxlog : Real.log (2 * M / c) ≤ x := le_trans (le_max_right _ _) (le_of_lt hx.1)
      have hexp_ge : 2 * M / c ≤ Real.exp x := by
        rw [← Real.exp_log (by positivity : 0 < 2 * M / c)]
        exact Real.exp_le_exp.mpr hxlog
      have hmul : M ≤ (c / 2) * Real.exp x := by
        have := mul_le_mul_of_nonneg_left hexp_ge (by linarith : 0 ≤ c / 2)
        have hsimp : (c / 2) * (2 * M / c) = M := by field_simp [ne_of_gt hc]
        linarith
      dsimp only [M] at hmul
      linarith [hlow x hxx₀]
    have hint_Ioc : IntegrableOn g (Ioc X (X + 2)) := hint_sq.integrableOn
    have h2_le : (2 : ℝ) ≤ ∫ x in Ioc X (X + 2), g x := by
      have hconst : ∫ _x in Ioc X (X + 2), (1 : ℝ) = 2 := by
        simp [show X + 2 - X = 2 by ring]
      have hmono := setIntegral_mono_on
        ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        hint_Ioc measurableSet_Ioc hX_ge
      linarith
    have hle1 : ∫ x in Ioc X (X + 2), g x ≤ 1 := by
      calc ∫ x in Ioc X (X + 2), g x ≤ ∫ x, g x :=
            setIntegral_le_integral hint_sq (Eventually.of_forall fun x => sq_nonneg (u x))
        _ = 1 := hu.2.2
    linarith
  -- Step 3: `exp x * g x` is antitone on `[R₀, ∞)`, giving `|u x| ≤ C₀ * exp (-x / 2)`.
  have hEg_anti : AntitoneOn (fun t => Real.exp t * g t) (Ici R₀) := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t => Real.exp t * g t) (Real.exp (2 * x) * q x) x := by
      intro x
      have hdu := (deriv_hasDerivAt_of_contDiff2 hu.1 x).1
      have hg1 : HasDerivAt g (g' x) x := hasDerivAt_sq hdu
      refine ((Real.hasDerivAt_exp x).mul hg1).congr_deriv ?_
      have hexp2 : Real.exp (2 * x) * Real.exp (-x) = Real.exp x := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [q]
      calc Real.exp x * g x + Real.exp x * g' x
          = Real.exp x * (g' x + g x) := by ring
        _ = (Real.exp (2 * x) * Real.exp (-x)) * (g' x + g x) := by rw [hexp2]
        _ = Real.exp (2 * x) * (Real.exp (-x) * (g' x + g x)) := by ring
    refine antitoneOn_of_deriv_nonpos (convex_Ici R₀)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hxR : R₀ ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    rw [(hderiv x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (hq_le x hxR)
  let C₀ : ℝ := Real.sqrt (Real.exp R₀ * u R₀ ^ 2) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have hu_tail : ∀ x ≥ R₀, |u x| ≤ C₀ * Real.exp (-x / 2) := by
    intro x hx
    have hle := hEg_anti self_mem_Ici hx hx
    have hsq : u x ^ 2 ≤ (Real.exp R₀ * u R₀ ^ 2) * Real.exp (-x) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos x)]
      linarith
    have hsq2 : u x ^ 2 ≤ (C₀ * Real.exp (-x / 2)) ^ 2 := by
      have hC0sq : Real.exp R₀ * u R₀ ^ 2 ≤ C₀ ^ 2 := by
        have hnn : 0 ≤ Real.exp R₀ * u R₀ ^ 2 := mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
        have hs : Real.sqrt (Real.exp R₀ * u R₀ ^ 2) ^ 2 = Real.exp R₀ * u R₀ ^ 2 := Real.sq_sqrt hnn
        nlinarith [Real.sqrt_nonneg (Real.exp R₀ * u R₀ ^ 2)]
      have hexp2 : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, hexp2]
      exact le_trans hsq (mul_le_mul_of_nonneg_right hC0sq (le_of_lt (Real.exp_pos _)))
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt (u x ^ 2) ≤ Real.sqrt ((C₀ * Real.exp (-x / 2)) ^ 2) := Real.sqrt_le_sqrt hsq2
      _ = C₀ * Real.exp (-x / 2) := Real.sqrt_sq (by positivity)
  -- Step 4: Exponential decay of `u''` and hence `u'` on `[R₀, ∞)`.
  let C₁ : ℝ := (4 + |E|) * C₀
  have hC₁_pos : 0 < C₁ := by positivity
  have hd2_tail : ∀ x ≥ R₀, |iteratedDeriv 2 u x| ≤ C₁ * Real.exp (-x / 4) := by
    intro x hx
    have hxpos : 0 ≤ x := by linarith
    have hode : iteratedDeriv 2 u x = (Real.sqrt x - E) * u x := by
      have := hu.2.1 x; rw [abs_of_nonneg hxpos] at this; linarith
    rw [hode, abs_mul]
    have hsqrt_le : Real.sqrt x ≤ x := by
      have h1 : (1 : ℝ) ≤ x := by linarith
      calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_sq hxpos
    have hcoef : |Real.sqrt x - E| ≤ x + |E| := by
      have : -(x + |E|) ≤ Real.sqrt x - E ∧ Real.sqrt x - E ≤ x + |E| := by
        constructor
        · linarith [Real.sqrt_nonneg x, neg_abs_le E, le_abs_self E]
        · linarith [hsqrt_le, neg_abs_le E, le_abs_self E]
      exact abs_le.mpr this
    have hxe : (x + |E|) * Real.exp (-x / 4) ≤ 4 + |E| := by
      have h1 := mul_exp_le_of_nonneg hxpos (by norm_num : (0 : ℝ) < 1 / 4)
      have h1' : x * Real.exp (-x / 4) ≤ 4 := by
        have heq : -(1 / 4 * x) = -x / 4 := by ring
        rw [heq] at h1; linarith
      have h2 : |E| * Real.exp (-x / 4) ≤ |E| :=
        mul_le_of_le_one_right (abs_nonneg E) (Real.exp_le_one_iff.mpr (by linarith))
      linarith
    have hexp_split : Real.exp (-x / 2) = Real.exp (-x / 4) * Real.exp (-x / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |Real.sqrt x - E| * |u x|
        ≤ (x + |E|) * (C₀ * Real.exp (-x / 2)) :=
          mul_le_mul hcoef (hu_tail x hx) (abs_nonneg _) (by positivity)
      _ = ((x + |E|) * Real.exp (-x / 4)) * (C₀ * Real.exp (-x / 4)) := by rw [hexp_split]; ring
      _ ≤ (4 + |E|) * (C₀ * Real.exp (-x / 4)) :=
          mul_le_mul_of_nonneg_right hxe (by positivity)
      _ = C₁ * Real.exp (-x / 4) := by ring
  have hint_d2 : IntegrableOn (iteratedDeriv 2 u) (Ioi R₀) := by
    refine (intOn_const_mul (integrableOn_exp_neg_quarter R₀) C₁).mono'
      hcd2u.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa [Real.norm_eq_abs] using hd2_tail x (le_of_lt hx)
  have hdu_lim : Tendsto (deriv u) atTop (𝓝 (deriv u R₀ + ∫ t in Ioi R₀, iteratedDeriv 2 u t)) := by
    have h1 := (intervalIntegral_tendsto_integral_Ioi R₀ hint_d2 tendsto_id).const_add (deriv u R₀)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop R₀] with x hx
    have hftc : ∫ t in R₀..x, iteratedDeriv 2 u t = deriv u x - deriv u R₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (deriv_hasDerivAt_of_contDiff2 hu.1 t).2) (hcd2u.intervalIntegrable _ _)
    dsimp only [id_eq]; linarith
  have hdu_zero : deriv u R₀ + ∫ t in Ioi R₀, iteratedDeriv 2 u t = 0 := by
    by_contra hne
    set L := deriv u R₀ + ∫ t in Ioi R₀, iteratedDeriv 2 u t
    have hL : 0 < |L| := abs_pos.mpr hne
    have hev : ∀ᶠ x in atTop, |deriv u x - L| < |L| / 2 :=
      Metric.tendsto_atTop.mp hdu_lim (|L| / 2) (by linarith) |>.elim fun N hN =>
        eventually_atTop.mpr ⟨N, fun x hx => by simpa [Real.dist_eq] using hN x hx⟩
    rcases eventually_atTop.mp hev with ⟨X₁, hX₁⟩
    let X := max R₀ X₁
    let T := 4 * C₀ / |L| + 1
    have hT_pos : 0 < T := by positivity
    have hftc : u (X + T) - u X = ∫ t in X..(X + T), deriv u t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (deriv_hasDerivAt_of_contDiff2 hu.1 t).1) (hcdu.intervalIntegrable _ _)).symm
    have hbd_u : |u (X + T) - u X| ≤ 2 * C₀ := by
      have h1 : |u (X + T)| ≤ C₀ := le_trans (hu_tail (X + T) (by linarith [le_max_left R₀ X₁]))
        (mul_le_of_le_one_right (le_of_lt hC₀_pos) (Real.exp_le_one_iff.mpr (by linarith [le_max_left R₀ X₁])))
      have h2 : |u X| ≤ C₀ := le_trans (hu_tail X (le_max_left R₀ X₁))
        (mul_le_of_le_one_right (le_of_lt hC₀_pos) (Real.exp_le_one_iff.mpr (by linarith [le_max_left R₀ X₁])))
      linarith [abs_sub (u (X + T)) (u X)]
    have hbig : (|L| / 2) * T ≤ |u (X + T) - u X| := by
      rw [hftc]
      rcases lt_or_gt_of_ne hne with hLneg | hLpos
      · have hle : ∀ t ∈ uIcc X (X + T), deriv u t ≤ -(|L| / 2) := by
          intro t ht
          rw [uIcc_of_le (by linarith)] at ht
          have h := hX₁ t (le_trans (le_max_right R₀ X₁) ht.1)
          rw [abs_lt] at h
          rw [abs_of_neg hLneg] at h ⊢
          linarith
        have hint_le : ∫ t in X..(X + T), deriv u t ≤ -((|L| / 2) * T) := by
          have hconst : ∫ _t in X..(X + T), (-(|L| / 2)) = -((|L| / 2) * T) := by
            simp; ring
          rw [← hconst]
          exact intervalIntegral.integral_mono_on (by linarith)
            (hcdu.intervalIntegrable _ _) intervalIntegrable_const
            (fun t ht => hle t (by rwa [uIcc_of_le (by linarith)]))
        linarith [neg_le_abs (∫ t in X..(X + T), deriv u t)]
      · have hge : ∀ t ∈ uIcc X (X + T), |L| / 2 ≤ deriv u t := by
          intro t ht
          rw [uIcc_of_le (by linarith)] at ht
          have h := hX₁ t (le_trans (le_max_right R₀ X₁) ht.1)
          rw [abs_lt] at h
          rw [abs_of_pos hLpos] at h ⊢
          linarith
        have hint_ge : (|L| / 2) * T ≤ ∫ t in X..(X + T), deriv u t := by
          have hconst : ∫ _t in X..(X + T), (|L| / 2) = (|L| / 2) * T := by
            simp; ring
          rw [← hconst]
          exact intervalIntegral.integral_mono_on (by linarith)
            intervalIntegrable_const (hcdu.intervalIntegrable _ _)
            (fun t ht => hge t (by rwa [uIcc_of_le (by linarith)]))
        exact le_trans hint_ge (le_abs_self _)
    have hgt : 2 * C₀ < (|L| / 2) * T := by
      dsimp only [T]
      have hsimp : (|L| / 2) * (4 * C₀ / |L| + 1) = 2 * C₀ + |L| / 2 := by
        field_simp [ne_of_gt hL]; ring
      linarith
    linarith
  have hdu_tendsto0 : Tendsto (deriv u) atTop (𝓝 0) := by rwa [hdu_zero] at hdu_lim
  have hdu_tail : ∀ x ≥ R₀, |deriv u x| ≤ 4 * C₁ * Real.exp (-x / 4) := by
    intro x hx
    have hftc : ∫ t in Ioi x, iteratedDeriv 2 u t = 0 - deriv u x :=
      ftc_Ioi (fun t _ => (deriv_hasDerivAt_of_contDiff2 hu.1 t).2) hcd2u.continuousOn
        (hint_d2.mono_set (Ioi_subset_Ioi hx)) hdu_tendsto0
    have heq : deriv u x = -∫ t in Ioi x, iteratedDeriv 2 u t := by linarith
    rw [heq, abs_neg]
    have hdom : |∫ t in Ioi x, iteratedDeriv 2 u t| ≤ ∫ t in Ioi x, C₁ * Real.exp (-t / 4) := by
      calc |∫ t in Ioi x, iteratedDeriv 2 u t|
          ≤ ∫ t in Ioi x, |iteratedDeriv 2 u t| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun t => iteratedDeriv 2 u t)
        _ ≤ ∫ t in Ioi x, C₁ * Real.exp (-t / 4) := by
            refine setIntegral_mono_on (hint_d2.mono_set (Ioi_subset_Ioi hx)).norm
              (intOn_const_mul (integrableOn_exp_neg_quarter x) C₁) measurableSet_Ioi ?_
            intro t ht
            exact hd2_tail t (le_trans hx (le_of_lt ht))
    have hexp_int : ∫ t in Ioi x, C₁ * Real.exp (-t / 4) = 4 * C₁ * Real.exp (-x / 4) := by
      have hF : ∀ t ≥ x, HasDerivAt (fun s => -(4 * C₁) * Real.exp (-s / 4)) (C₁ * Real.exp (-t / 4)) t := by
        intro t _
        have heq : (fun s : ℝ => Real.exp (-s / 4)) = fun s => Real.exp (-(1 / 4 : ℝ) * s) := by
          funext s; congr 1; ring
        have h1 : HasDerivAt (fun s => Real.exp (-s / 4)) (-(1 / 4) * Real.exp (-t / 4)) t := by
          rw [heq]
          exact (hasDerivAt_exp_mul (c := -(1 / 4 : ℝ)) (x := t)).congr_deriv (by
            rw [show -(1 / 4 : ℝ) * t = -t / 4 by ring])
        exact (h1.const_mul (-(4 * C₁))).congr_deriv (by ring)
      have hlim : Tendsto (fun s : ℝ => -(4 * C₁) * Real.exp (-s / 4)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => -s / 4) atTop atBot := by
          have : (fun s : ℝ => -s / 4) = fun s => (-1 / 4 : ℝ) * s := by funext s; ring
          rw [this]
          exact Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(4 * C₁))
      have hres := ftc_Ioi hF (by fun_prop) (intOn_const_mul (integrableOn_exp_neg_quarter x) C₁) hlim
      linarith
    linarith
  -- Step 5: Combine compact `[0, R₀]` and tail `[R₀, ∞)`.
  have hbd1 : ∃ M₁, ∀ x ∈ Icc (0 : ℝ) R₀, ‖u x * Real.exp (x / 4)‖ ≤ M₁ :=
    isCompact_Icc.exists_bound_of_continuousOn (by fun_prop)
  have hbd2 : ∃ M₂, ∀ x ∈ Icc (0 : ℝ) R₀, ‖deriv u x * Real.exp (x / 4)‖ ≤ M₂ :=
    isCompact_Icc.exists_bound_of_continuousOn (by fun_prop)
  rcases hbd1 with ⟨M₁, hM₁⟩
  rcases hbd2 with ⟨M₂, hM₂⟩
  refine ⟨max (max C₀ (4 * C₁)) (max M₁ (max M₂ 1)), by positivity, fun x hx => ?_⟩
  by_cases hxR : x ≤ R₀
  · have h1 := hM₁ x ⟨hx, hxR⟩
    have h2 := hM₂ x ⟨hx, hxR⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at h1 h2
    have hexp_inv : Real.exp (-x / 4) = (Real.exp (x / 4))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    constructor
    · rw [hexp_inv, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [hexp_inv, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact le_trans h2 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  · push Not at hxR
    have hexp_le : Real.exp (-x / 2) ≤ Real.exp (-x / 4) :=
      Real.exp_le_exp.mpr (by linarith)
    constructor
    · calc |u x| ≤ C₀ * Real.exp (-x / 2) := hu_tail x (le_of_lt hxR)
        _ ≤ C₀ * Real.exp (-x / 4) := mul_le_mul_of_nonneg_left hexp_le (le_of_lt hC₀_pos)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
            (le_of_lt (Real.exp_pos _))
    · exact le_trans (hdu_tail x (le_of_lt hxR))
        (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
          (le_of_lt (Real.exp_pos _)))

/-- Gronwall uniqueness for the 2nd-order linear ODE `w'' = (√|x| - E) w`. -/
lemma ode_unique_zero {w : ℝ → ℝ} {E : ℝ} (hC2 : ContDiff ℝ 2 w)
    (hode : ∀ x : ℝ, iteratedDeriv 2 w x = (Real.sqrt |x| - E) * w x)
    (h0 : w 0 = 0) (hd0 : deriv w 0 = 0) : ∀ x : ℝ, w x = 0 := by
  have hpos : ∀ {v : ℝ → ℝ}, ContDiff ℝ 2 v →
      (∀ x, iteratedDeriv 2 v x = (Real.sqrt |x| - E) * v x) →
      v 0 = 0 → deriv v 0 = 0 → ∀ x ≥ 0, v x = 0 := by
    intro v hvC2 hvode hv0 hvd0 x hx
    let M : ℝ := 1 + Real.sqrt x + |E|
    have hM_pos : 0 < M := by positivity
    let F : ℝ → ℝ := fun t => Real.exp (-(M * t)) * (v t ^ 2 + deriv v t ^ 2)
    have hF_deriv : ∀ t : ℝ, HasDerivAt F
        (Real.exp (-(M * t)) * (2 * v t * deriv v t * (1 + Real.sqrt |t| - E) -
          M * (v t ^ 2 + deriv v t ^ 2))) t := by
      intro t
      rcases deriv_hasDerivAt_of_contDiff2 hvC2 t with ⟨hd1, hd2⟩
      have he1 : HasDerivAt (fun s => Real.exp (-(M * s))) (-M * Real.exp (-(M * t))) t := by
        have heq : (fun s : ℝ => Real.exp (-(M * s))) = fun s => Real.exp ((-M) * s) := by
          funext s; congr 1; ring
        rw [heq]
        simpa [show (-M) * t = -(M * t) by ring] using hasDerivAt_exp_mul (c := -M) (x := t)
      have he2 : HasDerivAt (fun s => v s ^ 2 + deriv v s ^ 2)
          (2 * v t * deriv v t + 2 * deriv v t * iteratedDeriv 2 v t) t :=
        ((hasDerivAt_sq hd1).add (hasDerivAt_sq hd2)).congr_deriv (by ring)
      refine (he1.mul he2).congr_deriv ?_
      rw [hvode t]; ring
    have hanti : AntitoneOn F (Icc 0 x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
        (fun t _ => (hF_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hF_deriv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hF_deriv t).deriv]
      have habs : |1 + Real.sqrt |t| - E| ≤ M := by
        rw [abs_of_nonneg (le_of_lt ht.1)]
        have hsq : Real.sqrt t ≤ Real.sqrt x := Real.sqrt_le_sqrt (le_of_lt ht.2)
        exact abs_le.mpr ⟨by linarith [Real.sqrt_nonneg t, le_abs_self E, neg_abs_le E],
          by linarith [hsq, le_abs_self E, neg_abs_le E]⟩
      have h2ab : 2 * v t * deriv v t * (1 + Real.sqrt |t| - E) ≤ M * (v t ^ 2 + deriv v t ^ 2) := by
        have h1 : |2 * v t * deriv v t| ≤ v t ^ 2 + deriv v t ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v t + deriv v t), sq_nonneg (v t - deriv v t)]
        calc 2 * v t * deriv v t * (1 + Real.sqrt |t| - E)
            ≤ |2 * v t * deriv v t * (1 + Real.sqrt |t| - E)| := le_abs_self _
          _ = |2 * v t * deriv v t| * |1 + Real.sqrt |t| - E| := abs_mul _ _
          _ ≤ (v t ^ 2 + deriv v t ^ 2) * M := mul_le_mul h1 habs (abs_nonneg _) (by positivity)
          _ = M * (v t ^ 2 + deriv v t ^ 2) := mul_comm _ _
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
    have hFx : F x ≤ F 0 := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    have hF0 : F 0 = 0 := by simp [F, hv0, hvd0]
    have hnn : 0 ≤ Real.exp (-(M * x)) * (v x ^ 2 + deriv v x ^ 2) := by positivity
    have hzero : v x ^ 2 + deriv v x ^ 2 = 0 := by
      have : Real.exp (-(M * x)) * (v x ^ 2 + deriv v x ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt (Real.exp_pos _))
    nlinarith [sq_nonneg (v x), sq_nonneg (deriv v x)]
  intro x
  rcases le_or_gt 0 x with hx | hx
  · exact hpos hC2 hode h0 hd0 x hx
  · let v : ℝ → ℝ := fun t => w (-t)
    have hvC2 : ContDiff ℝ 2 v := hC2.comp contDiff_neg
    have hdv : deriv v = fun t => -deriv w (-t) := by
      funext t
      exact (hasDerivAt_neg_comp (deriv_hasDerivAt_of_contDiff2 hC2 (-t)).1).deriv
    have hvode : ∀ t, iteratedDeriv 2 v t = (Real.sqrt |t| - E) * v t := by
      intro t
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdv]
      have h1 := hasDerivAt_neg_fun (hasDerivAt_neg_comp (deriv_hasDerivAt_of_contDiff2 hC2 (-t)).2)
      have h2 : deriv (fun s => -deriv w (-s)) t = iteratedDeriv 2 w (-t) := by
        simpa only [neg_neg] using h1.deriv
      rw [h2, hode (-t), abs_neg]
    have hv0 : v 0 = 0 := by simp [v, h0]
    have hvd0 : deriv v 0 = 0 := by rw [hdv]; simp [hd0]
    simpa [v] using hpos hvC2 hvode hv0 hvd0 (-x) (by linarith)

/-- Every normalized eigenfunction is either even (`u'(0) = 0`) or odd (`u(0) = 0`). -/
lemma eigen_even_or_odd {u : ℝ → ℝ} {E : ℝ} (hu : IsNormEigen u E) :
    ((∀ x, u (-x) = u x) ∧ deriv u 0 = 0) ∨ ((∀ x, u (-x) = -u x) ∧ u 0 = 0) := by
  let v : ℝ → ℝ := fun x => u (-x)
  have hv : IsNormEigen v E := eigen_reflect hu
  have hdv : ∀ x, deriv v x = -deriv u (-x) := fun x =>
    (hasDerivAt_neg_comp (deriv_hasDerivAt_of_contDiff2 hu.1 (-x)).1).deriv
  let W : ℝ → ℝ := fun x => u x * deriv v x - deriv u x * v x
  have hW_deriv : ∀ x, HasDerivAt W 0 x := by
    intro x
    rcases deriv_hasDerivAt_of_contDiff2 hu.1 x with ⟨hu1, hu2⟩
    rcases deriv_hasDerivAt_of_contDiff2 hv.1 x with ⟨hv1, hv2⟩
    refine ((hu1.mul hv2).sub (hu2.mul hv1)).congr_deriv ?_
    have ho1 : iteratedDeriv 2 u x = (Real.sqrt |x| - E) * u x := by linarith [hu.2.1 x]
    have ho2 : iteratedDeriv 2 v x = (Real.sqrt |x| - E) * v x := by linarith [hv.2.1 x]
    rw [ho1, ho2]; ring
  have hW_const : ∀ x, W x = W 0 := fun x =>
    is_const_of_deriv_eq_zero (fun t => (hW_deriv t).differentiableAt)
      (fun t => (hW_deriv t).deriv) x 0
  rcases eigen_exp_decay_pos hu with ⟨Cu, hCu, hdu⟩
  rcases eigen_exp_decay_pos hv with ⟨Cv, hCv, hdv_bd⟩
  have hW_lim : Tendsto W atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => 2 * (Cu * Cv) * Real.exp (-x / 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rcases hdu x hx with ⟨h1, h2⟩
      rcases hdv_bd x hx with ⟨h3, h4⟩
      have hexp2 : Real.exp (-x / 4) * Real.exp (-x / 4) = Real.exp (-x / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [Real.norm_eq_abs]
      calc |u x * deriv v x - deriv u x * v x|
          ≤ |u x * deriv v x| + |deriv u x * v x| := abs_sub _ _
        _ = |u x| * |deriv v x| + |deriv u x| * |v x| := by rw [abs_mul, abs_mul]
        _ ≤ (Cu * Real.exp (-x / 4)) * (Cv * Real.exp (-x / 4)) +
            (Cu * Real.exp (-x / 4)) * (Cv * Real.exp (-x / 4)) :=
          add_le_add (mul_le_mul h1 h4 (abs_nonneg _) (by positivity))
            (mul_le_mul h2 h3 (abs_nonneg _) (by positivity))
        _ = 2 * (Cu * Cv) * Real.exp (-x / 2) := by rw [← hexp2]; ring
    · have h1 : Tendsto (fun x : ℝ => -x / 2) atTop atBot := by
        have : (fun x : ℝ => -x / 2) = fun x => (-1 / 2 : ℝ) * x := by funext x; ring
        rw [this]
        exact Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * (Cu * Cv))
  have hW0 : W 0 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (hW_const x).symm) hW_lim
  have hprod0 : u 0 * deriv u 0 = 0 := by
    have hW0' : W 0 = -2 * u 0 * deriv u 0 := by
      dsimp only [W, v]; rw [hdv 0]; simp; ring
    linarith
  rcases mul_eq_zero.mp hprod0 with hu0 | hdu0
  · right
    refine ⟨fun x => ?_, hu0⟩
    have hw0 := ode_unique_zero (E := E) (hu.1.add hv.1) (fun t => by
      change iteratedDeriv 2 (u + v) t = _
      rw [iteratedDeriv_add (hu.1.contDiffAt.of_le le_rfl) (hv.1.contDiffAt.of_le le_rfl)]
      linarith [hu.2.1 t, hv.2.1 t]) (by simp [v, hu0]) (by
      have := ((deriv_hasDerivAt_of_contDiff2 hu.1 0).1.add (deriv_hasDerivAt_of_contDiff2 hv.1 0).1).deriv
      rw [hdv 0] at this; simp at this; exact this) x
    dsimp only [v] at hw0; linarith
  · left
    refine ⟨fun x => ?_, hdu0⟩
    have hw0 := ode_unique_zero (E := E) (hu.1.sub hv.1) (fun t => by
      change iteratedDeriv 2 (u - v) t = _
      rw [iteratedDeriv_sub (hu.1.contDiffAt.of_le le_rfl) (hv.1.contDiffAt.of_le le_rfl)]
      linarith [hu.2.1 t, hv.2.1 t]) (by simp [v]) (by
      have := ((deriv_hasDerivAt_of_contDiff2 hu.1 0).1.sub (deriv_hasDerivAt_of_contDiff2 hv.1 0).1).deriv
      rw [hdv 0] at this; simp [hdu0] at this; exact this) x
    dsimp only [v] at hw0; linarith

/-- Half-line integral of an even integrable function is half the full-line integral. -/
lemma integral_Ioi_of_even {f : ℝ → ℝ} (hint : Integrable f) (heven : ∀ x, f (-x) = f x) :
    ∫ x in Ioi (0 : ℝ), f x = (∫ x, f x) / 2 := by
  have hsplit : ∫ x, f x = (∫ x in Iic (0 : ℝ), f x) + (∫ x in Ioi (0 : ℝ), f x) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn,
      Iic_union_Ioi, Measure.restrict_univ]
  have hneg : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    have h1 : ∫ x in Iic (0 : ℝ), f x = ∫ x in Iio (0 : ℝ), f x :=
      integral_Iic_eq_integral_Iio
    rw [h1]
    have h2 : ∫ x in Iio (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
      have hneg := integral_neg_eq_self (fun x => (Ioi (0 : ℝ)).indicator f x) volume
      rw [integral_indicator measurableSet_Ioi] at hneg
      have hind : (fun x => (Ioi (0 : ℝ)).indicator f (-x)) = (Iio (0 : ℝ)).indicator (fun x => f (-x)) := by
        funext x
        by_cases hx : x < 0
        · have hx' : 0 < -x := by linarith
          simp [Set.indicator_of_mem, hx, hx']
        · have hx' : ¬ (0 < -x) := by linarith
          simp [Set.indicator_of_notMem, hx, hx']
      rw [hind, integral_indicator measurableSet_Iio] at hneg
      rw [← hneg]
      exact setIntegral_congr_fun measurableSet_Iio fun x _ => (heven x).symm
    exact h2
  linarith

lemma eigen_half_norm {u : ℝ → ℝ} {E : ℝ} (hu : IsNormEigen u E) :
    ∫ x in Ioi (0 : ℝ), u x ^ 2 = 1 / 2 := by
  have heven : ∀ x, u (-x) ^ 2 = u x ^ 2 := by
    rcases eigen_even_or_odd hu with ⟨h, _⟩ | ⟨h, _⟩
    · intro x; rw [h x]
    · intro x; rw [h x, neg_sq]
  rw [integral_Ioi_of_even (eigen_integrable_sq hu) heven, hu.2.2]

/-- Distinct eigenfunctions are orthogonal on `ℝ`. -/
lemma eigen_orthog {φ ψ : ℝ → ℝ} {E₁ E₂ : ℝ}
    (hφ : IsNormEigen φ E₁) (hψ : IsNormEigen ψ E₂) (hne : E₁ ≠ E₂) :
    ∫ x, φ x * ψ x = 0 := by
  have hint : Integrable (fun x => φ x * ψ x) := by
    refine (int_div_const (int_add (eigen_integrable_sq hφ) (eigen_integrable_sq hψ)) 2).mono'
      (hφ.1.continuous.mul hψ.1.continuous).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (φ x + ψ x), sq_nonneg (φ x - ψ x)]
  let W : ℝ → ℝ := fun x => φ x * deriv ψ x - deriv φ x * ψ x
  have hW_deriv : ∀ x, HasDerivAt W ((E₁ - E₂) * (φ x * ψ x)) x := by
    intro x
    rcases deriv_hasDerivAt_of_contDiff2 hφ.1 x with ⟨h1, h2⟩
    rcases deriv_hasDerivAt_of_contDiff2 hψ.1 x with ⟨h3, h4⟩
    refine ((h1.mul h4).sub (h2.mul h3)).congr_deriv ?_
    have ho1 : iteratedDeriv 2 φ x = (Real.sqrt |x| - E₁) * φ x := by linarith [hφ.2.1 x]
    have ho2 : iteratedDeriv 2 ψ x = (Real.sqrt |x| - E₂) * ψ x := by linarith [hψ.2.1 x]
    rw [ho1, ho2]; ring
  have hW_pos : Tendsto W atTop (𝓝 0) := by
    rcases eigen_exp_decay_pos hφ with ⟨C₁, hC₁, hd1⟩
    rcases eigen_exp_decay_pos hψ with ⟨C₂, hC₂, hd2⟩
    refine squeeze_zero_norm' (a := fun x => 2 * (C₁ * C₂) * Real.exp (-x / 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rcases hd1 x hx with ⟨a1, a2⟩
      rcases hd2 x hx with ⟨b1, b2⟩
      have hexp2 : Real.exp (-x / 4) * Real.exp (-x / 4) = Real.exp (-x / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [Real.norm_eq_abs]
      calc |φ x * deriv ψ x - deriv φ x * ψ x|
          ≤ |φ x| * |deriv ψ x| + |deriv φ x| * |ψ x| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ (C₁ * Real.exp (-x / 4)) * (C₂ * Real.exp (-x / 4)) +
            (C₁ * Real.exp (-x / 4)) * (C₂ * Real.exp (-x / 4)) :=
          add_le_add (mul_le_mul a1 b2 (abs_nonneg _) (by positivity))
            (mul_le_mul a2 b1 (abs_nonneg _) (by positivity))
        _ = 2 * (C₁ * C₂) * Real.exp (-x / 2) := by rw [← hexp2]; ring
    · have h1 : Tendsto (fun x : ℝ => -x / 2) atTop atBot := by
        have : (fun x : ℝ => -x / 2) = fun x => (-1 / 2 : ℝ) * x := by funext x; ring
        rw [this]
        exact Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * (C₁ * C₂))
  have hW_neg : Tendsto (fun R : ℝ => W (-R)) atTop (𝓝 0) := by
    rcases eigen_exp_decay_pos (eigen_reflect hφ) with ⟨C₁, hC₁, hd1⟩
    rcases eigen_exp_decay_pos (eigen_reflect hψ) with ⟨C₂, hC₂, hd2⟩
    have hdφ : ∀ R, deriv (fun t => φ (-t)) R = -deriv φ (-R) := fun R =>
      (hasDerivAt_neg_comp (deriv_hasDerivAt_of_contDiff2 hφ.1 (-R)).1).deriv
    have hdψ : ∀ R, deriv (fun t => ψ (-t)) R = -deriv ψ (-R) := fun R =>
      (hasDerivAt_neg_comp (deriv_hasDerivAt_of_contDiff2 hψ.1 (-R)).1).deriv
    refine squeeze_zero_norm' (a := fun R => 2 * (C₁ * C₂) * Real.exp (-R / 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      rcases hd1 R hR with ⟨a1, a2⟩
      rcases hd2 R hR with ⟨b1, b2⟩
      rw [hdφ R, abs_neg] at a2
      rw [hdψ R, abs_neg] at b2
      have hexp2 : Real.exp (-R / 4) * Real.exp (-R / 4) = Real.exp (-R / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [Real.norm_eq_abs]
      calc |φ (-R) * deriv ψ (-R) - deriv φ (-R) * ψ (-R)|
          ≤ |φ (-R)| * |deriv ψ (-R)| + |deriv φ (-R)| * |ψ (-R)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ (C₁ * Real.exp (-R / 4)) * (C₂ * Real.exp (-R / 4)) +
            (C₁ * Real.exp (-R / 4)) * (C₂ * Real.exp (-R / 4)) :=
          add_le_add (mul_le_mul a1 b2 (abs_nonneg _) (by positivity))
            (mul_le_mul a2 b1 (abs_nonneg _) (by positivity))
        _ = 2 * (C₁ * C₂) * Real.exp (-R / 2) := by rw [← hexp2]; ring
    · have h1 : Tendsto (fun x : ℝ => -x / 2) atTop atBot := by
        have : (fun x : ℝ => -x / 2) = fun x => (-1 / 2 : ℝ) * x := by funext x; ring
        rw [this]
        exact Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * (C₁ * C₂))
  have hlim1 : Tendsto (fun R : ℝ => ∫ x in (-R)..R, (E₁ - E₂) * (φ x * ψ x)) atTop
      (𝓝 ((E₁ - E₂) * ∫ x, φ x * ψ x)) := by
    have h := intervalIntegral_tendsto_integral (hint.const_mul (E₁ - E₂)) tendsto_neg_atTop_atBot tendsto_id
    simpa [integral_const_mul] using h
  have hlim2 : Tendsto (fun R : ℝ => ∫ x in (-R)..R, (E₁ - E₂) * (φ x * ψ x)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun R : ℝ => W R - W (-R)) atTop (𝓝 (0 - 0)) := hW_pos.sub hW_neg
    rw [sub_self] at hsub
    refine hsub.congr fun R => ?_
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hW_deriv x)
      ((continuous_const.mul (hφ.1.continuous.mul hψ.1.continuous)).intervalIntegrable _ _)
  have hmul0 : (E₁ - E₂) * ∫ x, φ x * ψ x = 0 := tendsto_nhds_unique hlim1 hlim2
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne)

/-! ## Section 3: Exact Integrability, Energy, Virial, Pohozaev, Moment & Wronskian Identities -/

/-- Master integrability & tail-vanishing bundle on `Ioi 0` for any normalized eigenfunction. -/
lemma eigen_integrable_bundle {u : ℝ → ℝ} {E : ℝ} (hu : IsNormEigen u E) :
    IntegrableOn (fun x => u x ^ 2) (Ioi (0 : ℝ)) ∧
    IntegrableOn (fun x => deriv u x ^ 2) (Ioi (0 : ℝ)) ∧
    IntegrableOn (fun x => Real.sqrt x * u x ^ 2) (Ioi (0 : ℝ)) ∧
    IntegrableOn (fun x => x * u x ^ 2) (Ioi (0 : ℝ)) ∧
    IntegrableOn (fun x => x * Real.sqrt x * u x ^ 2) (Ioi (0 : ℝ)) ∧
    IntegrableOn (fun x => x * deriv u x ^ 2) (Ioi (0 : ℝ)) ∧
    IntegrableOn (fun x => u x ^ 2 / Real.sqrt x) (Ioi (0 : ℝ)) ∧
    Tendsto (fun x => u x * deriv u x) atTop (𝓝 0) ∧
    Tendsto (fun x => x * deriv u x ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun x => x * Real.sqrt x * u x ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun x => x * u x ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun x => x * u x * deriv u x) atTop (𝓝 0) ∧
    Tendsto (fun x => deriv u x ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun x => Real.sqrt x * u x ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun x => u x ^ 2) atTop (𝓝 0) := by
  rcases continuous_derivs_of_contDiff2 hu.1 with ⟨hcu, hcdu, _⟩
  rcases eigen_exp_decay_pos hu with ⟨C, hC, hdec⟩
  have hexp_half : ∀ x ≥ (0 : ℝ), u x ^ 2 ≤ C ^ 2 * Real.exp (-x / 2) ∧
      deriv u x ^ 2 ≤ C ^ 2 * Real.exp (-x / 2) := by
    intro x hx
    rcases hdec x hx with ⟨h1, h2⟩
    have hexp2 : Real.exp (-x / 4) ^ 2 = Real.exp (-x / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    constructor
    · calc u x ^ 2 = |u x| ^ 2 := (sq_abs _).symm
        _ ≤ (C * Real.exp (-x / 4)) ^ 2 := by nlinarith [abs_nonneg (u x)]
        _ = C ^ 2 * Real.exp (-x / 2) := by rw [mul_pow, hexp2]
    · calc deriv u x ^ 2 = |deriv u x| ^ 2 := (sq_abs _).symm
        _ ≤ (C * Real.exp (-x / 4)) ^ 2 := by nlinarith [abs_nonneg (deriv u x)]
        _ = C ^ 2 * Real.exp (-x / 2) := by rw [mul_pow, hexp2]
  have hpoly_exp : ∀ x ≥ (0 : ℝ), (x ^ 2 + x + 1) * Real.exp (-x / 2) ≤ 69 * Real.exp (-x / 4) := by
    intro x hx
    have h1 := sq_exp_le_of_nonneg hx
    have h2 : x * Real.exp (-x / 4) ≤ 4 := by
      have := mul_exp_le_of_nonneg hx (by norm_num : (0 : ℝ) < 1 / 4)
      have heq : -(1 / 4 * x) = -x / 4 := by ring
      rw [heq] at this; linarith
    have h3 : Real.exp (-x / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp2 : Real.exp (-x / 2) = Real.exp (-x / 4) * Real.exp (-x / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp2]
    nlinarith [Real.exp_pos (-x / 4)]
  have hsqrt_le : ∀ x ≥ (0 : ℝ), Real.sqrt x ≤ x + 1 := by
    intro x hx
    by_cases h1 : x ≤ 1
    · calc Real.sqrt x ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
        _ = 1 := Real.sqrt_one
        _ ≤ x + 1 := by linarith
    · push Not at h1
      calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_sq hx
        _ ≤ x + 1 := by linarith
  have hlim_exp4 : Tendsto (fun x : ℝ => Real.exp (-x / 4)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -x / 4) atTop atBot := by
      have : (fun x : ℝ => -x / 4) = fun x => (-1 / 4 : ℝ) * x := by funext x; ring
      rw [this]
      exact Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    exact Real.tendsto_exp_atBot.comp h1
  have hint_dom : ∀ {f : ℝ → ℝ}, Continuous f →
      (∀ x ≥ (0 : ℝ), |f x| ≤ 69 * C ^ 2 * Real.exp (-x / 4)) →
      IntegrableOn f (Ioi (0 : ℝ)) := by
    intro f hcf hbd
    refine ((integrableOn_exp_neg_quarter 0).const_mul (69 * C ^ 2)).mono'
      hcf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa [Real.norm_eq_abs] using hbd x (le_of_lt hx)
  have htend_dom : ∀ {f : ℝ → ℝ},
      (∀ x ≥ (0 : ℝ), |f x| ≤ 69 * C ^ 2 * Real.exp (-x / 4)) →
      Tendsto f atTop (𝓝 0) := by
    intro f hbd
    refine squeeze_zero_norm' (a := fun x => 69 * C ^ 2 * Real.exp (-x / 4)) ?_
      (by simpa using hlim_exp4.const_mul (69 * C ^ 2))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa [Real.norm_eq_abs] using hbd x hx
  have hbd_u2 : ∀ x ≥ (0 : ℝ), |u x ^ 2| ≤ 69 * C ^ 2 * Real.exp (-x / 4) := fun x hx => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have := (hexp_half x hx).1
    have := hpoly_exp x hx
    nlinarith [Real.exp_pos (-x / 2), sq_nonneg x]
  have hbd_du2 : ∀ x ≥ (0 : ℝ), |deriv u x ^ 2| ≤ 69 * C ^ 2 * Real.exp (-x / 4) := fun x hx => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have := (hexp_half x hx).2
    have := hpoly_exp x hx
    nlinarith [Real.exp_pos (-x / 2), sq_nonneg x]
  have hbd_sq_u2 : ∀ x ≥ (0 : ℝ), |Real.sqrt x * u x ^ 2| ≤ 69 * C ^ 2 * Real.exp (-x / 4) := fun x hx => by
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
    have h1 := (hexp_half x hx).1
    have h2 := hsqrt_le x hx
    have h3 := hpoly_exp x hx
    have h4 : Real.sqrt x * (C ^ 2 * Real.exp (-x / 2)) ≤ C ^ 2 * ((x ^ 2 + x + 1) * Real.exp (-x / 2)) := by
      have : Real.sqrt x ≤ x ^ 2 + x + 1 := by nlinarith [sq_nonneg x]
      nlinarith [Real.exp_pos (-x / 2), sq_nonneg C]
    have h5 : Real.sqrt x * u x ^ 2 ≤ Real.sqrt x * (C ^ 2 * Real.exp (-x / 2)) :=
      mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg C]
  have hbd_x_u2 : ∀ x ≥ (0 : ℝ), |x * u x ^ 2| ≤ 69 * C ^ 2 * Real.exp (-x / 4) := fun x hx => by
    rw [abs_of_nonneg (mul_nonneg hx (sq_nonneg _))]
    have h1 := (hexp_half x hx).1
    have h3 := hpoly_exp x hx
    have h4 : x * (C ^ 2 * Real.exp (-x / 2)) ≤ C ^ 2 * ((x ^ 2 + x + 1) * Real.exp (-x / 2)) := by
      nlinarith [Real.exp_pos (-x / 2), sq_nonneg x, sq_nonneg C]
    have h5 : x * u x ^ 2 ≤ x * (C ^ 2 * Real.exp (-x / 2)) := mul_le_mul_of_nonneg_left h1 hx
    nlinarith [sq_nonneg C]
  have hbd_xsq_u2 : ∀ x ≥ (0 : ℝ), |x * Real.sqrt x * u x ^ 2| ≤ 69 * C ^ 2 * Real.exp (-x / 4) := fun x hx => by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hx (Real.sqrt_nonneg _)) (sq_nonneg _))]
    have h1 := (hexp_half x hx).1
    have h2 := hsqrt_le x hx
    have h3 := hpoly_exp x hx
    have hxsq_le : x * Real.sqrt x ≤ x ^ 2 + x + 1 := by nlinarith
    have h4 : x * Real.sqrt x * (C ^ 2 * Real.exp (-x / 2)) ≤
        C ^ 2 * ((x ^ 2 + x + 1) * Real.exp (-x / 2)) := by
      nlinarith [Real.exp_pos (-x / 2), sq_nonneg C]
    have h5 : x * Real.sqrt x * u x ^ 2 ≤ x * Real.sqrt x * (C ^ 2 * Real.exp (-x / 2)) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hx (Real.sqrt_nonneg _))
    nlinarith [sq_nonneg C]
  have hbd_x_du2 : ∀ x ≥ (0 : ℝ), |x * deriv u x ^ 2| ≤ 69 * C ^ 2 * Real.exp (-x / 4) := fun x hx => by
    rw [abs_of_nonneg (mul_nonneg hx (sq_nonneg _))]
    have h1 := (hexp_half x hx).2
    have h3 := hpoly_exp x hx
    have h4 : x * (C ^ 2 * Real.exp (-x / 2)) ≤ C ^ 2 * ((x ^ 2 + x + 1) * Real.exp (-x / 2)) := by
      nlinarith [Real.exp_pos (-x / 2), sq_nonneg x, sq_nonneg C]
    have h5 : x * deriv u x ^ 2 ≤ x * (C ^ 2 * Real.exp (-x / 2)) := mul_le_mul_of_nonneg_left h1 hx
    nlinarith [sq_nonneg C]
  have hbd_udu : ∀ x ≥ (0 : ℝ), |u x * deriv u x| ≤ 69 * C ^ 2 * Real.exp (-x / 4) := fun x hx => by
    have h1 : |u x * deriv u x| ≤ (u x ^ 2 + deriv u x ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u x + deriv u x), sq_nonneg (u x - deriv u x)]
    linarith [hbd_u2 x hx, hbd_du2 x hx, abs_of_nonneg (sq_nonneg (u x)), abs_of_nonneg (sq_nonneg (deriv u x))]
  have hbd_xudu : ∀ x ≥ (0 : ℝ), |x * u x * deriv u x| ≤ 69 * C ^ 2 * Real.exp (-x / 4) := fun x hx => by
    have h1 : |x * u x * deriv u x| ≤ (x * u x ^ 2 + x * deriv u x ^ 2) / 2 := by
      rw [abs_le]; constructor <;>
        nlinarith [mul_nonneg hx (sq_nonneg (u x + deriv u x)), mul_nonneg hx (sq_nonneg (u x - deriv u x))]
    linarith [hbd_x_u2 x hx, hbd_x_du2 x hx,
      abs_of_nonneg (mul_nonneg hx (sq_nonneg (u x))), abs_of_nonneg (mul_nonneg hx (sq_nonneg (deriv u x)))]
  have hint_div_sqrt : IntegrableOn (fun x => u x ^ 2 / Real.sqrt x) (Ioi (0 : ℝ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    refine IntegrableOn.union ?_ ?_
    · refine (intOn_const_mul integrableOn_inv_sqrt_Ioc (C ^ 2)).mono'
        ((hcu.pow 2).measurable.div Real.continuous_sqrt.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have h1 := (hexp_half x (le_of_lt hx.1)).1
      have h2 : u x ^ 2 ≤ C ^ 2 := le_trans h1
        (mul_le_of_le_one_right (sq_nonneg C) (Real.exp_le_one_iff.mpr (by linarith [hx.1])))
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)),
        mul_one_div]
      exact div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg x)
    · refine (intOn_const_mul (integrableOn_exp_neg_half 1) (C ^ 2)).mono'
        ((hcu.pow 2).measurable.div Real.continuous_sqrt.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : (1 : ℝ) < x := hx
      have h1 := (hexp_half x (by linarith)).1
      have hsq1 : (1 : ℝ) ≤ Real.sqrt x := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_of_lt hx1)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))]
      exact le_trans (div_le_self (sq_nonneg _) hsq1) h1
  refine ⟨hint_dom (by fun_prop) hbd_u2, hint_dom (by fun_prop) hbd_du2,
    hint_dom (by fun_prop) hbd_sq_u2, hint_dom (by fun_prop) hbd_x_u2,
    hint_dom (by fun_prop) hbd_xsq_u2, hint_dom (by fun_prop) hbd_x_du2,
    hint_div_sqrt, htend_dom hbd_udu, htend_dom hbd_x_du2, htend_dom hbd_xsq_u2,
    htend_dom hbd_x_u2, htend_dom hbd_xudu, htend_dom hbd_du2, htend_dom hbd_sq_u2,
    htend_dom hbd_u2⟩

/-- Exact Energy and Virial identities: `E > 0`, `∫ (u')² = E/10`, `∫ √x u² = 2E/5`. -/
lemma eigen_energy_virial {u : ℝ → ℝ} {E : ℝ} (hu : IsNormEigen u E) :
    0 < E ∧
    ∫ x in Ioi (0 : ℝ), deriv u x ^ 2 = E / 10 ∧
    ∫ x in Ioi (0 : ℝ), Real.sqrt x * u x ^ 2 = 2 * E / 5 := by
  rcases eigen_integrable_bundle hu with
    ⟨hu2, hdu2, hsqu2, _, _, _, _, hlim_udu, hlim_xdu2, hlim_xsqu2, hlim_xu2, _, _, _, _⟩
  rcases continuous_derivs_of_contDiff2 hu.1 with ⟨hcu, hcdu, _⟩
  have hhalf := eigen_half_norm hu
  have hprod0 : u 0 * deriv u 0 = 0 := by
    rcases eigen_even_or_odd hu with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  -- 1. Energy identity: `K + P = E / 2`.
  have henergy : (∫ x in Ioi (0 : ℝ), deriv u x ^ 2) +
      (∫ x in Ioi (0 : ℝ), Real.sqrt x * u x ^ 2) = E / 2 := by
    have hftc := ftc_Ioi_zero (F := fun x => u x * deriv u x)
      (f := fun x => deriv u x ^ 2 + (Real.sqrt x - E) * u x ^ 2) (L₀ := 0) (L_inf := 0)
      (fun x hx => by
        rcases deriv_hasDerivAt_of_contDiff2 hu.1 x with ⟨h1, h2⟩
        refine (h1.mul h2).congr_deriv ?_
        have hode : iteratedDeriv 2 u x = (Real.sqrt x - E) * u x := by
          have := hu.2.1 x; rw [abs_of_pos hx] at this; linarith
        rw [hode]; ring)
      (by fun_prop)
      ((intOn_add hdu2 (intOn_sub hsqu2 (intOn_const_mul hu2 E))).congr_fun (fun x _ => by ring) measurableSet_Ioi)
      (by
        have hc : Continuous (fun x => u x * deriv u x) := by fun_prop
        simpa [hprod0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
      hlim_udu
    have hsplit : ∫ x in Ioi (0 : ℝ), (deriv u x ^ 2 + (Real.sqrt x - E) * u x ^ 2) =
        (∫ x in Ioi (0 : ℝ), deriv u x ^ 2) + (∫ x in Ioi (0 : ℝ), Real.sqrt x * u x ^ 2) -
          E * (∫ x in Ioi (0 : ℝ), u x ^ 2) := by
      have heq : (fun x => deriv u x ^ 2 + (Real.sqrt x - E) * u x ^ 2) =
          fun x => (deriv u x ^ 2 + Real.sqrt x * u x ^ 2) - E * u x ^ 2 := by
        funext x; ring
      rw [heq, integral_sub (intOn_add hdu2 hsqu2) (intOn_const_mul hu2 E), integral_add hdu2 hsqu2,
        integral_const_mul]
    rw [hsplit, hhalf] at hftc
    linarith
  -- 2. Virial identity: `(1/2) K - (3/4) P + E / 4 = 0`.
  have hvirial : (1 / 2 : ℝ) * (∫ x in Ioi (0 : ℝ), deriv u x ^ 2) -
      (3 / 4 : ℝ) * (∫ x in Ioi (0 : ℝ), Real.sqrt x * u x ^ 2) + E / 4 = 0 := by
    let F : ℝ → ℝ := fun x => (1 / 2) * (x * deriv u x ^ 2) - (1 / 2) * (x * Real.sqrt x * u x ^ 2) +
      (E / 2) * (x * u x ^ 2)
    have hF_deriv : ∀ x > (0 : ℝ), HasDerivAt F
        ((1 / 2) * deriv u x ^ 2 - (3 / 4) * (Real.sqrt x * u x ^ 2) + (E / 2) * u x ^ 2) x := by
      intro x hx
      rcases deriv_hasDerivAt_of_contDiff2 hu.1 x with ⟨h1, h2⟩
      have hsqx : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
        Real.hasDerivAt_sqrt (ne_of_gt hx)
      have hxsq : HasDerivAt (fun t => t * Real.sqrt t) ((3 / 2) * Real.sqrt x) x := by
        refine ((hasDerivAt_id x).mul hsqx).congr_deriv ?_
        dsimp only [id_eq]
        have hpos : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
        have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
        field_simp [hpos]; linarith
      have ht1 := ((hasDerivAt_id x).mul (hasDerivAt_sq h2)).const_mul (1 / 2 : ℝ)
      have ht2 := (hxsq.mul (hasDerivAt_sq h1)).const_mul (1 / 2 : ℝ)
      have ht3 := ((hasDerivAt_id x).mul (hasDerivAt_sq h1)).const_mul (E / 2)
      refine ((ht1.sub ht2).add ht3).congr_deriv ?_
      have hode : iteratedDeriv 2 u x = (Real.sqrt x - E) * u x := by
        have := hu.2.1 x; rw [abs_of_pos hx] at this; linarith
      dsimp only [id_eq]
      rw [hode]; ring
    have hF_lim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have hcF : Continuous F := by fun_prop
      have hF0 : F 0 = 0 := by simp [F]
      simpa [hF0] using (hcF.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hF_lim_inf : Tendsto F atTop (𝓝 0) := by
      have := ((hlim_xdu2.const_mul (1 / 2 : ℝ)).sub (hlim_xsqu2.const_mul (1 / 2 : ℝ))).add
        (hlim_xu2.const_mul (E / 2))
      simpa [F] using this
    have hintF : IntegrableOn (fun x => (1 / 2) * deriv u x ^ 2 -
        (3 / 4) * (Real.sqrt x * u x ^ 2) + (E / 2) * u x ^ 2) (Ioi (0 : ℝ)) :=
      intOn_add (intOn_sub (intOn_const_mul hdu2 (1 / 2)) (intOn_const_mul hsqu2 (3 / 4)))
        (intOn_const_mul hu2 (E / 2))
    have hftc := ftc_Ioi_zero hF_deriv (by fun_prop) hintF hF_lim0 hF_lim_inf
    rw [integral_add (intOn_sub (intOn_const_mul hdu2 (1 / 2)) (intOn_const_mul hsqu2 (3 / 4)))
        (intOn_const_mul hu2 (E / 2)),
      integral_sub (intOn_const_mul hdu2 (1 / 2)) (intOn_const_mul hsqu2 (3 / 4)),
      integral_const_mul, integral_const_mul, integral_const_mul, hhalf] at hftc
    linarith
  have hE_pos : 0 < E := by
    have hP_pos : 0 < ∫ x in Ioi (0 : ℝ), Real.sqrt x * u x ^ 2 := by
      by_contra hle
      push Not at hle
      have hP0 : ∫ x in Ioi (0 : ℝ), Real.sqrt x * u x ^ 2 = 0 :=
        le_antisymm hle (setIntegral_nonneg measurableSet_Ioi fun x _ =>
          mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun x => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) hsqu2).mp hP0
      have hzero : ∀ x > (0 : ℝ), u x = 0 := by
        intro x hx
        by_contra hne
        have hpos : 0 < Real.sqrt x * u x ^ 2 := mul_pos (Real.sqrt_pos.mpr hx) (sq_pos_of_ne_zero hne)
        have hcont : Continuous (fun t => Real.sqrt t * u t ^ 2) := by fun_prop
        rcases Metric.continuousAt_iff.mp hcont.continuousAt (Real.sqrt x * u x ^ 2 / 2) (by linarith) with
          ⟨δ, hδ, hball⟩
        let a := max (x / 2) (x - δ / 2)
        let b := x + δ / 2
        have hab : a < b := by
          dsimp only [a, b]
          exact max_lt (by linarith) (by linarith)
        have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun t ht =>
          lt_of_le_of_lt (le_trans (by linarith) (le_max_left (x / 2) (x - δ / 2))) ht.1
        have hmem : ∀ t ∈ Ioo a b, Real.sqrt t * u t ^ 2 ≠ 0 := by
          intro t ht
          have hdist : dist t x < δ := by
            dsimp only [a, b] at ht
            rw [Real.dist_eq, abs_lt]
            constructor
            · linarith [le_max_right (x / 2) (x - δ / 2), ht.1]
            · linarith [ht.2]
          have := hball hdist
          rw [Real.dist_eq, abs_lt] at this
          linarith
        have hmeas_pos : 0 < volume (Ioo a b) := by simp [Real.volume_Ioo, hab]
        have hmeas_zero : volume (Ioo a b) = 0 := by
          have hmeas_set : MeasurableSet {t : ℝ | Real.sqrt t * u t ^ 2 ≠ 0} :=
            (isOpen_ne.preimage hcont).measurableSet
          have hle_meas : volume (Ioo a b) ≤ volume.restrict (Ioi (0 : ℝ)) {t | Real.sqrt t * u t ^ 2 ≠ 0} := by
            rw [Measure.restrict_apply hmeas_set]
            exact measure_mono fun t ht => ⟨hmem t ht, hsub ht⟩
          have h0 : volume.restrict (Ioi (0 : ℝ)) {t | Real.sqrt t * u t ^ 2 ≠ 0} = 0 := hae
          exact le_antisymm (h0 ▸ hle_meas) bot_le
        exact ne_of_gt hmeas_pos hmeas_zero
      have h0 : ∫ x in Ioi (0 : ℝ), u x ^ 2 = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [hzero x hx]
      linarith [hhalf]
    have hK_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), deriv u x ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _
    linarith
  exact ⟨hE_pos, by linarith, by linarith⟩

/-- Exact Pohozaev boundary identity and Cauchy–Schwarz lower bound on `∫ u² / √x`. -/
lemma eigen_pohozaev {u : ℝ → ℝ} {E : ℝ} (hu : IsNormEigen u E) :
    deriv u 0 ^ 2 + E * u 0 ^ 2 = (1 / 2) * ∫ x in Ioi (0 : ℝ), u x ^ 2 / Real.sqrt x ∧
    5 / (8 * E) ≤ ∫ x in Ioi (0 : ℝ), u x ^ 2 / Real.sqrt x := by
  rcases eigen_integrable_bundle hu with
    ⟨hu2, _, hsqu2, _, _, _, hdiv, _, _, _, _, _, hlim_du2, hlim_squ2, hlim_u2⟩
  rcases continuous_derivs_of_contDiff2 hu.1 with ⟨hcu, hcdu, _⟩
  rcases eigen_energy_virial hu with ⟨hE_pos, _, hP⟩
  have hhalf := eigen_half_norm hu
  -- Pohozaev: `d/dx [u'^2 - (√x - E) u^2] = - u^2 / (2 √x)`.
  let F : ℝ → ℝ := fun x => deriv u x ^ 2 - Real.sqrt x * u x ^ 2 + E * u x ^ 2
  have hF_deriv : ∀ x > (0 : ℝ), HasDerivAt F (-(1 / 2) * (u x ^ 2 / Real.sqrt x)) x := by
    intro x hx
    rcases deriv_hasDerivAt_of_contDiff2 hu.1 x with ⟨h1, h2⟩
    have hsqx : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt (ne_of_gt hx)
    have ht1 := hasDerivAt_sq h2
    have ht2 := hsqx.mul (hasDerivAt_sq h1)
    have ht3 := (hasDerivAt_sq h1).const_mul E
    refine ((ht1.sub ht2).add ht3).congr_deriv ?_
    have hode : iteratedDeriv 2 u x = (Real.sqrt x - E) * u x := by
      have := hu.2.1 x; rw [abs_of_pos hx] at this; linarith
    rw [hode]; ring
  have hF_lim0 : Tendsto F (𝓝[>] 0) (𝓝 (deriv u 0 ^ 2 + E * u 0 ^ 2)) := by
    have hcF : Continuous F := by fun_prop
    have hF0 : F 0 = deriv u 0 ^ 2 + E * u 0 ^ 2 := by simp [F]
    simpa [hF0] using (hcF.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hF_lim_inf : Tendsto F atTop (𝓝 0) := by
    have := (hlim_du2.sub hlim_squ2).add (hlim_u2.const_mul E)
    simpa [F] using this
  have hcont_f : ContinuousOn (fun x => -(1 / 2) * (u x ^ 2 / Real.sqrt x)) (Ioi 0) := by
    intro x hx
    exact (continuousAt_const.mul ((hcu.pow 2).continuousAt.div Real.continuous_sqrt.continuousAt
      (ne_of_gt (Real.sqrt_pos.mpr hx)))).continuousWithinAt
  have hftc := ftc_Ioi_zero hF_deriv hcont_f (intOn_const_mul hdiv (-(1 / 2))) hF_lim0 hF_lim_inf
  rw [integral_const_mul] at hftc
  have hpoh : deriv u 0 ^ 2 + E * u 0 ^ 2 = (1 / 2) * ∫ x in Ioi (0 : ℝ), u x ^ 2 / Real.sqrt x := by
    linarith
  -- Cauchy–Schwarz: `(∫ u^2)^2 ≤ (∫ √x u^2) * (∫ u^2 / √x)`.
  have hcs := integral_mul_sq_le_Ioi
    (f := fun x => Real.sqrt (Real.sqrt x) * u x)
    (g := fun x => u x / Real.sqrt (Real.sqrt x))
    (hsqu2.congr_fun (fun x hx => by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]) measurableSet_Ioi)
    (hdiv.congr_fun (fun x hx => by
      rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]) measurableSet_Ioi)
    (hu2.congr_fun (fun x hx => by
      have hne : Real.sqrt (Real.sqrt x) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx))
      field_simp [hne]) measurableSet_Ioi)
  have h1 : ∫ x in Ioi (0 : ℝ), Real.sqrt (Real.sqrt x) * u x * (u x / Real.sqrt (Real.sqrt x)) = 1 / 2 := by
    rw [← hhalf]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hne : Real.sqrt (Real.sqrt x) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx))
    field_simp [hne]
  have h2 : ∫ x in Ioi (0 : ℝ), (Real.sqrt (Real.sqrt x) * u x) ^ 2 = 2 * E / 5 := by
    rw [← hP]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]
  have h3 : ∫ x in Ioi (0 : ℝ), (u x / Real.sqrt (Real.sqrt x)) ^ 2 =
      ∫ x in Ioi (0 : ℝ), u x ^ 2 / Real.sqrt x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]
  rw [h1, h2, h3] at hcs
  have hJ : 5 / (8 * E) ≤ ∫ x in Ioi (0 : ℝ), u x ^ 2 / Real.sqrt x := by
    rw [div_le_iff₀ (by positivity : 0 < 8 * E)]
    linarith
  exact ⟨hpoh, hJ⟩

/-- Exact moment bounds for any ODD normalized eigenfunction (`ψ 0 = 0`). -/
lemma odd_eigen_moments {ψ : ℝ → ℝ} {E₂ : ℝ} (hψ : IsNormEigen ψ E₂) (h0 : ψ 0 = 0) :
    (8 / 25) * E₂ ^ 2 ≤ ∫ x in Ioi (0 : ℝ), x * ψ x ^ 2 ∧
    ∫ x in Ioi (0 : ℝ), x * ψ x ^ 2 ≤ (2 / 5) * E₂ ^ 2 ∧
    ∫ x in Ioi (0 : ℝ), x * Real.sqrt x * ψ x ^ 2 ≤ (2 / 5) * E₂ ^ 3 := by
  rcases eigen_integrable_bundle hψ with
    ⟨hψ2, _, hsqψ2, hxψ2, hxsqψ2, hxdψ2, _, _, _, _, _, hlim_xψdψ, _, _, hlim_ψ2⟩
  rcases continuous_derivs_of_contDiff2 hψ.1 with ⟨hcψ, hcdψ, _⟩
  rcases eigen_energy_virial hψ with ⟨hE₂, _, hP₂⟩
  have hhalf := eigen_half_norm hψ
  -- Lower bound: `(2 E₂ / 5)^2 = (∫ √x ψ^2)^2 ≤ (∫ x ψ^2) * (∫ ψ^2)`.
  have hlo : (8 / 25) * E₂ ^ 2 ≤ ∫ x in Ioi (0 : ℝ), x * ψ x ^ 2 := by
    have hcs := integral_mul_sq_le_Ioi (f := fun x => Real.sqrt x * ψ x) (g := ψ)
      (hxψ2.congr_fun (fun x hx => by rw [mul_pow, Real.sq_sqrt (le_of_lt hx)]) measurableSet_Ioi)
      hψ2
      (hsqψ2.congr_fun (fun x _ => by ring) measurableSet_Ioi)
    have h1 : ∫ x in Ioi (0 : ℝ), Real.sqrt x * ψ x * ψ x = 2 * E₂ / 5 := by
      rw [← hP₂]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    have h2 : ∫ x in Ioi (0 : ℝ), (Real.sqrt x * ψ x) ^ 2 = ∫ x in Ioi (0 : ℝ), x * ψ x ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [mul_pow, Real.sq_sqrt (le_of_lt hx)]
    rw [h1, h2, hhalf] at hcs
    linarith
  -- Moment identity: `d/dx [x ψ ψ' - (1/2) ψ^2] = x (ψ')^2 + x √x ψ^2 - E₂ x ψ^2`.
  have hmom : ∫ x in Ioi (0 : ℝ), x * Real.sqrt x * ψ x ^ 2 ≤
      E₂ * ∫ x in Ioi (0 : ℝ), x * ψ x ^ 2 := by
    let F : ℝ → ℝ := fun x => x * ψ x * deriv ψ x - (1 / 2) * ψ x ^ 2
    have hF_deriv : ∀ x > (0 : ℝ), HasDerivAt F
        (x * deriv ψ x ^ 2 + x * Real.sqrt x * ψ x ^ 2 - E₂ * (x * ψ x ^ 2)) x := by
      intro x hx
      rcases deriv_hasDerivAt_of_contDiff2 hψ.1 x with ⟨h1, h2⟩
      have ht1 := ((hasDerivAt_id x).mul h1).mul h2
      have ht2 := (hasDerivAt_sq h1).const_mul (1 / 2 : ℝ)
      refine (ht1.sub ht2).congr_deriv ?_
      have hode : iteratedDeriv 2 ψ x = (Real.sqrt x - E₂) * ψ x := by
        have := hψ.2.1 x; rw [abs_of_pos hx] at this; linarith
      simp only [Pi.mul_apply, id_eq]
      rw [hode]; ring
    have hF_lim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
      have hcF : Continuous F := by fun_prop
      have hF0 : F 0 = 0 := by simp [F, h0]
      simpa [hF0] using (hcF.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hF_lim_inf : Tendsto F atTop (𝓝 0) := by
      simpa [F] using hlim_xψdψ.sub (hlim_ψ2.const_mul (1 / 2 : ℝ))
    have hintF : IntegrableOn (fun x => x * deriv ψ x ^ 2 + x * Real.sqrt x * ψ x ^ 2 -
        E₂ * (x * ψ x ^ 2)) (Ioi (0 : ℝ)) :=
      intOn_sub (intOn_add hxdψ2 hxsqψ2) (intOn_const_mul hxψ2 E₂)
    have hftc := ftc_Ioi_zero hF_deriv (by fun_prop) hintF hF_lim0 hF_lim_inf
    rw [integral_sub (intOn_add hxdψ2 hxsqψ2) (intOn_const_mul hxψ2 E₂), integral_add hxdψ2 hxsqψ2,
      integral_const_mul] at hftc
    have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), x * deriv ψ x ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun x hx => mul_nonneg (le_of_lt hx) (sq_nonneg _)
    linarith
  -- Cauchy–Schwarz: `(∫ x ψ^2)^2 ≤ (∫ √x ψ^2) * (∫ x √x ψ^2) ≤ (2 E₂ / 5) * E₂ * (∫ x ψ^2)`.
  have hcs2 := integral_mul_sq_le_Ioi
    (f := fun x => Real.sqrt (Real.sqrt x) * ψ x)
    (g := fun x => Real.sqrt (x * Real.sqrt x) * ψ x)
    (hsqψ2.congr_fun (fun x _ => by dsimp only; rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]) measurableSet_Ioi)
    (hxsqψ2.congr_fun (fun x hx => by
      dsimp only; rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hx) (Real.sqrt_nonneg x))]) measurableSet_Ioi)
    (hxψ2.congr_fun (fun x hx => by
      dsimp only
      have hx0 : 0 ≤ x := le_of_lt hx
      symm
      calc Real.sqrt (Real.sqrt x) * ψ x * (Real.sqrt (x * Real.sqrt x) * ψ x)
          = (Real.sqrt (Real.sqrt x) * Real.sqrt (x * Real.sqrt x)) * ψ x ^ 2 := by ring
        _ = Real.sqrt (Real.sqrt x * (x * Real.sqrt x)) * ψ x ^ 2 := by
            rw [← Real.sqrt_mul (Real.sqrt_nonneg x)]
        _ = Real.sqrt (x ^ 2) * ψ x ^ 2 := by
            congr 2; calc Real.sqrt x * (x * Real.sqrt x) = x * (Real.sqrt x * Real.sqrt x) := by ring
              _ = x * x := by rw [Real.mul_self_sqrt hx0]
              _ = x ^ 2 := by ring
        _ = x * ψ x ^ 2 := by rw [Real.sqrt_sq hx0]) measurableSet_Ioi)
  have h1 : ∫ x in Ioi (0 : ℝ), Real.sqrt (Real.sqrt x) * ψ x *
      (Real.sqrt (x * Real.sqrt x) * ψ x) = ∫ x in Ioi (0 : ℝ), x * ψ x ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := le_of_lt hx
    calc Real.sqrt (Real.sqrt x) * ψ x * (Real.sqrt (x * Real.sqrt x) * ψ x)
        = (Real.sqrt (Real.sqrt x) * Real.sqrt (x * Real.sqrt x)) * ψ x ^ 2 := by ring
      _ = Real.sqrt (Real.sqrt x * (x * Real.sqrt x)) * ψ x ^ 2 := by
          rw [← Real.sqrt_mul (Real.sqrt_nonneg x)]
      _ = Real.sqrt (x ^ 2) * ψ x ^ 2 := by
          congr 2; calc Real.sqrt x * (x * Real.sqrt x) = x * (Real.sqrt x * Real.sqrt x) := by ring
            _ = x * x := by rw [Real.mul_self_sqrt hx0]
            _ = x ^ 2 := by ring
      _ = x * ψ x ^ 2 := by rw [Real.sqrt_sq hx0]
  have h2 : ∫ x in Ioi (0 : ℝ), (Real.sqrt (Real.sqrt x) * ψ x) ^ 2 = 2 * E₂ / 5 := by
    rw [← hP₂]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]
  have h3 : ∫ x in Ioi (0 : ℝ), (Real.sqrt (x * Real.sqrt x) * ψ x) ^ 2 =
      ∫ x in Ioi (0 : ℝ), x * Real.sqrt x * ψ x ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hx) (Real.sqrt_nonneg x))]
  rw [h1, h2, h3] at hcs2
  have hM_pos : 0 < ∫ x in Ioi (0 : ℝ), x * ψ x ^ 2 := by nlinarith
  have hhi : ∫ x in Ioi (0 : ℝ), x * ψ x ^ 2 ≤ (2 / 5) * E₂ ^ 2 := by
    have hmul : (∫ x in Ioi (0 : ℝ), x * ψ x ^ 2) ^ 2 ≤
        ((2 / 5) * E₂ ^ 2) * (∫ x in Ioi (0 : ℝ), x * ψ x ^ 2) := by
      have := mul_le_mul_of_nonneg_left hmom (by positivity : 0 ≤ 2 * E₂ / 5)
      nlinarith
    nlinarith
  have hhi3 : ∫ x in Ioi (0 : ℝ), x * Real.sqrt x * ψ x ^ 2 ≤ (2 / 5) * E₂ ^ 3 := by
    calc ∫ x in Ioi (0 : ℝ), x * Real.sqrt x * ψ x ^ 2
        ≤ E₂ * ∫ x in Ioi (0 : ℝ), x * ψ x ^ 2 := hmom
      _ ≤ E₂ * ((2 / 5) * E₂ ^ 2) := mul_le_mul_of_nonneg_left hhi (le_of_lt hE₂)
      _ = (2 / 5) * E₂ ^ 3 := by ring
  exact ⟨hlo, hhi, hhi3⟩

/-- Cross energy identity for `h = φ - ψ` (`φ` even, `ψ` odd). -/
lemma even_odd_h_energy {φ ψ : ℝ → ℝ} {E₁ E₂ : ℝ}
    (hφ : IsNormEigen φ E₁) (hψ : IsNormEigen ψ E₂)
    (hφ0 : deriv φ 0 = 0) (hψ0 : ψ 0 = 0) :
    let h := fun x => φ x - ψ x
    let I := ∫ x in Ioi (0 : ℝ), φ x * ψ x
    IntegrableOn (fun x => h x ^ 2) (Ioi (0 : ℝ)) ∧
    IntegrableOn (fun x => deriv h x ^ 2) (Ioi (0 : ℝ)) ∧
    ∫ x in Ioi (0 : ℝ), h x ^ 2 = 1 - 2 * I ∧
    ∫ x in Ioi (0 : ℝ), deriv h x ^ 2 ≤ (E₂ - E₁) / 2 + E₁ * (1 - 2 * I) ∧
    0 ≤ (E₂ - E₁) / 2 + E₁ * (1 - 2 * I) := by
  intro h I
  rcases eigen_integrable_bundle hφ with ⟨hφ2, hdφ2, hsqφ2, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases eigen_integrable_bundle hψ with ⟨hψ2, hdψ2, hsqψ2, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases continuous_derivs_of_contDiff2 hφ.1 with ⟨hcφ, hcdφ, _⟩
  rcases continuous_derivs_of_contDiff2 hψ.1 with ⟨hcψ, hcdψ, _⟩
  rcases eigen_energy_virial hφ with ⟨_, hK1, hP1⟩
  rcases eigen_energy_virial hψ with ⟨_, hK2, hP2⟩
  have h1 := eigen_half_norm hφ
  have h2 := eigen_half_norm hψ
  have hφψ : IntegrableOn (fun x => φ x * ψ x) (Ioi (0 : ℝ)) := by
    refine (intOn_div_const (intOn_add hφ2 hψ2) 2).mono' (hcφ.mul hcψ).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (φ x + ψ x), sq_nonneg (φ x - ψ x)]
  have hdφdψ : IntegrableOn (fun x => deriv φ x * deriv ψ x) (Ioi (0 : ℝ)) := by
    refine (intOn_div_const (intOn_add hdφ2 hdψ2) 2).mono' (hcdφ.mul hcdψ).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (deriv φ x + deriv ψ x), sq_nonneg (deriv φ x - deriv ψ x)]
  have hsqφψ : IntegrableOn (fun x => Real.sqrt x * (φ x * ψ x)) (Ioi (0 : ℝ)) := by
    refine (intOn_div_const (intOn_add hsqφ2 hsqψ2) 2).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_eq_abs, abs_le]
    have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    constructor <;> nlinarith [mul_nonneg hs (sq_nonneg (φ x + ψ x)), mul_nonneg hs (sq_nonneg (φ x - ψ x))]
  have hderiv_h : ∀ x, deriv h x = deriv φ x - deriv ψ x := fun x =>
    ((deriv_hasDerivAt_of_contDiff2 hφ.1 x).1.sub (deriv_hasDerivAt_of_contDiff2 hψ.1 x).1).deriv
  -- Cross identity: `d/dx [φ' ψ] = φ' ψ' + (√x - E₁) φ ψ`.
  have hlim_dφψ : Tendsto (fun x => deriv φ x * ψ x) atTop (𝓝 0) := by
    rcases eigen_exp_decay_pos hφ with ⟨C₁, hC₁, hd1⟩
    rcases eigen_exp_decay_pos hψ with ⟨C₂, hC₂, hd2⟩
    refine squeeze_zero_norm' (a := fun x => (C₁ * C₂) * Real.exp (-x / 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have hexp2 : Real.exp (-x / 4) * Real.exp (-x / 4) = Real.exp (-x / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [Real.norm_eq_abs, abs_mul]
      calc |deriv φ x| * |ψ x|
          ≤ (C₁ * Real.exp (-x / 4)) * (C₂ * Real.exp (-x / 4)) :=
            mul_le_mul (hd1 x hx).2 (hd2 x hx).1 (abs_nonneg _) (by positivity)
        _ = C₁ * C₂ * Real.exp (-x / 2) := by rw [← hexp2]; ring
    · have ht : Tendsto (fun x : ℝ => -x / 2) atTop atBot := by
        have : (fun x : ℝ => -x / 2) = fun x => (-1 / 2 : ℝ) * x := by funext x; ring
        rw [this]
        exact Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (C₁ * C₂)
  have hcross : (∫ x in Ioi (0 : ℝ), deriv φ x * deriv ψ x) +
      (∫ x in Ioi (0 : ℝ), Real.sqrt x * (φ x * ψ x)) = E₁ * I := by
    have hftc := ftc_Ioi_zero (F := fun x => deriv φ x * ψ x)
      (f := fun x => deriv φ x * deriv ψ x + Real.sqrt x * (φ x * ψ x) - E₁ * (φ x * ψ x))
      (L₀ := 0) (L_inf := 0)
      (fun x hx => by
        rcases deriv_hasDerivAt_of_contDiff2 hφ.1 x with ⟨_, h2⟩
        rcases deriv_hasDerivAt_of_contDiff2 hψ.1 x with ⟨h3, _⟩
        refine (h2.mul h3).congr_deriv ?_
        have hode : iteratedDeriv 2 φ x = (Real.sqrt x - E₁) * φ x := by
          have := hφ.2.1 x; rw [abs_of_pos hx] at this; linarith
        rw [hode]; ring)
      (by fun_prop)
      (intOn_sub (intOn_add hdφdψ hsqφψ) (intOn_const_mul hφψ E₁))
      (by
        have hc : Continuous (fun x => deriv φ x * ψ x) := by fun_prop
        simpa [hφ0, hψ0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
      hlim_dφψ
    rw [integral_sub (intOn_add hdφdψ hsqφψ) (intOn_const_mul hφψ E₁), integral_add hdφdψ hsqφψ,
      integral_const_mul] at hftc
    linarith
  have hh2 : IntegrableOn (fun x => h x ^ 2) (Ioi (0 : ℝ)) := by
    have heq : (fun x => h x ^ 2) = fun x => φ x ^ 2 + ψ x ^ 2 - 2 * (φ x * ψ x) := by
      funext x; dsimp only [h]; ring
    rw [heq]; exact intOn_sub (intOn_add hφ2 hψ2) (intOn_const_mul hφψ 2)
  have hdh2 : IntegrableOn (fun x => deriv h x ^ 2) (Ioi (0 : ℝ)) := by
    have heq : (fun x => deriv h x ^ 2) = fun x => deriv φ x ^ 2 + deriv ψ x ^ 2 -
        2 * (deriv φ x * deriv ψ x) := by
      funext x; rw [hderiv_h x]; ring
    rw [heq]; exact intOn_sub (intOn_add hdφ2 hdψ2) (intOn_const_mul hdφdψ 2)
  have hsqh2 : IntegrableOn (fun x => Real.sqrt x * h x ^ 2) (Ioi (0 : ℝ)) := by
    have heq : (fun x => Real.sqrt x * h x ^ 2) = fun x => Real.sqrt x * φ x ^ 2 +
        Real.sqrt x * ψ x ^ 2 - 2 * (Real.sqrt x * (φ x * ψ x)) := by
      funext x; dsimp only [h]; ring
    rw [heq]; exact intOn_sub (intOn_add hsqφ2 hsqψ2) (intOn_const_mul hsqφψ 2)
  have hnorm_h : ∫ x in Ioi (0 : ℝ), h x ^ 2 = 1 - 2 * I := by
    have heq : (fun x => h x ^ 2) = fun x => φ x ^ 2 + ψ x ^ 2 - 2 * (φ x * ψ x) := by
      funext x; dsimp only [h]; ring
    rw [heq, integral_sub (intOn_add hφ2 hψ2) (intOn_const_mul hφψ 2), integral_add hφ2 hψ2,
      integral_const_mul, h1, h2]
    ring
  have htot : (∫ x in Ioi (0 : ℝ), deriv h x ^ 2) + (∫ x in Ioi (0 : ℝ), Real.sqrt x * h x ^ 2) =
      (E₂ - E₁) / 2 + E₁ * (1 - 2 * I) := by
    have heq1 : (fun x => deriv h x ^ 2) = fun x => deriv φ x ^ 2 + deriv ψ x ^ 2 -
        2 * (deriv φ x * deriv ψ x) := by funext x; rw [hderiv_h x]; ring
    have heq2 : (fun x => Real.sqrt x * h x ^ 2) = fun x => Real.sqrt x * φ x ^ 2 +
        Real.sqrt x * ψ x ^ 2 - 2 * (Real.sqrt x * (φ x * ψ x)) := by
      funext x; dsimp only [h]; ring
    rw [heq1, heq2, integral_sub (intOn_add hdφ2 hdψ2) (intOn_const_mul hdφdψ 2), integral_add hdφ2 hdψ2,
      integral_const_mul, integral_sub (intOn_add hsqφ2 hsqψ2) (intOn_const_mul hsqφψ 2),
      integral_add hsqφ2 hsqψ2, integral_const_mul, hK1, hK2, hP1, hP2]
    linarith
  have hnn1 : 0 ≤ ∫ x in Ioi (0 : ℝ), deriv h x ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _
  have hnn2 : 0 ≤ ∫ x in Ioi (0 : ℝ), Real.sqrt x * h x ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  exact ⟨hh2, hdh2, hnorm_h, by linarith, by linarith⟩

/-- Wronskian representation & truncated integral identity (`0` to `R`) via 1D FTC (zero Fubini). -/
lemma even_odd_wronskian_identities {φ ψ : ℝ → ℝ} {E₁ E₂ R : ℝ}
    (hφ : IsNormEigen φ E₁) (hψ : IsNormEigen ψ E₂)
    (hφ0 : deriv φ 0 = 0) (hψ0 : ψ 0 = 0) (hR : 0 < R) :
    let W := fun x => φ x * deriv ψ x - deriv φ x * ψ x
    φ 0 * deriv ψ 0 = (E₂ - E₁) * (∫ x in Ioi (0 : ℝ), φ x * ψ x) ∧
    ∫ x in (0 : ℝ)..R, W x = (E₂ - E₁) * ∫ t in Ioi (0 : ℝ), min t R * (φ t * ψ t) := by
  intro W
  rcases eigen_integrable_bundle hφ with ⟨hφ2, _, _, hxφ2, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases eigen_integrable_bundle hψ with ⟨hψ2, _, _, hxψ2, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases continuous_derivs_of_contDiff2 hφ.1 with ⟨hcφ, hcdφ, _⟩
  rcases continuous_derivs_of_contDiff2 hψ.1 with ⟨hcψ, hcdψ, _⟩
  have hφψ : IntegrableOn (fun x => φ x * ψ x) (Ioi (0 : ℝ)) := by
    refine (intOn_div_const (intOn_add hφ2 hψ2) 2).mono' (hcφ.mul hcψ).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (φ x + ψ x), sq_nonneg (φ x - ψ x)]
  have hW_deriv : ∀ x, HasDerivAt W ((E₁ - E₂) * (φ x * ψ x)) x := by
    intro x
    rcases deriv_hasDerivAt_of_contDiff2 hφ.1 x with ⟨h1, h2⟩
    rcases deriv_hasDerivAt_of_contDiff2 hψ.1 x with ⟨h3, h4⟩
    refine ((h1.mul h4).sub (h2.mul h3)).congr_deriv ?_
    have ho1 : iteratedDeriv 2 φ x = (Real.sqrt |x| - E₁) * φ x := by linarith [hφ.2.1 x]
    have ho2 : iteratedDeriv 2 ψ x = (Real.sqrt |x| - E₂) * ψ x := by linarith [hψ.2.1 x]
    rw [ho1, ho2]; ring
  have hW_lim : Tendsto W atTop (𝓝 0) := by
    rcases eigen_exp_decay_pos hφ with ⟨C₁, hC₁, hd1⟩
    rcases eigen_exp_decay_pos hψ with ⟨C₂, hC₂, hd2⟩
    refine squeeze_zero_norm' (a := fun x => 2 * (C₁ * C₂) * Real.exp (-x / 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have hexp2 : Real.exp (-x / 4) * Real.exp (-x / 4) = Real.exp (-x / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [Real.norm_eq_abs]
      calc |φ x * deriv ψ x - deriv φ x * ψ x|
          ≤ |φ x| * |deriv ψ x| + |deriv φ x| * |ψ x| := by
            rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
        _ ≤ (C₁ * Real.exp (-x / 4)) * (C₂ * Real.exp (-x / 4)) +
            (C₁ * Real.exp (-x / 4)) * (C₂ * Real.exp (-x / 4)) :=
          add_le_add (mul_le_mul (hd1 x hx).1 (hd2 x hx).2 (abs_nonneg _) (by positivity))
            (mul_le_mul (hd1 x hx).2 (hd2 x hx).1 (abs_nonneg _) (by positivity))
        _ = 2 * (C₁ * C₂) * Real.exp (-x / 2) := by rw [← hexp2]; ring
    · have ht : Tendsto (fun x : ℝ => -x / 2) atTop atBot := by
        have : (fun x : ℝ => -x / 2) = fun x => (-1 / 2 : ℝ) * x := by funext x; ring
        rw [this]
        exact Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (2 * (C₁ * C₂))
  -- For all `x ≥ 0`, `W(x) = (E₂ - E₁) * ∫ t in Ioi x, φ t * ψ t`.
  have hW_eq : ∀ x ≥ (0 : ℝ), W x = (E₂ - E₁) * ∫ t in Ioi x, φ t * ψ t := by
    intro x hx
    have hftc := ftc_Ioi (a := x) (L_inf := 0) (fun t _ => hW_deriv t)
      (continuous_const.mul (hcφ.mul hcψ)).continuousOn
      (intOn_const_mul (hφψ.mono_set (Ioi_subset_Ioi hx)) (E₁ - E₂)) hW_lim
    rw [integral_const_mul] at hftc
    linarith
  have hW0 : φ 0 * deriv ψ 0 = (E₂ - E₁) * ∫ x in Ioi (0 : ℝ), φ x * ψ x := by
    have h := hW_eq 0 le_rfl
    dsimp only [W] at h
    rw [hφ0, hψ0] at h
    linarith
  -- Compute `∫ x in 0..R, W x` via FTC on `G(x) = x * W(x)`.
  have hG_deriv : ∀ x, HasDerivAt (fun t => t * W t) (W x + (E₁ - E₂) * (x * (φ x * ψ x))) x := by
    intro x
    refine ((hasDerivAt_id x).mul (hW_deriv x)).congr_deriv ?_
    dsimp only [id_eq]; ring
  have hftc_G : ∫ x in (0 : ℝ)..R, (W x + (E₁ - E₂) * (x * (φ x * ψ x))) = R * W R := by
    have hcontG : Continuous (fun x => W x + (E₁ - E₂) * (x * (φ x * ψ x))) := by fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
      (fun x _ => hG_deriv x) (hcontG.intervalIntegrable _ _)
    simpa using h
  have hW_int : ∫ x in (0 : ℝ)..R, W x =
      R * W R + (E₂ - E₁) * ∫ x in (0 : ℝ)..R, x * (φ x * ψ x) := by
    have hcontW : Continuous W := by fun_prop
    have hcontX : Continuous (fun x => (E₁ - E₂) * (x * (φ x * ψ x))) := by fun_prop
    rw [intervalIntegral.integral_add (hcontW.intervalIntegrable _ _) (hcontX.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hftc_G
    linarith
  -- Split `Ioi 0 = Ioc 0 R ∪ Ioi R` for `min t R * (φ t * ψ t)`.
  have hmin_split : ∫ t in Ioi (0 : ℝ), min t R * (φ t * ψ t) =
      (∫ t in (0 : ℝ)..R, t * (φ t * ψ t)) + R * ∫ t in Ioi R, φ t * ψ t := by
    have hIoc_int : IntegrableOn (fun t => min t R * (φ t * ψ t)) (Ioc (0 : ℝ) R) :=
      ((continuous_id.min continuous_const).mul (hcφ.mul hcψ)).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hIoi_int : IntegrableOn (fun t => min t R * (φ t * ψ t)) (Ioi R) := by
      refine (intOn_const_mul (hφψ.mono_set (Ioi_subset_Ioi (le_of_lt hR))) R).congr_fun ?_ measurableSet_Ioi
      intro t ht; dsimp only; rw [min_eq_right (le_of_lt ht)]
    rw [← Ioc_union_Ioi_eq_Ioi (le_of_lt hR),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc_int hIoi_int]
    have h1 : ∫ t in Ioc (0 : ℝ) R, min t R * (φ t * ψ t) = ∫ t in (0 : ℝ)..R, t * (φ t * ψ t) := by
      rw [intervalIntegral.integral_of_le (le_of_lt hR)]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [min_eq_left ht.2]
    have h2 : ∫ t in Ioi R, min t R * (φ t * ψ t) = R * ∫ t in Ioi R, φ t * ψ t := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [min_eq_right (le_of_lt ht)]
    rw [h1, h2]
  refine ⟨hW0, ?_⟩
  rw [hW_int, hW_eq R (le_of_lt hR), hmin_split]
  ring

/-! ## Section 4: Global Upper Bound & Disproof (`ε = 1 / 1000000`) -/

/-- If `∫_0^∞ φ ψ > 1/2 - 1/1000000`, then `99/100 ≤ E₂ / E₁ ≤ 101/100` and `0 ≤ 1/2 - I < 1/1000000`. -/
lemma even_odd_energy_ratio {φ ψ : ℝ → ℝ} {E₁ E₂ : ℝ}
    (hφ : IsNormEigen φ E₁) (hψ : IsNormEigen ψ E₂)
    (hφ0 : deriv φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hgt : 1 / 2 - 1 / 1000000 < ∫ x in Ioi (0 : ℝ), φ x * ψ x) :
    (∫ x in Ioi (0 : ℝ), φ x * ψ x) ≤ 1 / 2 ∧
    (99 / 100 : ℝ) * E₁ ≤ E₂ ∧ E₂ ≤ (101 / 100 : ℝ) * E₁ := by
  set I := ∫ x in Ioi (0 : ℝ), φ x * ψ x
  set δ := 1 / 2 - I
  rcases eigen_integrable_bundle hφ with ⟨hφ2, _, hsqφ2, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases eigen_integrable_bundle hψ with ⟨hψ2, _, hsqψ2, hxψ2, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases continuous_derivs_of_contDiff2 hφ.1 with ⟨hcφ, _, _⟩
  rcases continuous_derivs_of_contDiff2 hψ.1 with ⟨hcψ, _, _⟩
  rcases eigen_energy_virial hφ with ⟨hE₁, _, hP₁⟩
  rcases eigen_energy_virial hψ with ⟨hE₂, _, hP₂⟩
  rcases odd_eigen_moments hψ hψ0 with ⟨_, hmom_hi, _⟩
  have h1 := eigen_half_norm hφ
  have h2 := eigen_half_norm hψ
  have hφψ : IntegrableOn (fun x => φ x * ψ x) (Ioi (0 : ℝ)) := by
    refine (intOn_div_const (intOn_add hφ2 hψ2) 2).mono' (hcφ.mul hcψ).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (φ x + ψ x), sq_nonneg (φ x - ψ x)]
  have hI_le : I ≤ 1 / 2 := by
    have hcs := integral_mul_sq_le_Ioi hφ2 hψ2 hφψ
    rw [h1, h2] at hcs
    change I ^ 2 ≤ 1 / 2 * (1 / 2) at hcs
    have hsq : I ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    have habs : |I| ≤ 1 / 2 := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt (I ^ 2) ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 / 2 := Real.sqrt_sq (by norm_num)
    exact le_trans (le_abs_self I) habs
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < 1 / 1000000 := by dsimp only [δ]; linarith
  set h := fun x => φ x - ψ x
  rcases even_odd_h_energy hφ hψ hφ0 hψ0 with ⟨hh2, _, hnorm_h, _, hE_diff_nn⟩
  change ∫ x in Ioi (0 : ℝ), h x ^ 2 = 1 - 2 * I at hnorm_h
  change 0 ≤ (E₂ - E₁) / 2 + E₁ * (1 - 2 * I) at hE_diff_nn
  have hnorm_h' : ∫ x in Ioi (0 : ℝ), h x ^ 2 = 2 * δ := by dsimp only [δ]; linarith
  have hE2_ge : (99 / 100 : ℝ) * E₁ ≤ E₂ := by
    have h12 : 1 - 2 * I = 2 * δ := by dsimp only [δ]; ring
    rw [h12] at hE_diff_nn
    have hmul : E₁ * (2 * δ) ≤ E₁ * (2 / 1000000) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hE₁)
    linarith
  have hE2_le : E₂ ≤ (101 / 100 : ℝ) * E₁ := by
    have hsqφψ : IntegrableOn (fun x => Real.sqrt x * (φ x * ψ x)) (Ioi (0 : ℝ)) := by
      refine (intOn_div_const (intOn_add hsqφ2 hsqψ2) 2).mono'
        (Real.continuous_sqrt.mul (hcφ.mul hcψ)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_le]
      have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      have hp1 : 0 ≤ Real.sqrt x * (φ x + ψ x) ^ 2 := mul_nonneg hs (sq_nonneg _)
      have hp2 : 0 ≤ Real.sqrt x * (φ x - ψ x) ^ 2 := mul_nonneg hs (sq_nonneg _)
      constructor <;> linarith [show Real.sqrt x * (φ x + ψ x) ^ 2 = Real.sqrt x * φ x ^ 2 +
        2 * (Real.sqrt x * (φ x * ψ x)) + Real.sqrt x * ψ x ^ 2 by ring,
        show Real.sqrt x * (φ x - ψ x) ^ 2 = Real.sqrt x * φ x ^ 2 -
        2 * (Real.sqrt x * (φ x * ψ x)) + Real.sqrt x * ψ x ^ 2 by ring]
    have hsqψh : IntegrableOn (fun x => Real.sqrt x * ψ x * h x) (Ioi (0 : ℝ)) := by
      have heq : (fun x => Real.sqrt x * ψ x * h x) =
          fun x => Real.sqrt x * (φ x * ψ x) - Real.sqrt x * ψ x ^ 2 := by
        funext x; dsimp only [h]; ring
      rw [heq]; exact intOn_sub hsqφψ hsqψ2
    have hdecomp : 2 * E₂ / 5 = (∫ x in Ioi (0 : ℝ), Real.sqrt x * (φ x * ψ x)) -
        (∫ x in Ioi (0 : ℝ), Real.sqrt x * ψ x * h x) := by
      rw [← hP₂, ← integral_sub hsqφψ hsqψh]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      dsimp only [h]; ring
    have hterm1 : ∫ x in Ioi (0 : ℝ), Real.sqrt x * (φ x * ψ x) ≤ (2 / 5) * Real.sqrt (E₁ * E₂) := by
      have hcs := abs_integral_mul_le_sqrt_Ioi
        (f := fun x => Real.sqrt (Real.sqrt x) * φ x)
        (g := fun x => Real.sqrt (Real.sqrt x) * ψ x)
        (hsqφ2.congr_fun (fun x _ => by dsimp only; rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]) measurableSet_Ioi)
        (hsqψ2.congr_fun (fun x _ => by dsimp only; rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]) measurableSet_Ioi)
        (hsqφψ.congr_fun (fun x _ => by
          dsimp only; symm
          calc Real.sqrt (Real.sqrt x) * φ x * (Real.sqrt (Real.sqrt x) * ψ x)
              = (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x)) * (φ x * ψ x) := by ring
            _ = Real.sqrt x * (φ x * ψ x) := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg x)]) measurableSet_Ioi)
      have ha : ∫ x in Ioi (0 : ℝ), Real.sqrt (Real.sqrt x) * φ x * (Real.sqrt (Real.sqrt x) * ψ x) =
          ∫ x in Ioi (0 : ℝ), Real.sqrt x * (φ x * ψ x) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => by
          calc Real.sqrt (Real.sqrt x) * φ x * (Real.sqrt (Real.sqrt x) * ψ x)
              = (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x)) * (φ x * ψ x) := by ring
            _ = Real.sqrt x * (φ x * ψ x) := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg x)]
      have hb : ∫ x in Ioi (0 : ℝ), (Real.sqrt (Real.sqrt x) * φ x) ^ 2 = 2 * E₁ / 5 := by
        rw [← hP₁]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
          rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]
      have hc : ∫ x in Ioi (0 : ℝ), (Real.sqrt (Real.sqrt x) * ψ x) ^ 2 = 2 * E₂ / 5 := by
        rw [← hP₂]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by
          rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg x)]
      rw [ha, hb, hc] at hcs
      have hsq : Real.sqrt ((2 * E₁ / 5) * (2 * E₂ / 5)) = (2 / 5) * Real.sqrt (E₁ * E₂) := by
        calc Real.sqrt ((2 * E₁ / 5) * (2 * E₂ / 5))
            = Real.sqrt ((2 / 5 : ℝ) ^ 2 * (E₁ * E₂)) := by congr 1; ring
          _ = Real.sqrt ((2 / 5 : ℝ) ^ 2) * Real.sqrt (E₁ * E₂) := Real.sqrt_mul (by positivity) _
          _ = (2 / 5) * Real.sqrt (E₁ * E₂) := by rw [Real.sqrt_sq (by norm_num)]
      linarith [le_abs_self (∫ x in Ioi (0 : ℝ), Real.sqrt x * (φ x * ψ x))]
    have hterm2 : |∫ x in Ioi (0 : ℝ), Real.sqrt x * ψ x * h x| ≤ (1 / 1000) * E₂ := by
      have hcs := abs_integral_mul_le_sqrt_Ioi (f := fun x => Real.sqrt x * ψ x) (g := h)
        (hxψ2.congr_fun (fun x hx => by dsimp only; rw [mul_pow, Real.sq_sqrt (le_of_lt hx)]) measurableSet_Ioi)
        hh2 hsqψh
      have ha : ∫ x in Ioi (0 : ℝ), (Real.sqrt x * ψ x) ^ 2 = ∫ x in Ioi (0 : ℝ), x * ψ x ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [mul_pow, Real.sq_sqrt (le_of_lt hx)]
      rw [ha, hnorm_h'] at hcs
      have hprod_le : (∫ x in Ioi (0 : ℝ), x * ψ x ^ 2) * (2 * δ) ≤ ((1 / 1000) * E₂) ^ 2 := by
        have h1 := mul_le_mul hmom_hi (by linarith : 2 * δ ≤ 2 / 1000000) (by linarith) (by positivity)
        have h2 : (2 / 5) * E₂ ^ 2 * (2 / 1000000) ≤ ((1 / 1000) * E₂) ^ 2 := by
          have : 0 ≤ E₂ ^ 2 := sq_nonneg E₂
          linarith [show ((1 / 1000) * E₂) ^ 2 - (2 / 5) * E₂ ^ 2 * (2 / 1000000) = (1 / 5000000) * E₂ ^ 2 by ring]
        linarith
      calc |∫ x in Ioi (0 : ℝ), Real.sqrt x * ψ x * h x|
          ≤ Real.sqrt (((1 / 1000) * E₂) ^ 2) := le_trans hcs (Real.sqrt_le_sqrt hprod_le)
        _ = (1 / 1000) * E₂ := Real.sqrt_sq (by positivity)
    have hneg2 : -(∫ x in Ioi (0 : ℝ), Real.sqrt x * ψ x * h x) ≤ (1 / 1000) * E₂ := by
      linarith [neg_le_abs (∫ x in Ioi (0 : ℝ), Real.sqrt x * ψ x * h x)]
    have hsqrt_ge : (399 / 1000 : ℝ) * E₂ ≤ (2 / 5) * Real.sqrt (E₁ * E₂) := by linarith
    have hsq_ge : ((399 / 1000 : ℝ) * E₂) ^ 2 ≤ ((2 / 5) * Real.sqrt (E₁ * E₂)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsqrt_ge 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hE₁) (le_of_lt hE₂))] at hsq_ge
    have hmul_le : E₂ * E₂ ≤ ((101 / 100 : ℝ) * E₁) * E₂ := by
      have : (399 / 1000 : ℝ) ^ 2 * E₂ ^ 2 = (159201 / 1000000) * (E₂ * E₂) := by ring
      have : (2 / 5 : ℝ) ^ 2 * (E₁ * E₂) = (160000 / 1000000) * (E₁ * E₂) := by ring
      have : 0 ≤ E₁ * E₂ := mul_nonneg (le_of_lt hE₁) (le_of_lt hE₂)
      linarith
    exact le_of_mul_le_mul_right hmul_le hE₂
  exact ⟨hI_le, hE2_ge, hE2_le⟩

/-- Upper bound `|∫_0^(3 E₂²) W| ≤ (8 / 100) * √E₁` under high overlap. -/
lemma even_odd_wronskian_ub {φ ψ : ℝ → ℝ} {E₁ E₂ : ℝ}
    (hφ : IsNormEigen φ E₁) (hψ : IsNormEigen ψ E₂)
    (hφ0 : deriv φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hgt : 1 / 2 - 1 / 1000000 < ∫ x in Ioi (0 : ℝ), φ x * ψ x)
    (hI_le : ∫ x in Ioi (0 : ℝ), φ x * ψ x ≤ 1 / 2)
    (hE2_le : E₂ ≤ (101 / 100 : ℝ) * E₁) :
    |∫ x in (0 : ℝ)..(3 * E₂ ^ 2), (φ x * deriv ψ x - deriv φ x * ψ x)| ≤ (8 / 100) * Real.sqrt E₁ := by
  set I := ∫ x in Ioi (0 : ℝ), φ x * ψ x
  set δ := 1 / 2 - I
  set h := fun x => φ x - ψ x
  set R : ℝ := 3 * E₂ ^ 2
  set W := fun x => φ x * deriv ψ x - deriv φ x * ψ x
  rcases eigen_integrable_bundle hφ with ⟨hφ2, hdφ2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases continuous_derivs_of_contDiff2 hφ.1 with ⟨hcφ, hcdφ, _⟩
  rcases continuous_derivs_of_contDiff2 hψ.1 with ⟨hcψ, hcdψ, _⟩
  rcases eigen_energy_virial hφ with ⟨hE₁, hK₁, _⟩
  rcases eigen_energy_virial hψ with ⟨hE₂, _, _⟩
  have h1 := eigen_half_norm hφ
  have hR_pos : 0 < R := by positivity
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < 1 / 1000000 := by dsimp only [δ]; linarith
  rcases even_odd_h_energy hφ hψ hφ0 hψ0 with ⟨hh2, hdh2, hnorm_h, hdh_le, _⟩
  change ∫ x in Ioi (0 : ℝ), h x ^ 2 = 1 - 2 * I at hnorm_h
  change ∫ x in Ioi (0 : ℝ), deriv h x ^ 2 ≤ (E₂ - E₁) / 2 + E₁ * (1 - 2 * I) at hdh_le
  have hnorm_h' : ∫ x in Ioi (0 : ℝ), h x ^ 2 = 2 * δ := by dsimp only [δ]; linarith
  have hderiv_h : ∀ x, deriv h x = deriv φ x - deriv ψ x := fun x =>
    ((deriv_hasDerivAt_of_contDiff2 hφ.1 x).1.sub (deriv_hasDerivAt_of_contDiff2 hψ.1 x).1).deriv
  have hW_rewrite : ∀ x, W x = deriv φ x * h x - φ x * deriv h x := fun x => by
    dsimp only [W, h]; rw [hderiv_h x]; ring
  have hch : Continuous h := hcφ.sub hcψ
  have hcdh : Continuous (deriv h) := by
    have : deriv h = fun x => deriv φ x - deriv ψ x := funext hderiv_h
    rw [this]; exact hcdφ.sub hcdψ
  have hdφh : IntegrableOn (fun x => |deriv φ x| * |h x|) (Ioi (0 : ℝ)) := by
    refine (intOn_div_const (intOn_add hdφ2 hh2) 2).mono'
      (hcdφ.abs.mul hch.abs).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hp : 0 ≤ (|deriv φ x| - |h x|) ^ 2 := sq_nonneg _
    have hs1 : |deriv φ x| ^ 2 = deriv φ x ^ 2 := sq_abs _
    have hs2 : |h x| ^ 2 = h x ^ 2 := sq_abs _
    linarith [show (|deriv φ x| - |h x|) ^ 2 = |deriv φ x| ^ 2 - 2 * (|deriv φ x| * |h x|) + |h x| ^ 2 by ring]
  have hφdh : IntegrableOn (fun x => |φ x| * |deriv h x|) (Ioi (0 : ℝ)) := by
    refine (intOn_div_const (intOn_add hφ2 hdh2) 2).mono'
      (hcφ.abs.mul hcdh.abs).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hp : 0 ≤ (|φ x| - |deriv h x|) ^ 2 := sq_nonneg _
    have hs1 : |φ x| ^ 2 = φ x ^ 2 := sq_abs _
    have hs2 : |deriv h x| ^ 2 = deriv h x ^ 2 := sq_abs _
    linarith [show (|φ x| - |deriv h x|) ^ 2 = |φ x| ^ 2 - 2 * (|φ x| * |deriv h x|) + |deriv h x| ^ 2 by ring]
  have hW_Ioc_le : |∫ x in (0 : ℝ)..R, W x| ≤
      (∫ x in Ioi (0 : ℝ), |deriv φ x| * |h x|) + (∫ x in Ioi (0 : ℝ), |φ x| * |deriv h x|) := by
    rw [intervalIntegral.integral_of_le (le_of_lt hR_pos)]
    have h1' : |∫ x in Ioc (0 : ℝ) R, W x| ≤ ∫ x in Ioc (0 : ℝ) R, |W x| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm W
    have h2' : ∫ x in Ioc (0 : ℝ) R, |W x| ≤
        ∫ x in Ioc (0 : ℝ) R, (|deriv φ x| * |h x| + |φ x| * |deriv h x|) := by
      refine setIntegral_mono_on
        (((hcφ.mul hcdψ).sub (hcdφ.mul hcψ)).abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((intOn_add hdφh hφdh).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun x _ => ?_
      rw [hW_rewrite x]
      calc |deriv φ x * h x - φ x * deriv h x|
          ≤ |deriv φ x * h x| + |φ x * deriv h x| := abs_sub _ _
        _ = |deriv φ x| * |h x| + |φ x| * |deriv h x| := by rw [abs_mul, abs_mul]
    have h3' : ∫ x in Ioc (0 : ℝ) R, (|deriv φ x| * |h x| + |φ x| * |deriv h x|) ≤
        ∫ x in Ioi (0 : ℝ), (|deriv φ x| * |h x| + |φ x| * |deriv h x|) :=
      setIntegral_mono_set (intOn_add hdφh hφdh)
        (Eventually.of_forall fun x => add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        (Eventually.of_forall Ioc_subset_Ioi_self)
    rw [integral_add hdφh hφdh] at h3'
    linarith
  have hA : ∫ x in Ioi (0 : ℝ), |deriv φ x| * |h x| ≤ (1 / 2000) * Real.sqrt E₁ := by
    have hcs := abs_integral_mul_le_sqrt_Ioi (f := fun x => |deriv φ x|) (g := fun x => |h x|)
      (hdφ2.congr_fun (fun x _ => by dsimp only; exact (sq_abs _).symm) measurableSet_Ioi)
      (hh2.congr_fun (fun x _ => by dsimp only; exact (sq_abs _).symm) measurableSet_Ioi) hdφh
    have ha : ∫ x in Ioi (0 : ℝ), |deriv φ x| ^ 2 = E₁ / 10 := by
      rw [← hK₁]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => sq_abs _
    have hb : ∫ x in Ioi (0 : ℝ), |h x| ^ 2 = 2 * δ := by
      rw [← hnorm_h']; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => sq_abs _
    rw [ha, hb] at hcs
    have hprod_le : (E₁ / 10) * (2 * δ) ≤ ((1 / 2000) * Real.sqrt E₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hE₁)]
      have h1' := mul_le_mul_of_nonneg_left (by linarith : 2 * δ ≤ 2 / 1000000) (by positivity : 0 ≤ E₁ / 10)
      linarith
    calc ∫ x in Ioi (0 : ℝ), |deriv φ x| * |h x|
        ≤ abs (∫ x in Ioi (0 : ℝ), |deriv φ x| * |h x|) := le_abs_self _
      _ ≤ Real.sqrt (((1 / 2000) * Real.sqrt E₁) ^ 2) := le_trans hcs (Real.sqrt_le_sqrt hprod_le)
      _ = (1 / 2000) * Real.sqrt E₁ := Real.sqrt_sq (by positivity)
  have hB : ∫ x in Ioi (0 : ℝ), |φ x| * |deriv h x| ≤ (1 / 14) * Real.sqrt E₁ := by
    have hcs := abs_integral_mul_le_sqrt_Ioi (f := fun x => |φ x|) (g := fun x => |deriv h x|)
      (hφ2.congr_fun (fun x _ => by dsimp only; exact (sq_abs _).symm) measurableSet_Ioi)
      (hdh2.congr_fun (fun x _ => by dsimp only; exact (sq_abs _).symm) measurableSet_Ioi) hφdh
    have ha : ∫ x in Ioi (0 : ℝ), |φ x| ^ 2 = 1 / 2 := by
      rw [← h1]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ => sq_abs _
    have hb : ∫ x in Ioi (0 : ℝ), |deriv h x| ^ 2 = ∫ x in Ioi (0 : ℝ), deriv h x ^ 2 :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => sq_abs _
    rw [ha, hb] at hcs
    have hdh_ub : ∫ x in Ioi (0 : ℝ), deriv h x ^ 2 ≤ (1 / 100) * E₁ := by
      have h12 : 1 - 2 * I = 2 * δ := by dsimp only [δ]; ring
      rw [h12] at hdh_le
      have hmul : E₁ * (2 * δ) ≤ E₁ * (2 / 1000000) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hE₁)
      linarith
    have hprod_le : (1 / 2) * (∫ x in Ioi (0 : ℝ), deriv h x ^ 2) ≤ ((1 / 14) * Real.sqrt E₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hE₁)]
      linarith
    calc ∫ x in Ioi (0 : ℝ), |φ x| * |deriv h x|
        ≤ abs (∫ x in Ioi (0 : ℝ), |φ x| * |deriv h x|) := le_abs_self _
      _ ≤ Real.sqrt (((1 / 14) * Real.sqrt E₁) ^ 2) := le_trans hcs (Real.sqrt_le_sqrt hprod_le)
      _ = (1 / 14) * Real.sqrt E₁ := Real.sqrt_sq (by positivity)
  have hsqrt_nn : 0 ≤ Real.sqrt E₁ := Real.sqrt_nonneg E₁
  linarith

/-- Lower bound `(11 / 100) * √E₁ < |∫_0^(3 E₂²) W|` under high overlap. -/
lemma even_odd_wronskian_lb {φ ψ : ℝ → ℝ} {E₁ E₂ : ℝ}
    (hφ : IsNormEigen φ E₁) (hψ : IsNormEigen ψ E₂)
    (hφ0 : deriv φ 0 = 0) (hψ0 : ψ 0 = 0)
    (hgt : 1 / 2 - 1 / 1000000 < ∫ x in Ioi (0 : ℝ), φ x * ψ x)
    (hI_le : ∫ x in Ioi (0 : ℝ), φ x * ψ x ≤ 1 / 2)
    (hE2_ge : (99 / 100 : ℝ) * E₁ ≤ E₂) :
    (11 / 100) * Real.sqrt E₁ < |∫ x in (0 : ℝ)..(3 * E₂ ^ 2), (φ x * deriv ψ x - deriv φ x * ψ x)| := by
  set I := ∫ x in Ioi (0 : ℝ), φ x * ψ x
  set δ := 1 / 2 - I
  set h := fun x => φ x - ψ x
  set R : ℝ := 3 * E₂ ^ 2
  rcases eigen_integrable_bundle hψ with ⟨hψ2, _, _, hxψ2, hxsqψ2, _, _, _, _, _, _, _, _, _, _⟩
  rcases continuous_derivs_of_contDiff2 hφ.1 with ⟨hcφ, _, _⟩
  rcases continuous_derivs_of_contDiff2 hψ.1 with ⟨hcψ, _, _⟩
  rcases eigen_energy_virial hφ with ⟨hE₁, _, _⟩
  rcases eigen_energy_virial hψ with ⟨hE₂, _, _⟩
  rcases eigen_pohozaev hφ with ⟨hpoh₁, hJ₁⟩
  rcases eigen_pohozaev hψ with ⟨hpoh₂, hJ₂⟩
  rcases odd_eigen_moments hψ hψ0 with ⟨hmom_lo, _, hmom3⟩
  have h2 := eigen_half_norm hψ
  have hR_pos : 0 < R := by positivity
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < 1 / 1000000 := by dsimp only [δ]; linarith
  have hI_pos : 0 < I := by linarith
  rcases even_odd_h_energy hφ hψ hφ0 hψ0 with ⟨hh2, _, hnorm_h, _, _⟩
  change ∫ x in Ioi (0 : ℝ), h x ^ 2 = 1 - 2 * I at hnorm_h
  have hnorm_h' : ∫ x in Ioi (0 : ℝ), h x ^ 2 = 2 * δ := by dsimp only [δ]; linarith
  have hch : Continuous h := hcφ.sub hcψ
  have hcmin : Continuous (fun t : ℝ => min t R) := continuous_id.min continuous_const
  rcases even_odd_wronskian_identities hφ hψ hφ0 hψ0 hR_pos with ⟨hW0, hWR⟩
  -- 4a: Spectral gap `|E₂ - E₁| ≥ 5 / (8 * E₁ * √E₂)`.
  have hgap : 5 / (8 * E₁ * Real.sqrt E₂) ≤ |E₂ - E₁| := by
    have hA2 : 5 / (16 * E₁ ^ 2) ≤ φ 0 ^ 2 := by
      rw [hφ0] at hpoh₁
      have h1 : E₁ * φ 0 ^ 2 ≥ 5 / (16 * E₁) := by
        have : (1 / 2 : ℝ) * (5 / (8 * E₁)) = 5 / (16 * E₁) := by ring
        linarith
      rw [div_le_iff₀ (by positivity : 0 < 16 * E₁ ^ 2)]
      have h2' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * E₁)
      have h3 : 16 * E₁ * (5 / (16 * E₁)) = 5 := by field_simp [ne_of_gt hE₁]
      have h4 : 16 * E₁ * (E₁ * φ 0 ^ 2) = φ 0 ^ 2 * (16 * E₁ ^ 2) := by ring
      linarith
    have hB2 : 5 / (16 * E₂) ≤ deriv ψ 0 ^ 2 := by
      rw [hψ0] at hpoh₂
      have : (1 / 2 : ℝ) * (5 / (8 * E₂)) = 5 / (16 * E₂) := by ring
      linarith
    have hsq_gap : (5 / (8 * E₁ * Real.sqrt E₂)) ^ 2 ≤ (E₂ - E₁) ^ 2 := by
      have hprod : (5 / (16 * E₁ ^ 2)) * (5 / (16 * E₂)) ≤ (φ 0 * deriv ψ 0) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul hA2 hB2 (by positivity) (sq_nonneg _)
      rw [hW0, mul_pow] at hprod
      change (5 / (16 * E₁ ^ 2)) * (5 / (16 * E₂)) ≤ (E₂ - E₁) ^ 2 * I ^ 2 at hprod
      have hI2 : I ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ (le_of_lt hI_pos) hI_le 2
        linarith
      have hle4 : (E₂ - E₁) ^ 2 * I ^ 2 ≤ (E₂ - E₁) ^ 2 * (1 / 4) :=
        mul_le_mul_of_nonneg_left hI2 (sq_nonneg _)
      have hlhs : (5 / (8 * E₁ * Real.sqrt E₂)) ^ 2 =
          4 * ((5 / (16 * E₁ ^ 2)) * (5 / (16 * E₂))) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hE₂)]
        ring
      linarith
    rw [← Real.sqrt_sq_eq_abs]
    calc 5 / (8 * E₁ * Real.sqrt E₂)
        = Real.sqrt ((5 / (8 * E₁ * Real.sqrt E₂)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((E₂ - E₁) ^ 2) := Real.sqrt_le_sqrt hsq_gap
  -- 4b: Truncated moment lower bound `∫ min t R * (φ t * ψ t) ≥ (1 / 5) * E₂ ^ 2`.
  have hmin_int : (1 / 5 : ℝ) * E₂ ^ 2 ≤ ∫ t in Ioi (0 : ℝ), min t R * (φ t * ψ t) := by
    have hmin_ψ2 : IntegrableOn (fun t => min t R * ψ t ^ 2) (Ioi (0 : ℝ)) := by
      refine (intOn_const_mul hψ2 R).mono' (hcmin.mul (hcψ.pow 2)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min (le_of_lt ht) (le_of_lt hR_pos)) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (min_le_right t R) (sq_nonneg _)
    have hmin_ψh : IntegrableOn (fun t => min t R * (ψ t * h t)) (Ioi (0 : ℝ)) := by
      refine (intOn_const_mul (intOn_div_const (intOn_add hψ2 hh2) 2) R).mono'
        (hcmin.mul (hcψ.mul hch)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min (le_of_lt ht) (le_of_lt hR_pos))]
      have h1 : |ψ t * h t| ≤ (ψ t ^ 2 + h t ^ 2) / 2 := by
        rw [abs_le]
        have hp1 : 0 ≤ (ψ t + h t) ^ 2 := sq_nonneg _
        have hp2 : 0 ≤ (ψ t - h t) ^ 2 := sq_nonneg _
        constructor <;> linarith [show (ψ t + h t) ^ 2 = ψ t ^ 2 + 2 * (ψ t * h t) + h t ^ 2 by ring,
          show (ψ t - h t) ^ 2 = ψ t ^ 2 - 2 * (ψ t * h t) + h t ^ 2 by ring]
      exact mul_le_mul (min_le_right t R) h1 (abs_nonneg _) (le_of_lt hR_pos)
    have hmin_φψ : ∫ t in Ioi (0 : ℝ), min t R * (φ t * ψ t) =
        (∫ t in Ioi (0 : ℝ), min t R * ψ t ^ 2) + (∫ t in Ioi (0 : ℝ), min t R * (ψ t * h t)) := by
      rw [← integral_add hmin_ψ2 hmin_ψh]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp only [h]; ring
    have hpt : ∀ t ≥ (0 : ℝ), t - min t R ≤ (2 / (9 * E₂)) * (t * Real.sqrt t) := by
      intro t ht
      by_cases htR : t ≤ R
      · rw [min_eq_left htR, sub_self]; positivity
      · push Not at htR
        rw [min_eq_right (le_of_lt htR)]
        set s := Real.sqrt t
        have hs0 : 0 ≤ s := Real.sqrt_nonneg t
        have hs2 : s ^ 2 = t := Real.sq_sqrt ht
        have hpoly : 0 ≤ (s - 3 * E₂) ^ 2 * (2 * s + 3 * E₂) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        have hid : 2 * s ^ 3 - 9 * E₂ * s ^ 2 + 27 * E₂ ^ 3 =
            (s - 3 * E₂) ^ 2 * (2 * s + 3 * E₂) := by ring
        have hmul : 9 * E₂ * (t - 3 * E₂ ^ 2) ≤ 2 * (t * s) := by
          have h1 : t * s = s ^ 3 := by rw [← hs2]; ring
          have h2' : 9 * E₂ * (t - 3 * E₂ ^ 2) = 9 * E₂ * s ^ 2 - 27 * E₂ ^ 3 := by rw [hs2]; ring
          linarith
        have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 9 * E₂)
        have hsimp1 : 9 * E₂ * (t - 3 * E₂ ^ 2) / (9 * E₂) = t - 3 * E₂ ^ 2 := by
          field_simp [ne_of_gt hE₂]
        have hsimp2 : 2 * (t * s) / (9 * E₂) = (2 / (9 * E₂)) * (t * s) := by ring
        dsimp only [R]; linarith
    have hψ_min : (52 / 225 : ℝ) * E₂ ^ 2 ≤ ∫ t in Ioi (0 : ℝ), min t R * ψ t ^ 2 := by
      have hdiff_le : ∫ t in Ioi (0 : ℝ), (t * ψ t ^ 2 - min t R * ψ t ^ 2) ≤
          (2 / (9 * E₂)) * ∫ t in Ioi (0 : ℝ), t * Real.sqrt t * ψ t ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (intOn_sub hxψ2 hmin_ψ2) (intOn_const_mul hxsqψ2 _) measurableSet_Ioi fun t ht => ?_
        have h' := mul_le_mul_of_nonneg_right (hpt t (le_of_lt ht)) (sq_nonneg (ψ t))
        linarith
      rw [integral_sub hxψ2 hmin_ψ2] at hdiff_le
      have h1 : (2 / (9 * E₂)) * ∫ t in Ioi (0 : ℝ), t * Real.sqrt t * ψ t ^ 2 ≤ (4 / 45) * E₂ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hmom3 (by positivity : 0 ≤ 2 / (9 * E₂))
        have hsimp : (2 / (9 * E₂)) * ((2 / 5) * E₂ ^ 3) = (4 / 45) * E₂ ^ 2 := by
          field_simp [ne_of_gt hE₂]; ring
        linarith
      linarith
    have hpert : |∫ t in Ioi (0 : ℝ), min t R * (ψ t * h t)| ≤ (3 / 1000) * E₂ ^ 2 := by
      have hmin_sq : IntegrableOn (fun t => (min t R * ψ t) ^ 2) (Ioi (0 : ℝ)) := by
        refine (intOn_const_mul hψ2 (R ^ 2)).mono' ((hcmin.mul hcψ).pow 2).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        have hm : 0 ≤ min t R := le_min (le_of_lt ht) (le_of_lt hR_pos)
        have hle : min t R ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hm (min_le_right t R) 2
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      have hcs := abs_integral_mul_le_sqrt_Ioi (f := fun t => min t R * ψ t) (g := h)
        hmin_sq hh2 (hmin_ψh.congr_fun (fun t _ => by dsimp only; ring) measurableSet_Ioi)
      have ha : ∫ t in Ioi (0 : ℝ), min t R * ψ t * h t =
          ∫ t in Ioi (0 : ℝ), min t R * (ψ t * h t) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
      have hb : ∫ t in Ioi (0 : ℝ), (min t R * ψ t) ^ 2 ≤ R ^ 2 * (1 / 2) := by
        rw [← h2, ← integral_const_mul]
        refine setIntegral_mono_on hmin_sq (intOn_const_mul hψ2 (R ^ 2)) measurableSet_Ioi fun t ht => ?_
        rw [mul_pow]
        have hm : 0 ≤ min t R := le_min (le_of_lt ht) (le_of_lt hR_pos)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm (min_le_right t R) 2) (sq_nonneg _)
      rw [ha, hnorm_h'] at hcs
      have hprod_le : (∫ t in Ioi (0 : ℝ), (min t R * ψ t) ^ 2) * (2 * δ) ≤
          ((3 / 1000) * E₂ ^ 2) ^ 2 := by
        have h1 := mul_le_mul hb (by linarith : 2 * δ ≤ 2 / 1000000) (by linarith) (by positivity)
        have h2' : R ^ 2 * (1 / 2) * (2 / 1000000) = ((3 / 1000) * E₂ ^ 2) ^ 2 := by dsimp only [R]; ring
        linarith
      calc |∫ t in Ioi (0 : ℝ), min t R * (ψ t * h t)|
          ≤ Real.sqrt (((3 / 1000) * E₂ ^ 2) ^ 2) := le_trans hcs (Real.sqrt_le_sqrt hprod_le)
        _ = (3 / 1000) * E₂ ^ 2 := Real.sqrt_sq (by positivity)
    linarith [neg_le_abs (∫ t in Ioi (0 : ℝ), min t R * (ψ t * h t))]
  -- 4c: Combine spectral gap and truncated moment.
  rw [hWR, abs_mul]
  have hmul : (5 / (8 * E₁ * Real.sqrt E₂)) * ((1 / 5) * E₂ ^ 2) ≤
      |E₂ - E₁| * |∫ t in Ioi (0 : ℝ), min t R * (φ t * ψ t)| :=
    mul_le_mul hgap (le_trans hmin_int (le_abs_self _)) (by positivity) (abs_nonneg _)
  have hsimp : (5 / (8 * E₁ * Real.sqrt E₂)) * ((1 / 5) * E₂ ^ 2) =
      (1 / 8) * (E₂ / E₁) * Real.sqrt E₂ := by
    have hsq2 : E₂ ^ 2 = E₂ * (Real.sqrt E₂ * Real.sqrt E₂) := by
      rw [Real.mul_self_sqrt (le_of_lt hE₂)]; ring
    rw [hsq2]
    field_simp [ne_of_gt hE₁, ne_of_gt (Real.sqrt_pos.mpr hE₂)]
  have hsqrt_E2 : (9 / 10) * Real.sqrt E₁ ≤ Real.sqrt E₂ := by
    have : ((9 / 10) * Real.sqrt E₁) ^ 2 ≤ E₂ := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hE₁)]; linarith
    calc (9 / 10) * Real.sqrt E₁ = Real.sqrt (((9 / 10) * Real.sqrt E₁) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt E₂ := Real.sqrt_le_sqrt this
  have hratio : (99 / 100 : ℝ) ≤ E₂ / E₁ := (le_div_iff₀ hE₁).mpr hE2_ge
  have hprod_lb : (1 / 8) * (99 / 100) * ((9 / 10) * Real.sqrt E₁) ≤
      (1 / 8) * (E₂ / E₁) * Real.sqrt E₂ := by
    have h1 : (1 / 8) * (99 / 100) ≤ (1 / 8) * (E₂ / E₁) := by linarith
    exact mul_le_mul h1 hsqrt_E2 (by positivity) (by positivity)
  have hsqrt_pos : 0 < Real.sqrt E₁ := Real.sqrt_pos.mpr hE₁
  linarith

/-- For an even eigenfunction `φ` and an odd eigenfunction `ψ`, `∫_0^∞ φ ψ ≤ 1/2 - 1/1000000`. -/
lemma even_odd_overlap_le {φ ψ : ℝ → ℝ} {E₁ E₂ : ℝ}
    (hφ : IsNormEigen φ E₁) (hψ : IsNormEigen ψ E₂)
    (hφ0 : deriv φ 0 = 0) (hψ0 : ψ 0 = 0) :
    ∫ x in Ioi (0 : ℝ), φ x * ψ x ≤ 1 / 2 - 1 / 1000000 := by
  by_contra hgt
  push Not at hgt
  rcases eigen_energy_virial hφ with ⟨hE₁, _, _⟩
  rcases even_odd_energy_ratio hφ hψ hφ0 hψ0 hgt with ⟨hI_le, hE2_ge, hE2_le⟩
  have h_ub := even_odd_wronskian_ub hφ hψ hφ0 hψ0 hgt hI_le hE2_le
  have h_lb := even_odd_wronskian_lb hφ hψ hφ0 hψ0 hgt hI_le hE2_ge
  have hsqrt_pos : 0 < Real.sqrt E₁ := Real.sqrt_pos.mpr hE₁
  linarith

/-- Disproof of the conjectured supremum `1 / 2`: every distinct-eigenvalue pair satisfies
`|∫_0^∞ φ ψ| ≤ 1/2 - 1/1000000`. -/
lemma disproof_main :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ (φ ψ : ℝ → ℝ) (E₁ E₂ : ℝ), E₁ ≠ E₂ ∧ IsNormEigen φ E₁ ∧
      IsNormEigen ψ E₂ ∧ 1 / 2 - ε < |∫ x in Set.Ioi (0 : ℝ), φ x * ψ x|) := by
  intro hmain
  rcases hmain (1 / 1000000) (by norm_num) with ⟨φ, ψ, E₁, E₂, hne, hφ, hψ, hgt⟩
  have horth := eigen_orthog hφ hψ hne
  have hint_φψ : Integrable (fun x => φ x * ψ x) := by
    refine (int_div_const (int_add (eigen_integrable_sq hφ) (eigen_integrable_sq hψ)) 2).mono'
      (hφ.1.continuous.mul hψ.1.continuous).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (φ x + ψ x), sq_nonneg (φ x - ψ x)]
  rcases eigen_even_or_odd hφ with ⟨hφ_ev, hφ0⟩ | ⟨hφ_od, hφ0⟩
  · rcases eigen_even_or_odd hψ with ⟨hψ_ev, _⟩ | ⟨_, hψ0⟩
    · have h0 : ∫ x in Ioi (0 : ℝ), φ x * ψ x = 0 := by
        rw [integral_Ioi_of_even hint_φψ (fun x => by rw [hφ_ev x, hψ_ev x]), horth, zero_div]
      rw [h0, abs_zero] at hgt; norm_num at hgt
    · rcases le_or_gt 0 (∫ x in Ioi (0 : ℝ), φ x * ψ x) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hgt
        linarith [even_odd_overlap_le hφ hψ hφ0 hψ0]
      · rw [abs_of_neg hneg] at hgt
        have hle := even_odd_overlap_le hφ (eigen_neg hψ) hφ0 (by simp [hψ0])
        have heq : ∫ x in Ioi (0 : ℝ), φ x * (-ψ x) = -(∫ x in Ioi (0 : ℝ), φ x * ψ x) := by
          have : (fun x => φ x * (-ψ x)) = fun x => -(φ x * ψ x) := by funext x; ring
          rw [this, integral_neg]
        linarith
  · rcases eigen_even_or_odd hψ with ⟨_, hψ0⟩ | ⟨hψ_od, _⟩
    · have hcomm : ∫ x in Ioi (0 : ℝ), φ x * ψ x = ∫ x in Ioi (0 : ℝ), ψ x * φ x :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ => mul_comm _ _
      rw [hcomm] at hgt
      rcases le_or_gt 0 (∫ x in Ioi (0 : ℝ), ψ x * φ x) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hgt
        linarith [even_odd_overlap_le hψ hφ hψ0 hφ0]
      · rw [abs_of_neg hneg] at hgt
        have hle := even_odd_overlap_le hψ (eigen_neg hφ) hψ0 (by simp [hφ0])
        have heq : ∫ x in Ioi (0 : ℝ), ψ x * (-φ x) = -(∫ x in Ioi (0 : ℝ), ψ x * φ x) := by
          have : (fun x => ψ x * (-φ x)) = fun x => -(ψ x * φ x) := by funext x; ring
          rw [this, integral_neg]
        linarith
    · have h0 : ∫ x in Ioi (0 : ℝ), φ x * ψ x = 0 := by
        rw [integral_Ioi_of_even hint_φψ (fun x => by rw [hφ_od x, hψ_od x]; ring), horth, zero_div]
      rw [h0, abs_zero] at hgt; norm_num at hgt

end OMA.P_mo_436423

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436423.main) :=
  OMA.P_mo_436423.disproof_main
