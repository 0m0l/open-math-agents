import OMAStatements.S_arxiv_1911_13095
import Mathlib

open Real MeasureTheory Set Filter

namespace OMA.P1911

lemma gconst : Real.sqrt 2 * Real.Gamma ((1 : ℝ) / 2 + 1 / 2) / Real.Gamma ((1 : ℝ) / 2)
    = Real.sqrt (2 / π) := by
  rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq,
    Real.sqrt_div' _ Real.pi_pos.le, mul_one]

lemma gauss : (∫ z : ℝ, |z| * (1 / Real.sqrt (2 * π) * Real.exp (-(1 / 2) * z ^ 2)))
    = Real.sqrt (2 / π) := by
  set c := 1 / Real.sqrt (2 * π) with hc
  have h1 : (fun z : ℝ => |z| * (c * Real.exp (-(1 / 2) * z ^ 2)))
      = fun z => (fun x : ℝ => x * (c * Real.exp (-(1 / 2) * x ^ 2))) |z| := by
    funext z; simp only [sq_abs]
  rw [h1]
  rw [integral_comp_abs (f := fun x : ℝ => x * (c * Real.exp (-(1 / 2) * x ^ 2)))]
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => -c * Real.exp (-(1 / 2) * x ^ 2))
      (x * (c * Real.exp (-(1 / 2) * x ^ 2))) x := by
    intro x _
    have h := (((hasDerivAt_pow 2 x).const_mul (-(1 / 2) : ℝ)).exp).const_mul (-c)
    refine h.congr_deriv ?_
    push_cast; ring
  have hlim : Tendsto (fun x : ℝ => -c * Real.exp (-(1 / 2) * x ^ 2)) atTop (nhds (-c * 0)) := by
    refine Tendsto.const_mul _ ?_
    refine Real.tendsto_exp_atBot.comp ?_
    refine Tendsto.const_mul_atTop_of_neg (by norm_num) ?_
    exact tendsto_pow_atTop (by norm_num)
  have hcont : ContinuousWithinAt (fun x : ℝ => -c * Real.exp (-(1 / 2) * x ^ 2)) (Ici 0) 0 := by
    fun_prop
  have hc0 : 0 ≤ c := by positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hd (fun x hx => by
    have : (0 : ℝ) < x := hx; positivity) hlim]
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.exp_zero, mul_one, zero_sub, neg_neg]
  rw [hc, Real.sqrt_mul (by norm_num), Real.sqrt_div' _ Real.pi_pos.le]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  have hpp : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  linarith

lemma eta_deriv (s : ℝ) : deriv (fun s : ℝ => s * Real.exp (-s)) s = (1 - s) * Real.exp (-s) := by
  have h := (hasDerivAt_id s).mul ((hasDerivAt_neg s).exp)
  have h' : HasDerivAt (fun s : ℝ => s * Real.exp (-s)) ((1 - s) * Real.exp (-s)) s :=
    h.congr_deriv (by simp only [id]; ring)
  exact h'.deriv

lemma eta_int : (∫ s in Ioi (0 : ℝ), |deriv (fun s : ℝ => s * Real.exp (-s)) s|)
    = 2 / Real.exp 1 := by
  simp_rw [eta_deriv]
  have hcont : Continuous (fun s : ℝ => |(1 - s) * Real.exp (-s)|) := by fun_prop
  -- the part on (1, ∞)
  have hd2 : ∀ x ∈ Ici (1 : ℝ), HasDerivAt (fun x => -x * Real.exp (-x))
      ((x - 1) * Real.exp (-x)) x := by
    intro x _
    have h := ((hasDerivAt_id x).neg).mul ((hasDerivAt_neg x).exp)
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, id]; ring
  have hlim : Tendsto (fun x : ℝ => -x * Real.exp (-x)) atTop (nhds (-0)) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg
    refine this.congr (fun x => ?_)
    simp only [pow_one, neg_mul]
  have hnn : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ (x - 1) * Real.exp (-x) := by
    intro x hx; have : (1 : ℝ) < x := hx; have : 0 < x - 1 := by linarith
    positivity
  have hI2 : IntegrableOn (fun x => (x - 1) * Real.exp (-x)) (Ioi 1) :=
    integrableOn_Ioi_deriv_of_nonneg' hd2 hnn hlim
  have hval2 : ∫ x in Ioi (1 : ℝ), (x - 1) * Real.exp (-x) = Real.exp (-1) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd2 hnn hlim]; ring
  have heq2 : EqOn (fun s : ℝ => |(1 - s) * Real.exp (-s)|) (fun x => (x - 1) * Real.exp (-x))
      (Ioi 1) := by
    intro x hx
    have : (1 : ℝ) < x := hx
    simp only
    rw [abs_of_nonpos (by nlinarith [Real.exp_pos (-x)])]; ring
  -- the part on (0, 1]
  have hval1 : ∫ x in Ioc (0 : ℝ) 1, |(1 - x) * Real.exp (-x)| = Real.exp (-1) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have heq : EqOn (fun s : ℝ => |(1 - s) * Real.exp (-s)|) (fun x => (1 - x) * Real.exp (-x))
        (uIcc 0 1) := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      simp only
      rw [abs_of_nonneg (mul_nonneg (by linarith [hx.2]) (Real.exp_pos _).le)]
    rw [intervalIntegral.integral_congr heq]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x * Real.exp (-x))]
    · simp
    · intro x _
      have h := (hasDerivAt_id x).mul ((hasDerivAt_neg x).exp)
      refine h.congr_deriv ?_
      simp only [id]; ring
    · exact (by fun_prop : Continuous (fun x : ℝ => (1 - x) * Real.exp (-x))).intervalIntegrable _ _
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hI2.congr_fun heq2.symm measurableSet_Ioi),
    hval1, setIntegral_congr_fun measurableSet_Ioi heq2, hval2, Real.exp_neg]
  ring

end OMA.P1911

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_13095.main :=
  ⟨⟨OMA.P1911.gauss.trans OMA.P1911.gconst.symm, OMA.P1911.gconst⟩, OMA.P1911.eta_int⟩
