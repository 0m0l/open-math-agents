import OMAStatements.S_mo_453861

namespace MO453861Proof

open MeasureTheory Set
open OMA.S_mo_453861

private noncomputable def g (u : ℝ) : ℝ :=
  Real.sin u / (1 + u) ^ 2

private noncomputable def q (u : ℝ) : ℝ :=
  2 * (1 - Real.cos u) / (1 + u) ^ 3

private noncomputable def F (u : ℝ) : ℝ :=
  (1 - Real.cos u) / (1 + u) ^ 2

private lemma cont_g_on {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ContinuousOn g (uIcc a b) := by
  refine Real.continuous_sin.continuousOn.div ?_ ?_
  · fun_prop
  · intro u hu
    have hu0 : 0 ≤ u := le_trans (le_min ha hb) (by simpa [uIcc] using hu.1)
    positivity

private lemma cont_q_on {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ContinuousOn q (uIcc a b) := by
  refine (continuous_const.mul (continuous_const.sub Real.continuous_cos)).continuousOn.div ?_ ?_
  · fun_prop
  · intro u hu
    have hu0 : 0 ≤ u := le_trans (le_min ha hb) (by simpa [uIcc] using hu.1)
    positivity

private lemma hasDerivAt_F {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt F (g u - q u) u := by
  have h1 : HasDerivAt (fun t => 1 - Real.cos t) (Real.sin u) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).fun_sub (Real.hasDerivAt_cos u)
    simpa using h
  have h2 : HasDerivAt (fun t => (1 + t) ^ 2) (2 * (1 + u)) u := by
    have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
      have h := (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
      simpa using h
    have hpow := hlin.fun_pow 2
    simpa [mul_one, pow_one] using hpow
  have hne : (1 + u) ^ 2 ≠ 0 := by positivity
  have hdiv := h1.fun_div h2 hne
  have heq : (Real.sin u * (1 + u) ^ 2 - (1 - Real.cos u) * (2 * (1 + u))) / ((1 + u) ^ 2) ^ 2 =
      g u - q u := by
    have h1u : 1 + u ≠ 0 := by linarith
    unfold g q
    field_simp [h1u]
  rw [heq] at hdiv
  exact hdiv

private lemma integral_g_eq {T : ℝ} (hT : 0 ≤ T) :
    ∫ u in (0 : ℝ)..T, g u = F T + ∫ u in (0 : ℝ)..T, q u := by
  have hF0 : F 0 = 0 := by simp [F]
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) T, HasDerivAt F (g u - q u) u := by
    intro u hu
    rw [uIcc_of_le hT] at hu
    exact hasDerivAt_F hu.1
  have hint_g : IntervalIntegrable g volume 0 T := (cont_g_on le_rfl hT).intervalIntegrable
  have hint_q : IntervalIntegrable q volume 0 T := (cont_q_on le_rfl hT).intervalIntegrable
  have hftc : ∫ u in (0 : ℝ)..T, (g u - q u) = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_g.sub hint_q)
  rw [intervalIntegral.integral_sub hint_g hint_q, hF0, sub_zero] at hftc
  linarith

private lemma q_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ q u := by
  unfold q
  have hcos : Real.cos u ≤ 1 := Real.cos_le_one u
  have hden : 0 < (1 + u) ^ 3 := by positivity
  exact div_nonneg (by linarith) hden.le

private lemma F_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ F u := by
  unfold F
  have hcos : Real.cos u ≤ 1 := Real.cos_le_one u
  have hden : 0 < (1 + u) ^ 2 := by positivity
  exact div_nonneg (by linarith) hden.le

private lemma integral_g_nonneg {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ ∫ u in (0 : ℝ)..T, g u := by
  rw [integral_g_eq hT]
  have h1 : 0 ≤ F T := F_nonneg hT
  have h2 : 0 ≤ ∫ u in (0 : ℝ)..T, q u :=
    intervalIntegral.integral_nonneg hT (fun u hu => q_nonneg hu.1)
  linarith

private noncomputable def c0 : ℝ :=
  ∫ u in (0 : ℝ)..(1 / 2 : ℝ), q u

private lemma c0_pos : 0 < c0 := by
  unfold c0
  have hlt : (0 : ℝ) < 1 / 2 := by norm_num
  have hcont : ContinuousOn q (Icc (0 : ℝ) (1 / 2)) := by
    simpa [uIcc_of_le hlt.le] using cont_q_on le_rfl hlt.le
  have hnn : ∀ u ∈ Ioc (0 : ℝ) (1 / 2), 0 ≤ q u := fun u hu => q_nonneg hu.1.le
  have hcos_lt : Real.cos (1 / 2 : ℝ) < 1 := by
    have hpi : (1 / 2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h0mem : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have h1mem : (1 / 2 : ℝ) ∈ Icc 0 Real.pi := ⟨by norm_num, hpi⟩
    simpa [Real.cos_zero] using Real.strictAntiOn_cos h0mem h1mem hlt
  have hq_pos : 0 < q (1 / 2 : ℝ) := by
    unfold q
    have hden : 0 < (1 + (1 / 2 : ℝ)) ^ 3 := by positivity
    exact div_pos (by linarith) hden
  exact intervalIntegral.integral_pos hlt hcont hnn ⟨1 / 2, ⟨by norm_num, le_rfl⟩, hq_pos⟩

private lemma integral_g_ge_c0 {T : ℝ} (hT : (1 / 2 : ℝ) ≤ T) :
    c0 ≤ ∫ u in (0 : ℝ)..T, g u := by
  have hT0 : 0 ≤ T := by linarith
  rw [integral_g_eq hT0]
  have hF : 0 ≤ F T := F_nonneg hT0
  have hsplit : (∫ u in (0 : ℝ)..(1 / 2 : ℝ), q u) + (∫ u in (1 / 2 : ℝ)..T, q u) =
      ∫ u in (0 : ℝ)..T, q u :=
    intervalIntegral.integral_add_adjacent_intervals
      (cont_q_on le_rfl (by norm_num)).intervalIntegrable
      (cont_q_on (by norm_num) hT0).intervalIntegrable
  have htail : 0 ≤ ∫ u in (1 / 2 : ℝ)..T, q u :=
    intervalIntegral.integral_nonneg hT (fun u hu => q_nonneg (by linarith [hu.1]))
  unfold c0
  linarith

private lemma im_K (l x y : ℝ) :
    (K l x y).im = g (l * |x - y|) := by
  unfold K g
  rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im]
  ring

private lemma cont_K_uncurry {l : ℝ} (hl : 0 < l) :
    Continuous (fun p : ℝ × ℝ => K l p.1 p.2) := by
  unfold K
  have hbase : Continuous (fun p : ℝ × ℝ => 1 + l * |p.1 - p.2|) := by fun_prop
  have hden : Continuous (fun p : ℝ × ℝ => (((1 + l * |p.1 - p.2|) ^ 2 : ℝ) : ℂ)⁻¹) := by
    refine Continuous.inv₀ (Complex.continuous_ofReal.comp (hbase.pow 2)) ?_
    intro p
    have hpos : 0 < (1 + l * |p.1 - p.2|) ^ 2 := by
      have : 0 ≤ l * |p.1 - p.2| := mul_nonneg hl.le (abs_nonneg _)
      positivity
    exact_mod_cast hpos.ne'
  have hexp : Continuous (fun p : ℝ × ℝ => Complex.exp (((l * |p.1 - p.2| : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  exact hden.mul hexp

private lemma im_integral_K_eq {l x : ℝ} (hl0 : 0 < l) :
    (∫ y in (0 : ℝ)..1, K l x y).im = ∫ y in (0 : ℝ)..1, g (l * |x - y|) := by
  have hcontK : Continuous (fun y : ℝ => K l x y) := by
    unfold K
    have hbase : Continuous (fun y : ℝ => 1 + l * |x - y|) := by fun_prop
    have hden : Continuous (fun y : ℝ => (((1 + l * |x - y|) ^ 2 : ℝ) : ℂ)⁻¹) := by
      refine Continuous.inv₀ (Complex.continuous_ofReal.comp (hbase.pow 2)) ?_
      intro y
      have hpos : 0 < (1 + l * |x - y|) ^ 2 := by
        have : 0 ≤ l * |x - y| := mul_nonneg hl0.le (abs_nonneg _)
        positivity
      exact_mod_cast hpos.ne'
    have hexp : Continuous (fun y : ℝ => Complex.exp (((l * |x - y| : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    exact hden.mul hexp
  have hintK : IntervalIntegrable (fun y => K l x y) volume 0 1 :=
    hcontK.intervalIntegrable 0 1
  rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hintK]
  exact intervalIntegral.integral_congr fun y _ => by rw [Complex.imCLM_apply, im_K]

private lemma integral_g_left {l x : ℝ} (hl0 : 0 < l) (hx0 : 0 ≤ x) :
    ∫ y in (0 : ℝ)..x, g (l * |x - y|) = l⁻¹ * ∫ u in (0 : ℝ)..(l * x), g u := by
  have hcongr : ∫ y in (0 : ℝ)..x, g (l * |x - y|) = ∫ y in (0 : ℝ)..x, g (l * (x - y)) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx0] at hy
    rw [abs_of_nonneg (by linarith [hy.2])]
  rw [hcongr]
  have h1 := intervalIntegral.integral_comp_sub_left (fun t => g (l * t)) x (a := (0 : ℝ)) (b := x)
  rw [sub_self, sub_zero] at h1
  rw [h1]
  have h2 := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := x) hl0.ne'
  rw [smul_eq_mul, mul_zero] at h2
  exact h2

private lemma integral_g_right {l x : ℝ} (hl0 : 0 < l) (hx1 : x ≤ 1) :
    ∫ y in x..1, g (l * |x - y|) = l⁻¹ * ∫ u in (0 : ℝ)..(l * (1 - x)), g u := by
  have hcongr : ∫ y in x..1, g (l * |x - y|) = ∫ y in x..1, g (l * (y - x)) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx1] at hy
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.1])]
  rw [hcongr]
  have h1 := intervalIntegral.integral_comp_sub_right (fun t => g (l * t)) x (a := x) (b := (1 : ℝ))
  rw [sub_self] at h1
  rw [h1]
  have h2 := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := 1 - x) hl0.ne'
  rw [smul_eq_mul, mul_zero] at h2
  exact h2

private lemma im_integral_K {l x : ℝ} (hl : 1 < l) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ y in (0 : ℝ)..1, K l x y).im =
      l⁻¹ * ((∫ u in (0 : ℝ)..(l * x), g u) + (∫ u in (0 : ℝ)..(l * (1 - x)), g u)) := by
  have hl0 : 0 < l := by linarith
  rw [im_integral_K_eq hl0]
  have hcont_im : Continuous (fun y => g (l * |x - y|)) := by
    unfold g
    refine (Real.continuous_sin.comp (by fun_prop)).div (by fun_prop) ?_
    intro y
    have : 0 ≤ l * |x - y| := mul_nonneg hl0.le (abs_nonneg _)
    positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_im.intervalIntegrable 0 x) (hcont_im.intervalIntegrable x 1)]
  rw [integral_g_left hl0 hx0, integral_g_right hl0 hx1, mul_add]

private lemma norm_integral_ge {l x : ℝ} (hl : 1 < l) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    c0 / l ≤ ‖∫ y in (0 : ℝ)..1, K l x y‖ := by
  have him_le : (∫ y in (0 : ℝ)..1, K l x y).im ≤ ‖∫ y in (0 : ℝ)..1, K l x y‖ :=
    le_trans (le_abs_self _) (Complex.abs_im_le_norm _)
  refine le_trans ?_ him_le
  rw [im_integral_K hl hx0 hx1, div_eq_inv_mul]
  have hl0 : 0 < l := by linarith
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hl0.le)
  have h1nn : 0 ≤ ∫ u in (0 : ℝ)..(l * x), g u := integral_g_nonneg (mul_nonneg hl0.le hx0)
  have h2nn : 0 ≤ ∫ u in (0 : ℝ)..(l * (1 - x)), g u :=
    integral_g_nonneg (mul_nonneg hl0.le (by linarith))
  by_cases hhalf : (1 / 2 : ℝ) ≤ x
  · have hge : c0 ≤ ∫ u in (0 : ℝ)..(l * x), g u := integral_g_ge_c0 (by nlinarith)
    linarith
  · have hge : c0 ≤ ∫ u in (0 : ℝ)..(l * (1 - x)), g u := integral_g_ge_c0 (by nlinarith)
    linarith

private lemma main_proof : ∃ c : ℝ, 0 < c ∧ ∀ l : ℝ, 1 < l → ∃ f : ℝ → ℂ, Measurable f ∧
    (∀ y, ‖f y‖ ≤ 1) ∧
    c / l ≤ ∫ x in (0 : ℝ)..1, ‖∫ y in (0 : ℝ)..1, K l x y * f y‖ := by
  refine ⟨c0, c0_pos, fun l hl => ?_⟩
  refine ⟨fun _ => (1 : ℂ), measurable_const, fun _ => by simp, ?_⟩
  simp_rw [mul_one]
  have hl0 : 0 < l := by linarith
  have hcont_int : Continuous (fun x => ∫ y in (0 : ℝ)..1, K l x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (cont_K_uncurry hl0) 0 1
  have hint_norm : IntervalIntegrable (fun x => ‖∫ y in (0 : ℝ)..1, K l x y‖) volume 0 1 :=
    (continuous_norm.comp hcont_int).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    intervalIntegrable_const hint_norm (fun x hx => norm_integral_ge hl hx.1 hx.2)
  simpa using hmono

end MO453861Proof

theorem OMA.solution : type_of% @OMA.S_mo_453861.main :=
  MO453861Proof.main_proof
