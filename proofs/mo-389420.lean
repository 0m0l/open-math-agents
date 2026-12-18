import OMAStatements.S_mo_389420

/-!
Disproof of MathOverflow 389420 (weighted reflection positivity of `(1 - Δ)⁻¹`).

Counterexample in dimension `d = 1` with weight exponent `s = 1`, i.e. `ρ(t) = 1 + |t|`.
Let `S` be Mathlib's `Real.smoothTransition`, `χ(t) = 1 - S(t - 1)`, `β(t) = S(t - 3) S(6 - t)`,
`H(t) = e^t (χ(t) + c β(t))` and `f = H - H''`, a smooth function supported in `[1, 6]`.
1. `C f = H`: both `C f` and `H` solve `u - u'' = f`, and their difference `D` is a bounded
   solution of `D'' = D` with bounded derivative, hence `D = 0` (`ode_unique`).
2. Since `H(t) = e^t` for `t ≤ 1`, the pairing is
   `⟨C f, ρ θ f⟩ = ∫ e^{-y} (1 + |y|) f(y) dy = A + c B`, where `A`, `B` do not depend on `c`.
3. `B = 2 ∫ β > 0` by an integration by parts (fundamental theorem of calculus on `[2, 7]`).
4. With `c = -(|A| + 1) / B` the pairing equals `A - |A| - 1 < 0`.
-/

open scoped SchwartzMap ContDiff Real Topology
open MeasureTheory SchwartzMap Laplacian LineDeriv Filter

namespace OMA.P_mo_389420

open OMA.S_mo_389420

/-! `C (1 - Δ) = 1` on Schwartz space -/

lemma symb_tg (d : ℕ) :
    (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹).HasTemperateGrowth := by
  have h1 := Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin d)) (-1)
  have h2 : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * π) • ξ).HasTemperateGrowth :=
    ((2 * π) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).hasTemperateGrowth
  have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹) =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) ∘
        (fun ξ ↦ (2 * π) • ξ) := by
    funext ξ
    simp only [Function.comp_apply, norm_smul, Real.rpow_neg_one, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    ring
  rw [heq]
  exact h1.comp h2

lemma tg_const_smul {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : g.HasTemperateGrowth)
    (c : ℝ) : (c • g).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const c).smul hg

lemma fm_add {d : ℕ} {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (h1 : g₁.HasTemperateGrowth)
    (h2 : g₂.HasTemperateGrowth) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    fourierMultiplierCLM ℂ (g₁ + g₂) f =
      fourierMultiplierCLM ℂ g₁ f + fourierMultiplierCLM ℂ g₂ f := by
  simp [fourierMultiplierCLM_apply, smulLeftCLM_add h1 h2]

lemma resolvent_spec (d : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    OMA.S_mo_389420.resolvent d φ - Δ (OMA.S_mo_389420.resolvent d φ) = φ := by
  have hn : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, OMA.S_mo_389420.resolvent,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hn (symb_tg d)]
  rw [neg_smul, sub_neg_eq_add, ← smul_apply,
    ← fourierMultiplierCLM_smul (hn.mul (symb_tg d)),
    ← fm_add (symb_tg d) (tg_const_smul (hn.mul (symb_tg d)) _)]
  have : ((fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹) +
      (2 * π) ^ 2 • ((fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2) *
        fun ξ ↦ (1 + 4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹)) = fun _ ↦ (1 : ℝ) := by
    ext ξ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    have : (0 : ℝ) < 1 + 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
    field_simp
    ring
  rw [this, fourierMultiplierCLM_const]
  simp

/-! Dimension one: the line through `e0` -/

abbrev E1 := EuclideanSpace ℝ (Fin 1)

noncomputable def e0 : E1 := EuclideanSpace.single 0 1

lemma smul_e0_apply (t : ℝ) : (t • e0) 0 = t := by simp [e0]

lemma eq_smul_e0 (x : E1) : x = (x 0) • e0 := by
  ext i
  fin_cases i
  simp [e0]

lemma norm_E1 (x : E1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

lemma line_hasDerivAt (Ψ : 𝓢(E1, ℂ)) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Ψ (t • e0)) ((∂_{e0} Ψ) (t • e0)) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • e0) e0 t := by
    simpa using (hasDerivAt_id t).smul_const e0
  have := (Ψ.hasFDerivAt (t • e0)).comp_hasDerivAt t h1
  rw [lineDerivOp_apply_eq_fderiv]
  exact this

lemma laplacian_E1 (Ψ : 𝓢(E1, ℂ)) : Δ Ψ = ∂_{e0} (∂_{e0} Ψ) := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp [EuclideanSpace.basisFun_apply, e0]

/-! Bounded solutions of `D'' = D` vanish -/

lemma const_of_bdd (c : ℂ) (σ : ℝ) (hσ : σ ≠ 0) (M : ℝ)
    (h : ∀ t : ℝ, ‖Real.exp (σ * t) • c‖ ≤ M) : c = 0 := by
  by_contra hc
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h1 := h ((M / ‖c‖) / σ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h1
  have h2 : σ * ((M / ‖c‖) / σ) = M / ‖c‖ := by field_simp
  rw [h2] at h1
  have h3 := Real.add_one_le_exp (M / ‖c‖)
  have h5 : (M / ‖c‖ + 1) * ‖c‖ ≤ M := le_trans (mul_le_mul_of_nonneg_right h3 hcpos.le) h1
  have h6 : (M / ‖c‖ + 1) * ‖c‖ = M + ‖c‖ := by field_simp
  linarith

lemma exp_sol (P : ℝ → ℂ) (σ : ℝ) (hP : ∀ t, HasDerivAt P (σ • P t) t) (t : ℝ) :
    P t = Real.exp (σ * t) • P 0 := by
  have hF : ∀ t, HasDerivAt (fun t : ℝ ↦ Real.exp (-(σ * t)) • P t) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(σ * t))) (Real.exp (-(σ * t)) * (-σ)) t := by
      have := (((hasDerivAt_id t).const_mul σ).neg).exp
      simpa using this
    have := h1.smul (hP t)
    have h0 : Real.exp (-(σ * t)) • σ • P t + (Real.exp (-(σ * t)) * -σ) • P t = 0 := by
      rw [smul_smul, ← add_smul]
      simp
    rw [h0] at this
    exact this
  have hc := is_const_of_deriv_eq_zero (fun t ↦ (hF t).differentiableAt) (fun t ↦ (hF t).deriv) t 0
  simp only [mul_zero, neg_zero, Real.exp_zero, one_smul] at hc
  rw [← hc, smul_smul, ← Real.exp_add]
  simp

lemma ode_unique (D D' : ℝ → ℂ) (hD : ∀ t, HasDerivAt D (D' t) t)
    (hD' : ∀ t, HasDerivAt D' (D t) t) (M M' : ℝ) (hM : ∀ t, ‖D t‖ ≤ M)
    (hM' : ∀ t, ‖D' t‖ ≤ M') (t : ℝ) : D t = 0 := by
  have hP : ∀ t, HasDerivAt (fun t ↦ D' t + D t) ((1:ℝ) • (D' t + D t)) t := by
    intro t
    rw [one_smul, add_comm]
    exact (hD' t).add (hD t)
  have hQ : ∀ t, HasDerivAt (fun t ↦ D' t - D t) ((-1:ℝ) • (D' t - D t)) t := by
    intro t
    have h0 : (-1:ℝ) • (D' t - D t) = D t - D' t := by rw [neg_one_smul, neg_sub]
    rw [h0]
    exact (hD' t).sub (hD t)
  have hP0 : D' 0 + D 0 = 0 := by
    apply const_of_bdd _ 1 one_ne_zero (M' + M)
    intro s
    have := exp_sol _ 1 hP s
    rw [← this]
    exact (norm_add_le _ _).trans (add_le_add (hM' s) (hM s))
  have hQ0 : D' 0 - D 0 = 0 := by
    apply const_of_bdd _ (-1) (by norm_num) (M' + M)
    intro s
    have := exp_sol _ (-1) hQ s
    rw [← this]
    exact (norm_sub_le _ _).trans (add_le_add (hM' s) (hM s))
  have h1 := exp_sol _ 1 hP t
  have h2 := exp_sol _ (-1) hQ t
  rw [hP0, smul_zero] at h1
  rw [hQ0, smul_zero] at h2
  have : (2:ℂ) * D t = 0 := by linear_combination h1 - h2
  simpa using this

/-! The explicit functions -/

/-- `χ = 1` on `(-∞, 1]`, `χ = 0` on `[2, ∞)`. -/
noncomputable def chi (t : ℝ) : ℝ := 1 - Real.smoothTransition (t - 1)

/-- A bump, positive exactly on `(3, 6)`. -/
noncomputable def bump (t : ℝ) : ℝ := Real.smoothTransition (t - 3) * Real.smoothTransition (6 - t)

noncomputable def Hx (t : ℝ) : ℝ := Real.exp t * chi t

noncomputable def W (t : ℝ) : ℝ := Real.exp t * bump t

noncomputable def Fx (t : ℝ) : ℝ := Hx t - deriv (deriv Hx) t

noncomputable def Fw (t : ℝ) : ℝ := W t - deriv (deriv W) t

noncomputable def Hc (c t : ℝ) : ℝ := Hx t + c * W t

noncomputable def Hc' (c t : ℝ) : ℝ := deriv Hx t + c * deriv W t

noncomputable def Hc'' (c t : ℝ) : ℝ := deriv (deriv Hx) t + c * deriv (deriv W) t

noncomputable def Fc (c t : ℝ) : ℝ := Fx t + c * Fw t

/-- The test function on `ℝ^1`. -/
noncomputable def fE (c : ℝ) (x : E1) : ℝ := Fc c (x 0)

lemma st_contDiff : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff

lemma chi_contDiff : ContDiff ℝ ∞ chi :=
  contDiff_const.sub (st_contDiff.comp (contDiff_id.sub contDiff_const))

lemma bump_contDiff : ContDiff ℝ ∞ bump :=
  (st_contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (st_contDiff.comp (contDiff_const.sub contDiff_id))

lemma Hx_contDiff : ContDiff ℝ ∞ Hx := Real.contDiff_exp.mul chi_contDiff

lemma W_contDiff : ContDiff ℝ ∞ W := Real.contDiff_exp.mul bump_contDiff

lemma cd_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

lemma cd_diff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  (contDiff_infty_iff_deriv.mp hf).1

lemma Fx_contDiff : ContDiff ℝ ∞ Fx := Hx_contDiff.sub (cd_deriv (cd_deriv Hx_contDiff))

lemma Fw_contDiff : ContDiff ℝ ∞ Fw := W_contDiff.sub (cd_deriv (cd_deriv W_contDiff))

lemma Fc_contDiff (c : ℝ) : ContDiff ℝ ∞ (Fc c) :=
  Fx_contDiff.add (contDiff_const.mul Fw_contDiff)

lemma chi_eq_one {t : ℝ} (ht : t ≤ 1) : chi t = 1 := by
  simp [chi, Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0)]

lemma chi_eq_zero {t : ℝ} (ht : 2 ≤ t) : chi t = 0 := by
  simp [chi, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 1)]

lemma bump_eq_zero_left {t : ℝ} (ht : t ≤ 3) : bump t = 0 := by
  simp [bump, Real.smoothTransition.zero_of_nonpos (by linarith : t - 3 ≤ 0)]

lemma bump_eq_zero_right {t : ℝ} (ht : 6 ≤ t) : bump t = 0 := by
  simp [bump, Real.smoothTransition.zero_of_nonpos (by linarith : 6 - t ≤ 0)]

lemma bump_nonneg (t : ℝ) : 0 ≤ bump t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma bump_pos {t : ℝ} (h1 : 3 < t) (h2 : t < 6) : 0 < bump t :=
  mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
    (Real.smoothTransition.pos_of_pos (by linarith))

lemma Hx_ev_exp {t : ℝ} (ht : t < 1) : Hx =ᶠ[𝓝 t] Real.exp :=
  eventuallyEq_of_mem (Iio_mem_nhds ht) (fun u hu ↦ by
    simp [Hx, chi_eq_one (le_of_lt (Set.mem_Iio.mp hu))])

lemma Hx_ev_zero {t : ℝ} (ht : 2 < t) : Hx =ᶠ[𝓝 t] 0 :=
  eventuallyEq_of_mem (Ioi_mem_nhds ht) (fun u hu ↦ by
    simp [Hx, chi_eq_zero (le_of_lt (Set.mem_Ioi.mp hu))])

lemma W_ev_zero_left {t : ℝ} (ht : t < 3) : W =ᶠ[𝓝 t] 0 :=
  eventuallyEq_of_mem (Iio_mem_nhds ht) (fun u hu ↦ by
    simp [W, bump_eq_zero_left (le_of_lt (Set.mem_Iio.mp hu))])

lemma W_ev_zero_right {t : ℝ} (ht : 6 < t) : W =ᶠ[𝓝 t] 0 :=
  eventuallyEq_of_mem (Ioi_mem_nhds ht) (fun u hu ↦ by
    simp [W, bump_eq_zero_right (le_of_lt (Set.mem_Ioi.mp hu))])

lemma deriv2_ev {f g : ℝ → ℝ} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    deriv (deriv f) t = deriv (deriv g) t :=
  h.deriv.deriv_eq

lemma deriv_zero_fun (t : ℝ) : deriv (0 : ℝ → ℝ) t = 0 := by simp

lemma deriv2_zero_fun (t : ℝ) : deriv (deriv (0 : ℝ → ℝ)) t = 0 := by simp

lemma Fx_eq_zero_left {t : ℝ} (ht : t < 1) : Fx t = 0 := by
  rw [Fx, deriv2_ev (Hx_ev_exp ht), Real.deriv_exp, Real.deriv_exp, (Hx_ev_exp ht).eq_of_nhds]
  simp

lemma Fx_eq_zero_right {t : ℝ} (ht : 2 < t) : Fx t = 0 := by
  rw [Fx, deriv2_ev (Hx_ev_zero ht), (Hx_ev_zero ht).eq_of_nhds, deriv2_zero_fun]
  simp

lemma Fw_eq_zero_left {t : ℝ} (ht : t < 3) : Fw t = 0 := by
  rw [Fw, deriv2_ev (W_ev_zero_left ht), (W_ev_zero_left ht).eq_of_nhds, deriv2_zero_fun]
  simp

lemma Fw_eq_zero_right {t : ℝ} (ht : 6 < t) : Fw t = 0 := by
  rw [Fw, deriv2_ev (W_ev_zero_right ht), (W_ev_zero_right ht).eq_of_nhds, deriv2_zero_fun]
  simp

lemma Fc_eq_zero {c t : ℝ} (ht : t < 1 ∨ 6 < t) : Fc c t = 0 := by
  rcases ht with ht | ht
  · simp [Fc, Fx_eq_zero_left ht, Fw_eq_zero_left (by linarith : t < 3)]
  · simp [Fc, Fx_eq_zero_right (by linarith : 2 < t), Fw_eq_zero_right ht]

lemma Hc_eq_exp {c t : ℝ} (ht : t ≤ 1) : Hc c t = Real.exp t := by
  simp [Hc, Hx, W, chi_eq_one ht, bump_eq_zero_left (by linarith : t ≤ 3)]

lemma Hc_eq_zero {c t : ℝ} (ht : 6 ≤ t) : Hc c t = 0 := by
  simp [Hc, Hx, W, chi_eq_zero (by linarith : 2 ≤ t), bump_eq_zero_right ht]

lemma Hc_hasDerivAt (c t : ℝ) : HasDerivAt (Hc c) (Hc' c t) t :=
  ((cd_diff Hx_contDiff) t).hasDerivAt.add (((cd_diff W_contDiff) t).hasDerivAt.const_mul c)

lemma Hc'_hasDerivAt (c t : ℝ) : HasDerivAt (Hc' c) (Hc'' c t) t :=
  ((cd_diff (cd_deriv Hx_contDiff)) t).hasDerivAt.add
    (((cd_diff (cd_deriv W_contDiff)) t).hasDerivAt.const_mul c)

lemma Hc''_eq (c t : ℝ) : Hc'' c t = Hc c t - Fc c t := by
  simp only [Hc'', Hc, Fc, Fx, Fw]
  ring

lemma bdd_helper (h : ℝ → ℝ) (hc : Continuous h) (a b K : ℝ) (h1 : ∀ t < a, |h t| ≤ K)
    (h2 : ∀ t, b < t → h t = 0) : ∃ M, ∀ t, |h t| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K (max C 0), fun t ↦ ?_⟩
  rcases lt_or_ge t a with hta | hta
  · exact (h1 t hta).trans (le_max_left _ _)
  rcases le_or_gt t b with htb | htb
  · have := hC t ⟨hta, htb⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [h2 t htb, abs_zero]
    exact (le_max_right _ _).trans (le_max_right _ _)

lemma Hc_bdd (c : ℝ) : ∃ M, ∀ t, |Hc c t| ≤ M := by
  have hcont : Continuous (Hc c) := by
    have h1 := Hx_contDiff.continuous
    have h2 := W_contDiff.continuous
    unfold Hc
    fun_prop
  apply bdd_helper (Hc c) hcont 1 6 (Real.exp 1)
  · intro t ht
    rw [Hc_eq_exp ht.le, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ht.le
  · intro t ht
    exact Hc_eq_zero ht.le

lemma Hc'_bdd (c : ℝ) : ∃ M, ∀ t, |Hc' c t| ≤ M := by
  have hcont : Continuous (Hc' c) := by
    have h1 := (cd_deriv Hx_contDiff).continuous
    have h2 := (cd_deriv W_contDiff).continuous
    unfold Hc'
    fun_prop
  apply bdd_helper (Hc' c) hcont 1 6 (Real.exp 1)
  · intro t ht
    have h1 : deriv Hx t = Real.exp t := by rw [(Hx_ev_exp ht).deriv_eq, Real.deriv_exp]
    have h2 : deriv W t = 0 := by
      rw [(W_ev_zero_left (by linarith : t < 3)).deriv_eq, deriv_zero_fun]
    simp only [Hc', h1, h2, mul_zero, add_zero]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ht.le
  · intro t ht
    have h1 : deriv Hx t = 0 := by
      rw [(Hx_ev_zero (by linarith : 2 < t)).deriv_eq, deriv_zero_fun]
    have h2 : deriv W t = 0 := by rw [(W_ev_zero_right ht).deriv_eq, deriv_zero_fun]
    simp [Hc', h1, h2]

/-! The test function `f ∈ C_c^∞(ℝ^1_+)` -/

lemma fE_contDiff (c : ℝ) : ContDiff ℝ ∞ (fE c) :=
  (Fc_contDiff c).comp (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).contDiff

lemma fE_hasCompactSupport (c : ℝ) : HasCompactSupport (fE c) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E1) 6)
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  rw [norm_E1] at hx
  show Fc c (x 0) = 0
  apply Fc_eq_zero
  rcases lt_or_ge (x 0) 0 with h | h
  · left
    rw [abs_of_neg h] at hx
    linarith
  · right
    rw [abs_of_nonneg h] at hx
    linarith

lemma fE_tsupport (c : ℝ) : tsupport (fE c) ⊆ {x : E1 | 0 < x ⟨0, Nat.one_pos⟩} := by
  have hcl : IsClosed {x : E1 | 1 ≤ x 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).continuous
  have hsub : Function.support (fE c) ⊆ {x : E1 | 1 ≤ x 0} := by
    intro x hx
    by_contra h
    simp only [Set.mem_ofPred_eq, not_le] at h
    exact hx (Fc_eq_zero (Or.inl h))
  intro x hx
  have h1 : 1 ≤ x 0 := closure_minimal hsub hcl hx
  show 0 < x 0
  linarith

/-! `C f = H` -/

lemma resolvent_fE (c : ℝ) (x : E1) :
    OMA.S_mo_389420.resolvent 1 (toSchwartz (fE c) (fE_contDiff c) (fE_hasCompactSupport c)) x =
      (Hc c (x 0) : ℂ) := by
  set φ := toSchwartz (fE c) (fE_contDiff c) (fE_hasCompactSupport c) with hφdef
  set Ψ := OMA.S_mo_389420.resolvent 1 φ with hΨdef
  have hspec := resolvent_spec 1 φ
  have hlap : ∀ y, (∂_{e0} (∂_{e0} Ψ)) y = Ψ y - φ y := by
    intro y
    rw [← laplacian_E1]
    have := congrArg (fun F : 𝓢(E1, ℂ) ↦ F y) hspec
    simp only [sub_apply] at this
    rw [← this]
    ring
  have hφ : ∀ t : ℝ, φ (t • e0) = (Fc c t : ℂ) := by
    intro t
    show ((fE c (t • e0) : ℝ) : ℂ) = _
    simp only [fE]
    rw [smul_e0_apply]
  obtain ⟨M1, hM1⟩ := Hc_bdd c
  obtain ⟨M2, hM2⟩ := Hc'_bdd c
  let D : ℝ → ℂ := fun t ↦ Ψ (t • e0) - (Hc c t : ℂ)
  let D' : ℝ → ℂ := fun t ↦ (∂_{e0} Ψ) (t • e0) - (Hc' c t : ℂ)
  have hD : ∀ t, HasDerivAt D (D' t) t := fun t ↦
    (line_hasDerivAt Ψ t).sub (Hc_hasDerivAt c t).ofReal_comp
  have hD' : ∀ t, HasDerivAt D' (D t) t := by
    intro t
    have := (line_hasDerivAt (∂_{e0} Ψ) t).sub (Hc'_hasDerivAt c t).ofReal_comp
    have heq : (∂_{e0} (∂_{e0} Ψ)) (t • e0) - ((Hc'' c t : ℝ) : ℂ) = D t := by
      simp only [D]
      rw [hlap, hφ, Hc''_eq]
      push_cast
      ring
    rw [heq] at this
    exact this
  have hBD : ∀ t, ‖D t‖ ≤ SchwartzMap.seminorm ℝ 0 0 Ψ + M1 := by
    intro t
    refine (norm_sub_le _ _).trans (add_le_add (SchwartzMap.norm_le_seminorm ℝ Ψ _) ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hM1 t
  have hBD' : ∀ t, ‖D' t‖ ≤ SchwartzMap.seminorm ℝ 0 0 (∂_{e0} Ψ) + M2 := by
    intro t
    refine (norm_sub_le _ _).trans
      (add_le_add (SchwartzMap.norm_le_seminorm ℝ (∂_{e0} Ψ) _) ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hM2 t
  have h0 := ode_unique D D' hD hD' _ _ hBD hBD' (x 0)
  have hx : Ψ x = Ψ ((x 0) • e0) := by rw [← eq_smul_e0 x]
  rw [hx]
  exact sub_eq_zero.mp h0

/-! The pairing -/

lemma integral_E1 (G : ℝ → ℝ) : ∫ x : E1, G (x 0) = ∫ t : ℝ, G t := by
  have h1 := (PiLp.volume_preserving_toLp (Fin 1)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding (fun x : E1 ↦ G (x 0))
  rw [← h1]
  have h2 := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding G
  rw [← h2]
  rfl

lemma reflect_apply (x : E1) : (reflect Nat.one_pos x) 0 = -(x 0) := by
  simp [reflect]

lemma Q_eq (c : ℝ) :
    ∫ x, (OMA.S_mo_389420.resolvent 1
        (toSchwartz (fE c) (fE_contDiff c) (fE_hasCompactSupport c)) x).re *
        weight 1 x * fE c (reflect Nat.one_pos x) =
      ∫ y : ℝ, Real.exp (-y) * (1 + |y|) * Fc c y := by
  have hfun : (fun x : E1 ↦
      (OMA.S_mo_389420.resolvent 1
        (toSchwartz (fE c) (fE_contDiff c) (fE_hasCompactSupport c)) x).re *
        weight 1 x * fE c (reflect Nat.one_pos x)) =
      fun x ↦ Hc c (x 0) * (1 + |x 0|) * Fc c (-(x 0)) := by
    funext x
    rw [resolvent_fE, Complex.ofReal_re]
    simp only [weight, Real.rpow_one, norm_E1]
    rw [show fE c (reflect Nat.one_pos x) = Fc c ((reflect Nat.one_pos x) 0) from rfl,
      reflect_apply]
  rw [hfun, integral_E1 (fun t ↦ Hc c t * (1 + |t|) * Fc c (-t)), ← integral_neg_eq_self]
  congr 1
  funext y
  simp only [neg_neg, abs_neg]
  rcases lt_or_ge y 1 with hy | hy
  · rw [Fc_eq_zero (Or.inl hy)]
    ring
  · rw [Hc_eq_exp (by linarith : -y ≤ 1)]

lemma hcs_of {F : ℝ → ℝ} (a b : ℝ) (hF : ∀ y, y < a ∨ b < y → F y = 0) :
    HasCompactSupport (fun y : ℝ ↦ Real.exp (-y) * (1 + |y|) * F y) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := a) (b := b))
  intro y hy
  simp only [Set.mem_Icc, not_and_or, not_le] at hy
  rw [hF y hy]
  ring

lemma int_of {F : ℝ → ℝ} (hc : Continuous F) (a b : ℝ) (hF : ∀ y, y < a ∨ b < y → F y = 0) :
    Integrable (fun y : ℝ ↦ Real.exp (-y) * (1 + |y|) * F y) := by
  apply Continuous.integrable_of_hasCompactSupport _ (hcs_of a b hF)
  fun_prop

lemma Fx_zero' (y : ℝ) (hy : y < 1 ∨ 2 < y) : Fx y = 0 := by
  rcases hy with hy | hy
  · exact Fx_eq_zero_left hy
  · exact Fx_eq_zero_right hy

lemma Fw_zero' (y : ℝ) (hy : y < 3 ∨ 6 < y) : Fw y = 0 := by
  rcases hy with hy | hy
  · exact Fw_eq_zero_left hy
  · exact Fw_eq_zero_right hy

lemma Q_split (c : ℝ) :
    ∫ y : ℝ, Real.exp (-y) * (1 + |y|) * Fc c y =
      (∫ y : ℝ, Real.exp (-y) * (1 + |y|) * Fx y) +
        c * ∫ y : ℝ, Real.exp (-y) * (1 + |y|) * Fw y := by
  have h1 := int_of Fx_contDiff.continuous 1 2 Fx_zero'
  have h2 := (int_of Fw_contDiff.continuous 3 6 Fw_zero').const_mul c
  rw [← integral_const_mul, ← integral_add h1 h2]
  congr 1
  funext y
  simp only [Fc]
  ring

/-! `B > 0` -/

noncomputable def Φ (y : ℝ) : ℝ :=
  Real.exp (-y) * (1 + y) * deriv W y + y * Real.exp (-y) * W y

noncomputable def Φ' (y : ℝ) : ℝ :=
  Real.exp (-y) * (1 + y) * deriv (deriv W) y - (y - 1) * Real.exp (-y) * W y

lemma Φ_hasDerivAt (y : ℝ) : HasDerivAt Φ (Φ' y) y := by
  have hexp : HasDerivAt (fun y ↦ Real.exp (-y)) (-Real.exp (-y)) y := by
    simpa using ((hasDerivAt_id y).neg).exp
  have hW : HasDerivAt W (deriv W y) y := ((cd_diff W_contDiff) y).hasDerivAt
  have hW' : HasDerivAt (deriv W) (deriv (deriv W) y) y :=
    ((cd_diff (cd_deriv W_contDiff)) y).hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 y := (hasDerivAt_id' y).const_add 1
  have := ((hexp.mul h1).mul hW').add (((hasDerivAt_id' y).mul hexp).mul hW)
  have h2 := this.congr_deriv (show _ = Φ' y by simp only [Pi.mul_apply, Φ']; ring)
  exact h2

lemma Φ'_continuous : Continuous Φ' := by
  have h1 := (cd_deriv (cd_deriv W_contDiff)).continuous
  have h2 := W_contDiff.continuous
  unfold Φ'
  fun_prop

lemma W_deriv_zero_left {t : ℝ} (ht : t < 3) : deriv W t = 0 := by
  rw [(W_ev_zero_left ht).deriv_eq, deriv_zero_fun]

lemma W_deriv_zero_right {t : ℝ} (ht : 6 < t) : deriv W t = 0 := by
  rw [(W_ev_zero_right ht).deriv_eq, deriv_zero_fun]

lemma bump_integral_pos : 0 < ∫ y in (2:ℝ)..7, bump y := by
  have hc : Continuous bump := bump_contDiff.continuous
  have hi : ∀ a b : ℝ, IntervalIntegrable bump volume a b := fun a b ↦ hc.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 2 3) (hi 3 7),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 3 6) (hi 6 7)]
  have h1 : 0 ≤ ∫ y in (2:ℝ)..3, bump y :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ ↦ bump_nonneg u)
  have h2 : 0 < ∫ y in (3:ℝ)..6, bump y :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hi 3 6)
      (fun u hu ↦ bump_pos hu.1 hu.2) (by norm_num)
  have h3 : 0 ≤ ∫ y in (6:ℝ)..7, bump y :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ ↦ bump_nonneg u)
  linarith

lemma B_pos : 0 < ∫ y : ℝ, Real.exp (-y) * (1 + |y|) * Fw y := by
  have hzero : ∀ y, y ∉ Set.Ioc (2:ℝ) 7 → Real.exp (-y) * (1 + |y|) * Fw y = 0 := by
    intro y hy
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
    rcases hy with hy | hy
    · rw [Fw_eq_zero_left (by linarith)]
      ring
    · rw [Fw_eq_zero_right (by linarith)]
      ring
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hcongr : Set.EqOn (fun y : ℝ ↦ Real.exp (-y) * (1 + |y|) * Fw y)
      (fun y ↦ 2 * bump y - Φ' y) (Set.uIcc 2 7) := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have hE : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add]
      simp
    simp only [Fw, Φ', W, abs_of_nonneg (by linarith [hy.1] : (0:ℝ) ≤ y)]
    linear_combination (2 * bump y) * hE
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub
      ((bump_contDiff.continuous.const_mul 2).intervalIntegrable _ _)
      (Φ'_continuous.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ Φ_hasDerivAt y)
      (Φ'_continuous.intervalIntegrable _ _)]
  have hΦ7 : Φ 7 = 0 := by
    simp [Φ, W, W_deriv_zero_right (by norm_num : (6:ℝ) < 7),
      bump_eq_zero_right (by norm_num : (6:ℝ) ≤ 7)]
  have hΦ2 : Φ 2 = 0 := by
    simp [Φ, W, W_deriv_zero_left (by norm_num : (2:ℝ) < 3),
      bump_eq_zero_left (by norm_num : (2:ℝ) ≤ 3)]
  rw [hΦ7, hΦ2]
  have := bump_integral_pos
  linarith

end OMA.P_mo_389420

open OMA.P_mo_389420 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389420.main) := by
  intro h
  set A := ∫ y : ℝ, Real.exp (-y) * (1 + |y|) * Fx y with hA
  set B := ∫ y : ℝ, Real.exp (-y) * (1 + |y|) * Fw y with hB
  have hBpos : 0 < B := B_pos
  have key := h 1 Nat.one_pos 1 (fE (-(|A| + 1) / B)) (fE_contDiff _)
    (fE_hasCompactSupport _) (fE_tsupport _)
  rw [Q_eq, Q_split] at key
  have hcB : (-(|A| + 1) / B) * B = -(|A| + 1) := by field_simp
  rw [hcB] at key
  have := le_abs_self A
  linarith
