import OMAStatements.S_mo_299041

open MeasureTheory Filter Topology
open OMA.S_mo_299041

noncomputable section

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma mo_pair_integrable {μ : Measure E} {B : E → E →L[ℝ] ℝ}
    (hB : Continuous B) {C : ℝ} (hC : ∀ x, ‖B x‖ ≤ C)
    {v : E → E} (hv : Integrable v μ) :
    Integrable (fun x => B x (v x)) μ := by
  apply (hv.norm.const_mul C).mono'
  · exact (continuous_fst.clm_apply continuous_snd :
      Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2)).comp_aestronglyMeasurable
        (hB.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  · exact ae_of_all _ fun x => (B x).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

lemma mo_pair_bound {μ : Measure E} {B : E → E →L[ℝ] ℝ}
    (hB : Continuous B) {C : ℝ} (hC : ∀ x, ‖B x‖ ≤ C)
    {v : E → E} (hv : Integrable v μ) :
    ‖∫ x, B x (v x) ∂μ‖ ≤ C * ∫ x, ‖v x‖ ∂μ := by
  calc
    _ ≤ ∫ x, ‖B x (v x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * ‖v x‖ ∂μ :=
      integral_mono ((mo_pair_integrable hB hC hv).norm) (hv.norm.const_mul C)
        (fun x => ((B x).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)))
    _ = _ := integral_const_mul _ _

end Pairing

lemma mo_global_bound {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] {f : X → V}
    (hf : Continuous f) (hc : HasCompactSupport f) : ∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hc.image hf.norm).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

section DirectionalDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma mo_deriv_cont {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Continuous (fderiv ℝ f) :=
  (hf.fderiv_right (m := 0) (by simp)).continuous

lemma mo_dir_smooth {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a : E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x a) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma mo_dir_compact {f : E → ℝ} (h : HasCompactSupport f) (a : E) :
    HasCompactSupport (fun x => fderiv ℝ f x a) :=
  (h.fderiv ℝ).comp_left (g := fun D : E →L[ℝ] ℝ => D a) rfl

lemma mo_second {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a b x : E) :
    fderiv ℝ (fun y => fderiv ℝ f y a) x b =
      fderiv ℝ (fun y => fderiv ℝ f y b) x a := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)).differentiableAt
  rw [fderiv_clm_apply hd (differentiableAt_const a),
      fderiv_clm_apply hd (differentiableAt_const b)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eq b a

end DirectionalDerivatives

section Cancellation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E}

lemma mo_ibp {f g : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (a : E) :
    (∫ x, f x * fderiv ℝ g x a ∂μ) = -(∫ x, fderiv ℝ f x a * g x ∂μ) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((mo_dir_smooth hf a).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hgc.mul_left)
  · exact (hf.continuous.mul (mo_dir_smooth hg a).continuous).integrable_of_hasCompactSupport
      (hfc.mul_right)
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (hfc.mul_right)
  · exact fun x _ => (hf.differentiable (by simp)).differentiableAt
  · exact fun x _ => (hg.differentiable (by simp)).differentiableAt

lemma mo_skew_integrals {φ θ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ)
    (hφΩ : tsupport φ ⊆ Ω) (a b : E) :
    (∫ x in Ω, fderiv ℝ φ x a * fderiv ℝ θ x b ∂μ) =
      (∫ x in Ω, fderiv ℝ φ x b * fderiv ℝ θ x a ∂μ) := by
  have hz : ∀ x ∉ Ω, fderiv ℝ φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hm => hx (hφΩ (tsupport_fderiv_subset ℝ hm)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz x hx]; simp),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz x hx]; simp)]
  rw [mo_ibp (mo_dir_smooth hφ a) hθ (mo_dir_compact hφc a) hθc b,
    mo_ibp (mo_dir_smooth hφ b) hθ (mo_dir_compact hφc b) hθc a]
  simp only [mo_second hφ a b]

end Cancellation

section LogarithmicProfile

variable {E : Type*} [NormedAddCommGroup E]

def mo_log_arg (c : E) (k : ℕ) (x : E) : ℝ :=
  Real.exp (-(k : ℝ)) + ‖x - c‖ ^ 2

def mo_log_profile (c : E) (k : ℕ) (x : E) : ℝ :=
  -Real.log (mo_log_arg c k x)

lemma mo_log_arg_pos (c : E) (k : ℕ) (x : E) : 0 < mo_log_arg c k x := by
  unfold mo_log_arg
  positivity

variable [InnerProductSpace ℝ E]

lemma mo_log_smooth (c : E) (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (mo_log_profile c k) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (mo_log_arg c k) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (((Real.contDiffAt_log).2 (mo_log_arg_pos c k x).ne').comp x h.contDiffAt).neg

lemma mo_log_deriv_bound (c : E) (k : ℕ) (x : E) :
    ‖x - c‖ * ‖fderiv ℝ (mo_log_profile c k) x‖ ≤ 2 := by
  have hsub : HasFDerivAt (fun y : E => y - c) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
  have harg : HasFDerivAt (mo_log_arg c k) ((2 : ℝ) • innerSL ℝ (x - c)) x := by
    have hh := (hasFDerivAt_const (𝕜 := ℝ) (Real.exp (-(k : ℝ))) x).add hsub.norm_sq
    change HasFDerivAt ((fun _ : E => Real.exp (-(k : ℝ))) + fun y => ‖y - c‖ ^ 2) _ x
    simpa [two_smul] using hh
  have hh : HasFDerivAt (mo_log_profile c k)
      (-((mo_log_arg c k x)⁻¹ • ((2 : ℝ) • innerSL ℝ (x - c)))) x :=
    ((Real.hasDerivAt_log (mo_log_arg_pos c k x).ne').comp_hasFDerivAt x harg).neg
  rw [hh.fderiv, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (mo_log_arg_pos c k x)), show ‖(2 : ℝ)‖ = 2 by norm_num,
    innerSL_apply_norm]
  calc
    ‖x - c‖ * ((mo_log_arg c k x)⁻¹ * (2 * ‖x - c‖)) =
        2 * (‖x - c‖ ^ 2 / mo_log_arg c k x) := by ring
    _ ≤ 2 := by
      have hh' : ‖x - c‖ ^ 2 / mo_log_arg c k x ≤ 1 :=
        (div_le_one (mo_log_arg_pos c k x)).2
          (le_add_of_nonneg_left (Real.exp_pos _).le)
      linarith

variable [FiniteDimensional ℝ E]

-- The cutoff logarithm has a uniformly bounded radius times derivative.
lemma mo_profile {c : E} (κ : ContDiffBump c) :
    ∃ (f : ℕ → E → ℝ) (M : ℝ), 0 ≤ M ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k)) ∧
      (∀ k, tsupport (f k) ⊆ tsupport (κ : E → ℝ)) ∧
      (∀ k, f k c = k) ∧
      (∀ k x, ‖x - c‖ * ‖fderiv ℝ (f k) x‖ ≤ M) := by
  let f (k : ℕ) (x : E) := κ x * mo_log_profile c k x
  have hs (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f k) := κ.contDiff.mul (mo_log_smooth c k)
  obtain ⟨D, hD, hDb⟩ := mo_global_bound
    ((κ.contDiff (n := ⊤)).fderiv_right (m := 0) (by simp)).continuous (κ.hasCompactSupport.fderiv ℝ)
  let L : ℝ := |Real.log (κ.rIn ^ 2)| + |Real.log (1 + κ.rOut ^ 2)|
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hR : 0 < κ.rOut := κ.rIn_pos.trans κ.rIn_lt_rOut
  refine ⟨f, κ.rOut * (L * D) + 2, by positivity, hs, ?_, ?_, ?_⟩
  · intro k
    exact closure_mono (fun x hx => by
      apply Function.mem_support.mpr
      intro hx'
      exact (Function.mem_support.mp hx) (by simp [f, hx']))
  · intro k
    have hc : κ c = 1 := κ.one_of_mem_closedBall (Metric.mem_closedBall_self κ.rIn_pos.le)
    simp [f, hc, mo_log_profile, mo_log_arg, Real.log_exp]
  · intro k x
    have hκ (y : E) : DifferentiableAt ℝ (κ : E → ℝ) y :=
      (κ.contDiff (n := ⊤) |>.differentiable (by simp)).differentiableAt
    have hℓ : DifferentiableAt ℝ (mo_log_profile c k) x :=
      ((mo_log_smooth c k).differentiable (by simp)).differentiableAt
    have hbump : ‖x - c‖ * (‖mo_log_profile c k x‖ * ‖fderiv ℝ κ x‖) ≤
        κ.rOut * (L * D) := by
      by_cases h0 : fderiv ℝ (κ : E → ℝ) x = 0
      · simp [h0, mul_nonneg hR.le (mul_nonneg hL hD)]
      have hout : ‖x - c‖ ≤ κ.rOut := by
        have hx : x ∈ tsupport (fderiv ℝ (κ : E → ℝ)) :=
          subset_tsupport _ (Function.mem_support.mpr h0)
        have hx' := tsupport_fderiv_subset ℝ hx
        rw [κ.tsupport_eq] at hx'
        exact (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx')
      have hin : κ.rIn ≤ ‖x - c‖ := by
        by_contra! h
        have he : (κ : E → ℝ) =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball c κ.rIn by
            rwa [Metric.mem_ball, dist_eq_norm])] with y hy
          exact κ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
        exact h0 (by simp only [he.fderiv_eq, fderiv_fun_const, Pi.zero_apply])
      have harglo : κ.rIn ^ 2 ≤ mo_log_arg c k x := by
        unfold mo_log_arg
        nlinarith [κ.rIn_pos, Real.exp_pos (-(k : ℝ)), norm_nonneg (x - c)]
      have hargup : mo_log_arg c k x ≤ 1 + κ.rOut ^ 2 := by
        have hexp : Real.exp (-(k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg k))
        unfold mo_log_arg
        nlinarith [norm_nonneg (x - c)]
      have hloglo := Real.log_le_log (sq_pos_of_pos κ.rIn_pos) harglo
      have hlogup := Real.log_le_log (mo_log_arg_pos c k x) hargup
      have habs : ‖mo_log_profile c k x‖ ≤ L := by
        rw [mo_log_profile, norm_neg, Real.norm_eq_abs]
        apply abs_le.mpr
        dsimp [L]
        constructor
        · linarith [neg_abs_le (Real.log (κ.rIn ^ 2)), abs_nonneg (Real.log (1 + κ.rOut ^ 2))]
        · linarith [le_abs_self (Real.log (1 + κ.rOut ^ 2)), abs_nonneg (Real.log (κ.rIn ^ 2))]
      exact mul_le_mul hout (mul_le_mul habs (hDb x) (norm_nonneg _) hL)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hR.le
    have hsmall : ‖x - c‖ * (‖κ x‖ * ‖fderiv ℝ (mo_log_profile c k) x‖) ≤ 2 := by
      have hκ1 : ‖κ x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg κ.nonneg]
        exact κ.le_one
      calc
        _ ≤ ‖x - c‖ * (1 * ‖fderiv ℝ (mo_log_profile c k) x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ1 (norm_nonneg _))
            (norm_nonneg _)
        _ ≤ 2 := by simpa only [one_mul] using mo_log_deriv_bound c k x
    change ‖x - c‖ * ‖fderiv ℝ (fun y => κ y * mo_log_profile c k y) x‖ ≤ _
    rw [fderiv_fun_mul (hκ x) hℓ]
    calc
      _ ≤ ‖x - c‖ * (‖κ x • fderiv ℝ (mo_log_profile c k) x‖ +
          ‖mo_log_profile c k x • fderiv ℝ (κ : E → ℝ) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ _ := by
        rw [norm_smul, norm_smul, mul_add]
        linarith

end LogarithmicProfile
section Transfer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

-- This field pairs to zero with gradients of compactly supported smooth functions.
def mo_skew (θ : V → ℝ) (a b : V) (x : V) : V →L[ℝ] ℝ :=
  (fderiv ℝ θ x b) • innerSL ℝ a - (fderiv ℝ θ x a) • innerSL ℝ b

lemma mo_skew_smooth {θ : V → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (a b : V) :
    Continuous (mo_skew θ a b) :=
  ((mo_dir_smooth hθ b).continuous.smul continuous_const).sub
    ((mo_dir_smooth hθ a).continuous.smul continuous_const)

lemma mo_skew_bounded {θ : V → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθc : HasCompactSupport θ) (a b : V) :
    ∃ C ≥ 0, ∀ x, ‖mo_skew θ a b x‖ ≤ C := by
  apply mo_global_bound (mo_skew_smooth hθ a b)
  exact (hθc.fderiv ℝ).comp_left
    (g := fun D : V →L[ℝ] ℝ => D b • innerSL ℝ a - D a • innerSL ℝ b) (by simp)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

lemma mo_gradient_integrable {μ : Measure V} [IsFiniteMeasureOnCompacts μ]
    {φ : V → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    Integrable (gradient φ) μ := by
  have heq : gradient φ = fun x => (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ φ x) := by
    funext x
    exact ((hφ.differentiable (by simp) x).hasFDerivAt.hasGradientAt).gradient
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ V).symm.continuous.comp
    (mo_deriv_cont hφ)).integrable_of_hasCompactSupport
    ((hφc.fderiv ℝ).comp_left (map_zero _))

lemma mo_skew_grad {μ : Measure V} [μ.IsAddHaarMeasure] {Ω : Set V}
    {φ θ : V → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (a b : V) :
    (∫ x in Ω, mo_skew θ a b x (gradient φ x) ∂μ) = 0 := by
  have h1 : Integrable (fun x => fderiv ℝ θ x b * fderiv ℝ φ x a) (μ.restrict Ω) :=
    (((mo_dir_smooth hθ b).continuous.mul (mo_dir_smooth hφ a).continuous).integrable_of_hasCompactSupport
      (mo_dir_compact hφc a).mul_left).integrableOn
  have h2 : Integrable (fun x => fderiv ℝ θ x a * fderiv ℝ φ x b) (μ.restrict Ω) :=
    (((mo_dir_smooth hθ a).continuous.mul (mo_dir_smooth hφ b).continuous).integrable_of_hasCompactSupport
      (mo_dir_compact hφc b).mul_left).integrableOn
  have hg (v x : V) : inner ℝ v (gradient φ x) = fderiv ℝ φ x v := by
    rw [real_inner_comm, inner_gradient_left]
  simp only [mo_skew, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, innerSL_apply_apply, hg]
  rw [integral_sub h1 h2, sub_eq_zero]
  simpa only [mul_comm] using (mo_skew_integrals (μ := μ) hφ hφc hθ hθc hφΩ a b)

lemma mo_limit_pair_zero {μ : Measure V} {v : V → V} (hv : Integrable v μ)
    {w : ℕ → V → V} (hw : ∀ k, Integrable (w k) μ)
    (hlim : Tendsto (fun k => ∫⁻ x, ‖w k x - v x‖ₑ ∂μ) atTop (𝓝 0))
    {B : V → V →L[ℝ] ℝ} (hB : Continuous B) {C : ℝ} (hC : ∀ x, ‖B x‖ ≤ C)
    (hz : ∀ k, (∫ x, B x (w k x) ∂μ) = 0) :
    (∫ x, B x (v x) ∂μ) = 0 := by
  have ht := (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp hlim
  have ht' : Tendsto (fun k => C * ∫ x, ‖w k x - v x‖ ∂μ) atTop (𝓝 0) := by
    have he (k : ℕ) : (∫ x, ‖w k x - v x‖ ∂μ) =
        (∫⁻ x, ‖w k x - v x‖ₑ ∂μ).toReal :=
      integral_norm_eq_lintegral_enorm ((hw k).sub hv).aestronglyMeasurable
    simp only [he]
    simpa only [Function.comp_def, ENNReal.toReal_zero, mul_zero] using ht.const_mul C
  have hi := mo_pair_integrable hB hC hv
  have hb (k : ℕ) : ‖∫ x, B x (v x) ∂μ‖ ≤ C * ∫ x, ‖w k x - v x‖ ∂μ := by
    have hh := mo_pair_bound hB hC ((hw k).sub hv)
    simp only [Pi.sub_apply, map_sub, integral_sub (mo_pair_integrable hB hC (hw k)) hi,
      hz k, zero_sub, norm_neg] at hh
    exact hh
  have hh := le_of_tendsto_of_tendsto' tendsto_const_nhds ht' hb
  exact norm_le_zero_iff.mp hh

lemma mo_skew_w110 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {u Du}
    (hu : MemW110 Ω u Du) {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (a b : EuclideanSpace ℝ (Fin n)) :
    (∫ x in Ω, mo_skew θ a b x (Du x)) = 0 := by
  obtain ⟨_, hDu, φ, hφ, _, hlim⟩ := hu
  obtain ⟨C, _, hC⟩ := mo_skew_bounded hθ hθc a b
  exact mo_limit_pair_zero hDu
    (fun k => (mo_gradient_integrable (μ := volume) (hφ k).1 (hφ k).2.1).integrableOn)
    hlim (mo_skew_smooth hθ a b) hC
    (fun k => mo_skew_grad (hφ k).1 (hφ k).2.1 (hφ k).2.2 hθ hθc a b)

end Transfer
section UniformBoundedness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def mo_l1_pair (μ : Measure V) (B : V → V →L[ℝ] ℝ)
    (hB : Continuous B) (C : ℝ) (hC : ∀ x, ‖B x‖ ≤ C) :
    Lp V 1 μ →L[ℝ] ℝ := by
  let L : Lp V 1 μ →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∫ x, B x (v x) ∂μ
      map_add' := fun v w => by
        calc
          _ = ∫ x, (B x (v x) + B x (w x)) ∂μ := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add v w] with x hx
            rw [hx, Pi.add_apply, map_add]
          _ = _ := integral_add
            (mo_pair_integrable hB hC (L1.integrable_coeFn v))
            (mo_pair_integrable hB hC (L1.integrable_coeFn w))
      map_smul' := fun t v => by
        calc
          _ = ∫ x, t • B x (v x) ∂μ := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_smul t v] with x hx
            rw [hx, Pi.smul_apply, map_smul]
          _ = _ := integral_smul t _ }
  apply L.mkContinuous C
  intro v
  change ‖∫ x, B x (v x) ∂μ‖ ≤ C * ‖v‖
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm
    (L1.integrable_coeFn v).aestronglyMeasurable]
  exact mo_pair_bound hB hC (L1.integrable_coeFn v)

lemma mo_l1_pair_apply (μ : Measure V) (B : V → V →L[ℝ] ℝ)
    (hB : Continuous B) (C : ℝ) (hC : ∀ x, ‖B x‖ ≤ C) (v : Lp V 1 μ) :
    mo_l1_pair μ B hB C hC v = ∫ x, B x (v x) ∂μ := rfl

-- A constant unit vector on a small ball tests the operator norm.
lemma mo_pointwise_from_opNorm {μ : Measure V} [μ.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsOpen Ω) {z a : V} (hz : z ∈ Ω) (ha : ‖a‖ = 1)
    {B : V → V →L[ℝ] ℝ} (hB : Continuous B) {C K : ℝ} (hC : ∀ x, ‖B x‖ ≤ C)
    (hb : ‖mo_l1_pair (μ.restrict Ω) B hB C hC‖ ≤ K) : B z a ≤ K := by
  by_contra! h
  let m := (B z a + K) / 2
  have hm : K < m := by dsimp [m]; linarith
  have hopen : IsOpen (Ω ∩ {x | m < B x a}) :=
    hΩ.inter (isOpen_lt continuous_const (hB.clm_apply continuous_const))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z ⟨hz, by dsimp [m]; linarith⟩
  let A := Metric.ball z r
  let ν := μ.restrict Ω
  have hAΩ : A ⊆ Ω := fun x hx => (hball hx).1
  have hAm : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hmeasure : ν A = μ A :=
    (Measure.restrict_apply hAm).trans (congrArg μ (Set.inter_eq_left.mpr hAΩ))
  have hfin : ν A ≠ ⊤ := by
    rw [hmeasure]
    exact measure_ball_lt_top.ne
  have hpos : 0 < (ν A).toReal := ENNReal.toReal_pos (by
    rw [hmeasure]; exact (Metric.measure_ball_pos μ z hr).ne') hfin
  haveI : IsFiniteMeasure (ν.restrict A) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hfin⟩
  let v : V → V := A.indicator (fun _ => a)
  have hv : Integrable v ν := (integrable_indicator_iff hAm).mpr (integrable_const a)
  let p := (memLp_one_iff_integrable.mpr hv).toLp v
  have hp : (⇑p : V → V) =ᵐ[ν] v := MemLp.coeFn_toLp _
  have hpn : ‖p‖ = (ν A).toReal := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm (L1.integrable_coeFn p).aestronglyMeasurable]
    calc
      _ = ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂ν := by
        apply integral_congr_ae
        filter_upwards [hp] with x hx
        by_cases hxA : x ∈ A <;> simp [hx, v, hxA, ha]
      _ = _ := by rw [integral_indicator hAm, setIntegral_const]; simp [Measure.real]
  have hlow : m * (ν A).toReal ≤ mo_l1_pair ν B hB C hC p := by
    have hcomp : Integrable (A.indicator (fun _ => m)) ν := (integrable_indicator_iff hAm).mpr (integrable_const m)
    have hi := mo_pair_integrable hB hC hv
    have hh := integral_mono hcomp hi (fun x => by
      by_cases hx : x ∈ A
      · simpa [v, hx] using (hball hx).2.le
      · simp [v, hx])
    rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_comm] at hh
    rw [mo_l1_pair_apply]
    exact hh.trans_eq (integral_congr_ae (hp.mono fun x hx => congrArg (B x) hx.symm))
  have hu := (mo_l1_pair ν B hB C hC).le_opNorm p
  have hu' : mo_l1_pair ν B hB C hC p ≤ K * (ν A).toReal := by
    refine (le_abs_self _).trans (hu.trans ?_)
    rw [hpn]
    exact mul_le_mul_of_nonneg_right hb hpos.le
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hm hpos)) (hlow.trans hu')

end UniformBoundedness
section CoordinateTests

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def mo_coord_test (c a : V) (f : V → ℝ) (x : V) : ℝ :=
  innerSL ℝ a (x - c) * f x

lemma mo_coord_contDiff (c a : V) {f : V → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (mo_coord_test c a f) :=
  (((innerSL ℝ a).contDiff.comp (contDiff_id.sub contDiff_const))).mul hf

lemma mo_coord_support (c a : V) (f : V → ℝ) :
    tsupport (mo_coord_test c a f) ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  apply Function.mem_support.mpr
  intro hz
  exact (Function.mem_support.mp hx) (by simp [mo_coord_test, hz])

lemma mo_coord_deriv (c a : V) {f : V → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : V) :
    fderiv ℝ (mo_coord_test c a f) x =
      f x • innerSL ℝ a + (innerSL ℝ a (x - c)) • fderiv ℝ f x := by
  have hl : HasFDerivAt (fun y => innerSL ℝ a (y - c)) (innerSL ℝ a) x := by
    simpa only [map_sub] using ((innerSL ℝ a).hasFDerivAt (x := x)).sub_const (innerSL ℝ a c)
  have hd := (hf.differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ ((fun y => innerSL ℝ a (y - c)) * f) x = _
  simpa only [add_comm] using (hl.mul hd).fderiv

lemma mo_test_difference (c a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hba : innerSL ℝ b a = 0) {f : V → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {M : ℝ} (hM : ∀ x, ‖x - c‖ * ‖fderiv ℝ f x‖ ≤ M) (x : V) :
    ‖fderiv ℝ (mo_coord_test c a f) x - mo_skew (mo_coord_test c b f) a b x‖ ≤ 3 * M := by
  let A := innerSL ℝ a
  let B := innerSL ℝ b
  let D := fderiv ℝ f x
  have ha' : ‖A‖ = 1 := by change ‖innerSL ℝ a‖ = _; rw [innerSL_apply_norm, ha]
  have hb' : ‖B‖ = 1 := by change ‖innerSL ℝ b‖ = _; rw [innerSL_apply_norm, hb]
  have hbb : B b = 1 := by
    rw [show B b = inner ℝ b b from rfl, real_inner_self_eq_norm_sq, hb, one_pow]
  have hid : fderiv ℝ (mo_coord_test c a f) x - mo_skew (mo_coord_test c b f) a b x =
      A (x - c) • D - (B (x - c) * D b) • A + (B (x - c) * D a) • B := by
    rw [mo_skew, mo_coord_deriv c a hf, mo_coord_deriv c b hf]
    ext v
    change ((f x • A + A (x - c) • D) -
        ((f x • B + B (x - c) • D) b • A - (f x • B + B (x - c) • D) a • B)) v = _
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hbb, show B a = 0 from hba]
    ring
  have hA : ‖A (x - c)‖ ≤ ‖x - c‖ := by simpa only [ha', one_mul] using A.le_opNorm (x - c)
  have hB : ‖B (x - c)‖ ≤ ‖x - c‖ := by simpa only [hb', one_mul] using B.le_opNorm (x - c)
  have hDa : ‖D a‖ ≤ ‖D‖ := by simpa only [ha, mul_one] using D.le_opNorm a
  have hDb : ‖D b‖ ≤ ‖D‖ := by simpa only [hb, mul_one] using D.le_opNorm b
  have h1 : ‖A (x - c) • D‖ ≤ M := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans (hM x)
  have h2 : ‖(B (x - c) * D b) • A‖ ≤ M := by
    rw [norm_smul, norm_mul, ha', mul_one]
    exact (mul_le_mul hB hDb (norm_nonneg _) (norm_nonneg _)).trans (hM x)
  have h3 : ‖(B (x - c) * D a) • B‖ ≤ M := by
    rw [norm_smul, norm_mul, hb', mul_one]
    exact (mul_le_mul hB hDa (norm_nonneg _) (norm_nonneg _)).trans (hM x)
  rw [hid]
  calc
    _ ≤ (‖A (x - c) • D‖ + ‖(B (x - c) * D b) • A‖) + ‖(B (x - c) * D a) • B‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by linarith

end CoordinateTests

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_299041.main := by
  intro n hn Ω hΩ hcon _ _
  let V := EuclideanSpace ℝ (Fin n)
  obtain ⟨c, hc⟩ := hcon.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ c hc
  let κ : ContDiffBump c :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hκΩ : tsupport (κ : V → ℝ) ⊆ Ω := by
    rw [κ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show κ.rOut < r by dsimp [κ]; linarith)).trans hball
  obtain ⟨f, M, _, hf, hfs, hfc, hM⟩ := mo_profile κ
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let a : V := EuclideanSpace.single i (1 : ℝ)
  let b : V := EuclideanSpace.single j (1 : ℝ)
  have ha : ‖a‖ = 1 := (EuclideanSpace.norm_single i (1 : ℝ)).trans norm_one
  have hb : ‖b‖ = 1 := (EuclideanSpace.norm_single j (1 : ℝ)).trans norm_one
  have hba : innerSL ℝ b a = 0 := by
    have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
    change inner ℝ (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) = _
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, hij, Ne.symm hij]
  let ψ := fun k => mo_coord_test c a (f k)
  let θ := fun k => mo_coord_test c b (f k)
  have hsψ (k : ℕ) : tsupport (ψ k) ⊆ tsupport (κ : V → ℝ) :=
    (mo_coord_support c a (f k)).trans (hfs k)
  have hsθ (k : ℕ) : tsupport (θ k) ⊆ tsupport (κ : V → ℝ) :=
    (mo_coord_support c b (f k)).trans (hfs k)
  have hψ (k : ℕ) : IsTestFunction Ω (ψ k) :=
    ⟨mo_coord_contDiff c a (hf k), κ.hasCompactSupport.of_isClosed_subset isClosed_closure (hsψ k),
      (hsψ k).trans hκΩ⟩
  have hθ (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (θ k) := mo_coord_contDiff c b (hf k)
  have hθc (k : ℕ) : HasCompactSupport (θ k) :=
    κ.hasCompactSupport.of_isClosed_subset isClosed_closure (hsθ k)
  let B (k : ℕ) := fderiv ℝ (ψ k)
  have hB (k : ℕ) : Continuous (B k) := mo_deriv_cont (hψ k).1
  choose C hC0 hC using fun k => mo_global_bound (hB k) ((hψ k).2.1.fderiv ℝ)
  let ν : Measure V := volume.restrict Ω
  let T (k : ℕ) := mo_l1_pair ν (B k) (hB k) (C k) (hC k)
  by_contra hno
  have hs (F : V → V) (hF : IntegrableOn F Ω) :
      ∃ (u : V → ℝ) (Du : V → V), MemW110 Ω u Du ∧ SolvesEquation Ω Du F := by
    by_contra h
    exact hno ⟨F, hF, h⟩
  -- Existence for each forcing gives a bound for that forcing across all tests.
  have hpoint (v : Lp V 1 ν) : ∃ K : ℝ, ∀ k, ‖T k v‖ ≤ K := by
    obtain ⟨u, Du, hu, he⟩ := hs (⇑v) (L1.integrable_coeFn v)
    refine ⟨(3 * M) * (∫ x, ‖Du x‖ ∂ν), fun k => ?_⟩
    let G (x : V) := B k x - mo_skew (θ k) a b x
    have hG : Continuous G := (hB k).sub (mo_skew_smooth (hθ k) a b)
    have hGb : ∀ x, ‖G x‖ ≤ 3 * M := mo_test_difference c a b ha hb hba (hf k) (hM k)
    have heq := he (ψ k) (hψ k)
    simp only [inner_gradient_right, starRingEnd_apply, star_trivial] at heq
    change (∫ x, B k x (Du x) ∂ν) = -(∫ x, B k x (v x) ∂ν) at heq
    have hzero : (∫ x, mo_skew (θ k) a b x (Du x) ∂ν) = 0 :=
      mo_skew_w110 hu (hθ k) (hθc k) a b
    have hDu : Integrable Du ν := hu.2.1
    obtain ⟨D, _, hD⟩ := mo_skew_bounded (hθ k) (hθc k) a b
    have hrest : (∫ x, G x (Du x) ∂ν) = ∫ x, B k x (Du x) ∂ν := by
      simp only [G, ContinuousLinearMap.sub_apply]
      rw [integral_sub (mo_pair_integrable (hB k) (hC k) hDu)
        (mo_pair_integrable (mo_skew_smooth (hθ k) a b) hD hDu), hzero, sub_zero]
    change ‖mo_l1_pair ν (B k) (hB k) (C k) (hC k) v‖ ≤ _
    rw [mo_l1_pair_apply, ← norm_neg, ← heq, ← hrest]
    exact mo_pair_bound hG hGb hu.2.1
  obtain ⟨K, hK⟩ := banach_steinhaus (g := T) hpoint
  obtain ⟨k, hk⟩ := exists_nat_gt K
  have hcenter : B k c a = k := by
    change (fderiv ℝ (mo_coord_test c a (f k)) c) a = _
    rw [mo_coord_deriv c a (hf k)]
    simp [hfc k, innerSL_apply_apply, real_inner_self_eq_norm_sq, ha]
  exact (not_le_of_gt hk) (hcenter ▸ mo_pointwise_from_opNorm hΩ hc ha (hB k) (hC k) (hK k))
