import OMAStatements.S_mo_450707

namespace OMA.S_mo_450707

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

noncomputable section

private theorem norm_osc_le (t x : ℝ) : ‖osc t x‖ ≤ |t * x| := by
  unfold osc
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)).trans_eq ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private theorem norm_osc_le_two (t x : ℝ) : ‖osc t x‖ ≤ 2 := by
  unfold osc
  exact (norm_sub_le _ _).trans_eq (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)

private theorem measurable_ker (t : ℝ) : Measurable (ker t) := by
  unfold ker osc
  fun_prop

private theorem integrable_ker (t : ℝ) : IntegrableOn (ker t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun x : ℝ => |t| * x ^ (-rate)) (Ioc 0 1) := by
      apply Integrable.const_mul
      change IntegrableOn (fun x : ℝ => x ^ (-rate)) (Ioc 0 1)
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num [rate])
    refine hi.mono' (measurable_ker t).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [ker, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    calc
      _ ≤ x ^ (-(rate + 1)) * |t * x| :=
        mul_le_mul_of_nonneg_left (norm_osc_le t x) (Real.rpow_nonneg hx.1.le _)
      _ = |t| * x ^ (-rate) := by
        rw [abs_mul, abs_of_pos hx.1, mul_left_comm, show x ^ (-(rate + 1)) * x = x ^ (-(rate + 1)) * x ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hx.1]
        congr 2
        ring
  · have hi : IntegrableOn (fun x : ℝ => 2 * x ^ (-(rate + 1))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num [rate]) (by norm_num)).const_mul _
    refine hi.mono' (measurable_ker t).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hx0 : 0 ≤ x := by linarith
    rw [ker, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _), mul_comm 2]
    exact mul_le_mul_of_nonneg_left (norm_osc_le_two t x) (Real.rpow_nonneg hx0 _)

private theorem ker_scale (t c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    ker (c * t) x = (c ^ (rate + 1)) • ker t (c * x) := by
  have hOsc : osc (c * t) x = osc t (c * x) := by
    unfold osc
    rw [show c * t * x = t * (c * x) by ring]
  rw [ker, ker, hOsc, smul_smul, Real.mul_rpow hc.le hx.le, ← mul_assoc,
    ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero, one_mul]

private theorem exponent_scale (t c : ℝ) (hc : 0 < c) :
    exponent (c * t) = (c ^ rate) • exponent t := by
  have hcR : c ^ (rate + 1) * c⁻¹ = c ^ rate := by
    rw [← Real.rpow_neg_one c, ← Real.rpow_add hc]
    congr 1
    ring
  unfold exponent
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => ker_scale t c x hc hx),
    integral_smul, integral_comp_mul_left_Ioi _ _ hc, mul_zero,
    smul_smul (c ^ (rate + 1)) c⁻¹, hcR, smul_comm rate]

private theorem exponent_zero : exponent 0 = 0 := by
  simp [exponent, ker, osc]

private theorem exponent_continuousAt_zero : ContinuousAt exponent 0 := by
  rw [ContinuousAt, exponent_zero]
  let M := max ‖exponent 1‖ ‖exponent (-1)‖
  have bound (t : ℝ) : ‖exponent t‖ ≤ (|t| ^ rate) * M := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · conv_lhs => rw [show t = (-t) * (-1) by ring, exponent_scale _ _ (neg_pos.mpr ht)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ -t) _),
        abs_of_neg ht]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)
    · simp [exponent_zero, Real.zero_rpow (by norm_num [rate] : rate ≠ 0)]
    · conv_lhs => rw [← mul_one t, exponent_scale _ _ ht]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.le _), abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg ht.le _)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) bound ?_
  have h := ((Real.continuous_rpow_const (show 0 ≤ rate by norm_num [rate])).comp continuous_abs).continuousAt
    (x := (0 : ℝ))
  simpa [ContinuousAt, Function.comp_def, Real.zero_rpow (by norm_num [rate] : rate ≠ 0)] using
    h.tendsto.mul_const M

private theorem pareto_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    (∫ x, f x ∂pareto) = rate • ∫ x in Ioi 1, x ^ (-(rate + 1)) • f x := by
  have hd : Measurable (paretoPDF 1 rate) :=
    (measurable_paretoPDFReal _ _).ennreal_ofReal
  rw [pareto, paretoMeasure, integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x => (paretoPDF 1 rate x).toReal • f x) =
      (Ici (1 : ℝ)).indicator (fun x => rate • (x ^ (-(rate + 1)) • f x)) := by
    funext x
    by_cases hx : 1 ≤ x
    · have hx' : 0 ≤ x := zero_le_one.trans hx
      rw [paretoPDF_of_le hx, Real.one_rpow, mul_one, ENNReal.toReal_ofReal (by positivity),
        mul_smul, indicator_of_mem (show x ∈ Ici (1 : ℝ) from hx)]
    · rw [paretoPDF_of_lt (lt_of_not_ge hx), ENNReal.toReal_zero, zero_smul, indicator_of_notMem (show x ∉ Ici (1 : ℝ) from hx)]
  rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_smul]

private theorem pareto_first_order (t c : ℝ) (hc : 0 < c) :
    charFun pareto (c * t) - 1 =
      (c ^ rate) • (rate • ∫ x in Ioi c, ker t x) := by
  have hInt : Integrable (fun x : ℝ => Complex.exp ((↑(c * t * x) : ℂ) * Complex.I)) pareto :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x => by rw [Complex.norm_exp_ofReal_mul_I])
  have hDiff : charFun pareto (c * t) - 1 = ∫ x, osc (c * t) x ∂pareto := by
    rw [charFun_apply_real]
    change _ = ∫ x, Complex.exp ((↑(c * t * x) : ℂ) * Complex.I) - 1 ∂pareto
    rw [integral_sub hInt (integrable_const _), integral_const]
    simp
  have hcR : c ^ (rate + 1) * c⁻¹ = c ^ rate := by
    rw [← Real.rpow_neg_one c, ← Real.rpow_add hc]
    congr 1
    ring
  rw [hDiff, pareto_integral]
  change rate • (∫ x in Ioi 1, ker (c * t) x) = _
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => ker_scale t c x hc
    (zero_lt_one.trans hx)), integral_smul, integral_comp_mul_left_Ioi _ _ hc, mul_one,
    smul_smul (c ^ (rate + 1)) c⁻¹, hcR, smul_comm rate]

private theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

private theorem inv_scale_rate {n : ℕ} (hn : 0 < n) :
    ((scale n)⁻¹) ^ rate = (n : ℝ)⁻¹ := by
  rw [scale, ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
  norm_num [rate, Real.rpow_neg_one]

private theorem inv_scale_tendsto : Tendsto (fun n : ℕ => (scale n)⁻¹) atTop (𝓝 0) :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop

private theorem exponent_limit (t : ℝ) :
    Tendsto (fun n : ℕ => (charFun pareto ((scale n)⁻¹ * t)) ^ n) atTop
      (𝓝 (Complex.exp (exponent t))) := by
  have hSet (n : ℕ) : Ioi ((scale (n + 1))⁻¹) ⊆ Ioi (0 : ℝ) :=
    Ioi_subset_Ioi (by positivity [scale_pos (Nat.zero_lt_succ n)])
  have hUnion : (⋃ n : ℕ, Ioi ((scale (n + 1))⁻¹)) = Ioi (0 : ℝ) := by
    refine Subset.antisymm (iUnion_subset hSet) ?_
    intro x (hx : 0 < x)
    have he := (inv_scale_tendsto.comp (tendsto_add_atTop_nat 1)).eventually_lt_const hx
    obtain ⟨n, hn⟩ := he.exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hMono : Monotone (fun n : ℕ => Ioi ((scale (n + 1))⁻¹)) := by
    intro i j hij
    apply Ioi_subset_Ioi
    apply inv_anti₀ (scale_pos (Nat.zero_lt_succ i))
    unfold scale
    gcongr
    omega
  have hi := tendsto_setIntegral_of_monotone (f := ker t)
    (fun _ => measurableSet_Ioi) hMono (by rw [hUnion]; exact integrable_ker t)
  rw [hUnion] at hi
  have h := (tendsto_add_atTop_iff_nat (f := fun n =>
    rate • ∫ x in Ioi ((scale n)⁻¹), ker t x) 1).mp (hi.const_smul rate)
  apply (Complex.tendsto_one_add_pow_exp_of_tendsto (g :=
    fun n => charFun pareto ((scale n)⁻¹ * t) - 1) ?_).congr (by simp)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [pareto_first_order _ _ (inv_pos.mpr (scale_pos hn)), inv_scale_rate hn]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [← mul_assoc (n : ℂ) ((n : ℂ)⁻¹), mul_inv_cancel₀ hn', one_mul]

private theorem sign_meas : Measurable sign :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

private theorem abs_sign (x : ℝ) : |sign x| = 1 := by unfold sign; split <;> norm_num

private theorem eval_meas (k : ℕ) (j : Fin 3) :
    Measurable (fun ω : Sample => ω k j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply k)

private theorem X_meas (k : ℕ) : Measurable (X k) :=
  (Real.continuous_sqrt.measurable.comp (eval_meas k 0)).mul (sign_meas.comp (eval_meas k 1))

private theorem residual_meas (k : ℕ) : Measurable (residual k) :=
  sign_meas.comp (eval_meas k 2)

private theorem eval_mp (k : ℕ) (j : Fin 3) :
    MeasurePreserving (fun ω : Sample => ω k j) P (coordLaw j) where
  measurable := eval_meas k j
  map_eq := by
    exact ((measurePreserving_eval_infinitePi coordLaw j).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.infinitePi coordLaw) k)).map_eq

private theorem pareto_support : ∀ᵐ x ∂pareto, 1 ≤ x := by
  unfold pareto paretoMeasure
  rw [ae_withDensity_iff (f := paretoPDF 1 rate) (measurable_paretoPDFReal _ _).ennreal_ofReal]
  exact ae_of_all _ fun x hx => le_of_not_gt (fun h => hx (paretoPDF_of_lt h))

private theorem eval_support (k : ℕ) : ∀ᵐ ω ∂P, 1 ≤ ω k 0 := by
  rw [← ae_map_iff (eval_meas k 0).aemeasurable (p := fun x => 1 ≤ x) measurableSet_Ici,
    (eval_mp k 0).map_eq, coordLaw, if_pos rfl]
  exact pareto_support

private theorem square_ae (k : ℕ) : (fun ω => X k ω ^ 2) =ᵐ[P] fun ω => ω k 0 := by
  filter_upwards [eval_support k] with ω hω
  have hs : sign (ω k 1) ^ 2 = 1 := by rw [← sq_abs, abs_sign, one_pow]
  rw [X, mul_pow, hs, mul_one, Real.sq_sqrt (by linarith)]

private theorem sqrt_int : Integrable Real.sqrt pareto := by
  rw [pareto, paretoMeasure, integrable_withDensity_iff_integrable_smul' (f := paretoPDF 1 rate)
    (measurable_paretoPDFReal _ _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x => (paretoPDF 1 rate x).toReal • Real.sqrt x) =
      (Ici (1 : ℝ)).indicator (fun x => rate * x ^ (-(rate + 1) + 1 / 2)) := by
    funext x
    by_cases hx : 1 ≤ x
    · have hx' : 0 < x := zero_lt_one.trans_le hx
      rw [paretoPDF_of_le hx, Real.one_rpow, mul_one, ENNReal.toReal_ofReal (by positivity),
        indicator_of_mem (show x ∈ Ici (1 : ℝ) from hx), smul_eq_mul, Real.sqrt_eq_rpow, Real.rpow_add hx', mul_assoc]
    · simp [paretoPDF_of_lt (lt_of_not_ge hx), hx]
  rw [heq, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_Ioi_rpow_of_lt (by norm_num [rate]) (by norm_num)).const_mul _

private theorem X_int (k : ℕ) : Integrable (X k) P := by
  have hi : Integrable (fun ω : Sample => Real.sqrt (ω k 0)) P :=
    (eval_mp k 0).integrable_comp_of_integrable (by simpa [coordLaw] using sqrt_int)
  refine hi.mono' (X_meas k).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  simp [X, Real.norm_eq_abs, abs_sign, abs_of_nonneg (Real.sqrt_nonneg _)]

private theorem sign_law (k : ℕ) (j : Fin 3) (hj : j ≠ 0) :
    P.map (fun ω => sign (ω k j)) = fair := by
  change P.map (sign ∘ fun ω => ω k j) = fair
  rw [← Measure.map_map sign_meas (eval_meas k j), (eval_mp k j).map_eq, coordLaw, if_neg hj]
  unfold fair
  rw [map_bernoulliMeasure' _ _ sign_meas]
  congr <;> norm_num [sign]

private theorem sign_mean (k : ℕ) (j : Fin 3) (hj : j ≠ 0) :
    ∫ ω, sign (ω k j) ∂P = 0 := by
  calc
    (∫ ω, sign (ω k j) ∂P) = ∫ x, id x ∂P.map (fun ω => sign (ω k j)) :=
      (integral_map ((sign_meas.comp (eval_meas k j)).aemeasurable)
        (measurable_id.aestronglyMeasurable (β := ℝ))).symm
    _ = 0 := by
      rw [sign_law k j hj, fair, integral_bernoulliMeasure]
      norm_num

private theorem indep_coords :
    iIndepFun (fun (p : ℕ × Fin 3) (ω : Sample) => ω p.1 p.2) P :=
  iIndepFun_uncurry_infinitePi' (X := fun _ _ => id) (fun _ : ℕ => coordLaw)
    (fun _ _ => measurable_id)

private theorem X_mean (k : ℕ) : ∫ ω, X k ω ∂P = 0 := by
  have h := indep_coords.indepFun (i := (k, 0)) (j := (k, 1)) (by simp)
  have h' : (fun ω : Sample => Real.sqrt (ω k 0)) ⟂ᵢ[P] (fun ω : Sample => sign (ω k 1)) :=
    h.comp Real.continuous_sqrt.measurable sign_meas
  change ∫ ω, Real.sqrt (ω k 0) * sign (ω k 1) ∂P = 0
  rw [h'.integral_fun_mul_eq_mul_integral
    ((Real.continuous_sqrt.measurable.comp (eval_meas k 0)).aestronglyMeasurable)
    ((sign_meas.comp (eval_meas k 1)).aestronglyMeasurable),
    sign_mean k 1 (by decide), mul_zero]

private theorem stream_indep : (fun ω k => X k ω) ⟂ᵢ[P] (fun ω k => residual k ω) := by
  let transpose (ω : Sample) (j : Fin 3) (k : ℕ) := ω k j
  let Q := Measure.infinitePi (fun j : Fin 3 => Measure.infinitePi (fun _ : ℕ => coordLaw j))
  have ht : Measurable transpose := by unfold transpose; fun_prop
  have hm : P.map transpose = Q := by
    let flat := (MeasurableEquiv.curry ℕ (Fin 3) ℝ).symm
    let reindex (f : ℕ × Fin 3 → ℝ) (p : Fin 3 × ℕ) := f p.swap
    let nest := MeasurableEquiv.curry (Fin 3) ℕ ℝ
    change P.map (nest ∘ reindex ∘ flat) = Q
    rw [← Measure.map_map nest.measurable (by unfold reindex; fun_prop),
      ← Measure.map_map (by unfold reindex; fun_prop) flat.measurable]
    unfold P Q flat
    rw [Measure.infinitePi_map_curry_symm]
    have h : (Measure.infinitePi (fun p : ℕ × Fin 3 => coordLaw p.2)).map reindex =
        Measure.infinitePi (fun p : Fin 3 × ℕ => coordLaw p.1) :=
      Measure.map_infinitePi_infinitePi_of_inj
        (P := fun p : ℕ × Fin 3 => coordLaw p.2) (f := Prod.swap)
        (Equiv.prodComm (Fin 3) ℕ).injective
    rw [h]
    exact Measure.infinitePi_map_curry (fun j : Fin 3 => fun _ : ℕ => coordLaw j)
  let x (ω : Fin 3 → ℕ → ℝ) (k : ℕ) := Real.sqrt (ω 0 k) * sign (ω 1 k)
  let e (ω : Fin 3 → ℕ → ℝ) (k : ℕ) := sign (ω 2 k)
  have hx : Measurable x := by
    apply measurable_pi_lambda
    intro k
    exact (by fun_prop : Measurable (fun ω : Fin 3 → ℕ → ℝ => Real.sqrt (ω 0 k))).mul
      (sign_meas.comp (by fun_prop))
  have he : Measurable e := measurable_pi_lambda _ fun k => sign_meas.comp (by fun_prop)
  have hi : iIndepFun (fun j (ω : Fin 3 → ℕ → ℝ) => ω j) Q :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  let F (u : (ℕ → ℝ) × (ℕ → ℝ)) (k : ℕ) := Real.sqrt (u.1 k) * sign (u.2 k)
  let G (u : ℕ → ℝ) (k : ℕ) := sign (u k)
  have hF : Measurable F := measurable_pi_lambda _ fun k =>
    (by fun_prop : Measurable (fun u : (ℕ → ℝ) × (ℕ → ℝ) => Real.sqrt (u.1 k))).mul
      (sign_meas.comp (by fun_prop))
  have hG : Measurable G := measurable_pi_lambda _ fun k => sign_meas.comp (by fun_prop)
  have h' : x ⟂ᵢ[Q] e :=
    (hi.indepFun_prodMk (fun _ => measurable_pi_apply _) 0 1 2 (by decide) (by decide)).comp hF hG
  have hEq := h'.map_prod_eq_prod_map_map hx.aemeasurable he.aemeasurable
  change (x ∘ transpose) ⟂ᵢ[P] (e ∘ transpose)
  apply (indepFun_iff_map_prod_eq_prod_map_map (hx.comp ht).aemeasurable (he.comp ht).aemeasurable).mpr
  change P.map ((fun ω => (x ω, e ω)) ∘ transpose) =
    (P.map (x ∘ transpose)).prod (P.map (e ∘ transpose))
  rw [← Measure.map_map (hx.prodMk he) ht, ← Measure.map_map hx ht, ← Measure.map_map he ht, hm]
  exact hEq

private theorem pair_indep : iIndepFun (fun k ω => (X k ω, residual k ω)) P := by
  apply iIndepFun_infinitePi (P := fun _ : ℕ => Measure.infinitePi coordLaw)
    (X := fun _ ω => (Real.sqrt (ω 0) * sign (ω 1), sign (ω 2)))
  intro k
  exact ((Real.continuous_sqrt.measurable.comp (measurable_pi_apply 0)).mul
    (sign_meas.comp (measurable_pi_apply 1))).prodMk (sign_meas.comp (measurable_pi_apply 2))

private theorem pair_law (k : ℕ) :
    P.map (fun ω => (X k ω, residual k ω)) = P.map (fun ω => (X 0 ω, residual 0 ω)) := by
  let f (ω : Fin 3 → ℝ) := (Real.sqrt (ω 0) * sign (ω 1), sign (ω 2))
  have hf : Measurable f :=
    ((Real.continuous_sqrt.measurable.comp (measurable_pi_apply 0)).mul
      (sign_meas.comp (measurable_pi_apply 1))).prodMk (sign_meas.comp (measurable_pi_apply 2))
  change P.map (f ∘ fun ω => ω k) = P.map (f ∘ fun ω => ω 0)
  rw [← Measure.map_map hf (measurable_pi_apply k), ← Measure.map_map hf (measurable_pi_apply 0)]
  simp only [P, Measure.infinitePi_map_eval]

private theorem normalized_meas {f : ℕ → Sample → ℝ} (hf : ∀ k, Measurable (f k)) (n : ℕ) :
    Measurable (normalized f n) :=
  (Finset.measurable_sum _ fun k _ => hf k).const_mul _

private theorem square_char (n : ℕ) (t : ℝ) :
    charFun (P.map (normalized (fun k ω => X k ω ^ 2) n)) t =
      (charFun pareto ((scale n)⁻¹ * t)) ^ n := by
  have hEq : normalized (fun k ω => X k ω ^ 2) n =ᵐ[P] normalized (fun k ω => ω k 0) n := by
    have hh : ∀ᵐ ω ∂P, ∀ k, X k ω ^ 2 = ω k 0 := ae_all_iff.mpr square_ae
    filter_upwards [hh] with ω hω
    simp [normalized, hω]
  rw [Measure.map_congr hEq]
  change charFun (P.map (fun ω => (scale n)⁻¹ * ∑ k ∈ Finset.range n, ω k 0)) t = _
  rw [charFun_map_mul_comp]
  · have h : iIndepFun (fun k (ω : Sample) => ω k 0) P :=
      iIndepFun_infinitePi (P := fun _ : ℕ => Measure.infinitePi coordLaw)
        (X := fun _ ω => ω 0) (fun _ => measurable_pi_apply _)
    rw [(h.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod (fun k _ => (eval_meas k 0).aemeasurable)]
    simp only [(eval_mp _ _).map_eq, coordLaw, if_true, Finset.prod_const, Finset.card_range,
      Pi.pow_apply]
  · exact (Finset.measurable_sum _ fun k _ => eval_meas k 0).aemeasurable


private theorem re_exponent_neg : (exponent 1).re < 0 := by
  let f (x : ℝ) := -(ker 1 x).re
  have hf : IntegrableOn f (Ioi 0) := (integrable_ker 1).re.neg
  have hf_eq (x : ℝ) : f x = x ^ (-(rate + 1)) * (1 - Real.cos x) := by
    dsimp [f, ker, osc]
    rw [one_mul, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos]
    ring
  have hfpos : 0 < ∫ x in Ioi (0 : ℝ), f x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hf]
    · have hsubset : Ioo (0 : ℝ) Real.pi ⊆ Function.support f ∩ Ioi 0 := by
        intro x hx
        refine ⟨ne_of_gt ?_, hx.1⟩
        rw [hf_eq]
        apply mul_pos (Real.rpow_pos_of_pos hx.1 _)
        apply sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one x) ?_)
        intro hcos
        exact hx.1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
          (by linarith [Real.pi_pos, hx.1]) (by linarith [Real.pi_pos, hx.2])).mp hcos)
      exact (by simp [Real.volume_Ioo, Real.pi_pos] : 0 < volume (Ioo (0 : ℝ) Real.pi)).trans_le (measure_mono hsubset)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Pi.zero_apply, hf_eq]
      exact mul_nonneg (Real.rpow_nonneg hx.le _) (sub_nonneg.mpr (Real.cos_le_one x))
  rw [exponent, Complex.smul_re]
  change rate * RCLike.re (∫ x in Ioi (0 : ℝ), ker 1 x) < 0
  rw [← integral_re (integrable_ker 1)]
  have hh : (∫ x in Ioi (0 : ℝ), f x) = -(∫ x in Ioi (0 : ℝ), (ker 1 x).re) := integral_neg _
  change rate * (∫ x in Ioi (0 : ℝ), (ker 1 x).re) < 0
  exact mul_neg_of_pos_of_neg (by norm_num [rate]) (by linarith)

private theorem exists_char_limit (μ : ℕ → ProbabilityMeasure ℝ) (f : ℝ → ℂ)
    (hf : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun n => charFun (μ n : Measure ℝ) t) atTop (𝓝 (f t))) :
    ∃ ν : ProbabilityMeasure ℝ, ∀ t, charFun (ν : Measure ℝ) t = f t := by
  have ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure ℝ))) :=
    isTightMeasureSet_of_tendsto_charFun hf h
  have hc : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by
      convert ht using 1
      ext v
      simp [Set.mem_range, eq_comm])
  obtain ⟨ν, _, φ, hφ, hν⟩ := hc.tendsto_subseq (x := μ)
    (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨ν, fun t => ?_⟩
  exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν t)
    ((h t).comp hφ.tendsto_atTop)

private theorem rate_small :
    Tendsto (fun n : ℕ => (n : ℝ) / scale n) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (y := 1 / 3) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simpa only [Function.comp_apply, scale, Real.rpow_one, show (1 : ℝ) - 4 / 3 = -(1 / 3) by norm_num] using
    Real.rpow_sub hn' 1 (4 / 3)

private theorem noise_limit : TendstoInMeasure P
    (normalized (fun k ω => X k ω * residual k ω)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro δ hδ
  let M := ∫ x, Real.sqrt x ∂pareto
  have hA (k : ℕ) : ∫ ω, |X k ω| ∂P = M := by
    simp only [X, abs_mul, abs_sign, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [← integral_map (eval_meas k 0).aemeasurable
      Real.continuous_sqrt.measurable.aestronglyMeasurable, (eval_mp k 0).map_eq, coordLaw, if_pos rfl]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using rate_small.mul_const (M / δ))
    (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_)
  let H (ω : Sample) := (scale n)⁻¹ * ∑ k ∈ Finset.range n, |X k ω|
  have hsc : 0 ≤ (scale n)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)
  have hH : Integrable H P :=
    (integrable_finsetSum _ fun k _ => (X_int k).abs).const_mul _
  have hHn (ω : Sample) : 0 ≤ H ω :=
    mul_nonneg hsc (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hsubset : {ω | δ ≤ ‖normalized (fun k ω => X k ω * residual k ω) n ω - 0‖} ⊆
      {ω | δ ≤ H ω} := by
    intro ω hw
    change δ ≤ ‖normalized (fun k ω => X k ω * residual k ω) n ω - 0‖ at hw
    change δ ≤ H ω
    refine hw.trans ?_
    simp only [sub_zero, normalized, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hsc, residual]
    unfold H
    apply mul_le_mul_of_nonneg_left _ hsc
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (by simp only [abs_mul, abs_sign, mul_one])
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all P hHn) hH δ
  refine (measureReal_mono hsubset).trans ?_
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hδ).mpr
  rw [mul_comm]
  refine hm.trans_eq ?_
  unfold H
  rw [integral_const_mul, integral_finsetSum _ (fun k _ => (X_int k).abs)]
  simp_rw [hA, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private theorem stable_of_char (ν : ProbabilityMeasure ℝ)
    (h : ∀ t, charFun (ν : Measure ℝ) t = Complex.exp (exponent t)) :
    StrictStable ν := by
  constructor
  · intro x hx
    have hn : ‖charFun (ν : Measure ℝ) 1‖ < 1 := by
      rw [h, Complex.norm_exp]
      exact (Real.exp_lt_exp.mpr re_exponent_neg).trans_eq Real.exp_zero
    rw [hx, charFun_apply_real] at hn
    simp [Complex.norm_exp_ofReal_mul_I] at hn
  · intro a b t ha hb
    have hs : 0 < a ^ rate + b ^ rate :=
      add_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
    rw [h, h, h, ← Complex.exp_add, exponent_scale t a ha, exponent_scale t b hb,
      exponent_scale t _ (Real.rpow_pos_of_pos hs _), ← Real.rpow_mul hs.le,
      show (4 / 3 : ℝ) * rate = 1 by norm_num [rate], Real.rpow_one, add_smul]

theorem stableGradientLimit : ParetoExample := by
  have hMarginal (k : ℕ) : P.map (fun ω => X k ω ^ 2) = pareto := by
    rw [Measure.map_congr (square_ae k), (eval_mp k 0).map_eq, coordLaw, if_pos rfl]
  refine ⟨fun k => ⟨X_int k, X_mean k, hMarginal k, sign_law k 2 (by decide),
    sign_mean k 2 (by decide)⟩, pair_indep, pair_law, stream_indep, ?_⟩
  let Y := normalized (fun k ω => X k ω ^ 2)
  have hY (n : ℕ) := normalized_meas (fun k => (X_meas k).pow_const 2) n
  let μ (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨P.map (Y n), Measure.isProbabilityMeasure_map (hY n).aemeasurable⟩
  have hc (t : ℝ) : Tendsto (fun n => charFun (μ n : Measure ℝ) t) atTop
      (𝓝 (Complex.exp (exponent t))) := by
    change Tendsto (fun n => charFun (P.map (Y n)) t) atTop _
    simpa only [Y, square_char] using exponent_limit t
  obtain ⟨ν, hν⟩ := exists_char_limit μ _ (Complex.continuous_exp.continuousAt.comp
    exponent_continuousAt_zero) hc
  refine ⟨ν, stable_of_char ν hν, hν, ?_⟩
  have hDist : TendstoInDistribution Y atTop (fun x : ℝ => x) (fun _ => P) (ν : Measure ℝ) := by
    refine ⟨fun n => (hY n).aemeasurable, aemeasurable_id, ?_⟩
    have h : Tendsto μ atTop (𝓝 ν) := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
      (fun t => by rw [hν t]; exact hc t)
    have hMap : (ν : Measure ℝ).map id = (ν : Measure ℝ) := Measure.map_id
    have hνEq : (⟨(ν : Measure ℝ).map id,
      Measure.isProbabilityMeasure_map (aemeasurable_id (μ := (ν : Measure ℝ)))⟩ :
        ProbabilityMeasure ℝ) = ν := Subtype.ext hMap
    change Tendsto μ atTop (𝓝 (⟨(ν : Measure ℝ).map id, _⟩ : ProbabilityMeasure ℝ))
    rw [hνEq]
    exact h
  have hsum := hDist.add_of_tendstoInMeasure_const noise_limit
    (fun n => (normalized_meas (fun k => (X_meas k).mul (residual_meas k)) n).aemeasurable)
  refine hsum.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => by simp)
  simp only [Y, normalized, Pi.add_apply, gradient, Finset.sum_add_distrib, mul_add]


private theorem negligibleProduct {Ω : Type} [MeasurableSpace Ω]
    (p : Measure Ω) [IsProbabilityMeasure p] (V : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (C : ℝ) (hV : ∀ k, Integrable (V k) p)
    (hC : ∀ k, (∫ ω, |V k ω| ∂p) ≤ C)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * |a n|) atTop (𝓝 0)) :
    TendstoInMeasure p (fun n ω => a n * ∑ k ∈ Finset.range n, V k ω)
      atTop (fun _ => (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro δ hδ
  have hbound (n : ℕ) :
      p.real {ω | δ ≤ ‖a n * (∑ k ∈ Finset.range n, V k ω) - 0‖} ≤
      (n : ℝ) * |a n| * C / δ := by
    let H (ω : Ω) := |a n| * ∑ k ∈ Finset.range n, |V k ω|
    have hH : Integrable H p :=
      (integrable_finsetSum _ fun k _ => (hV k).abs).const_mul _
    have hHn (ω : Ω) : 0 ≤ H ω :=
      mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hsubset : {ω | δ ≤ ‖a n * (∑ k ∈ Finset.range n, V k ω) - 0‖} ⊆
        {ω | δ ≤ H ω} := by
      intro ω hω
      change δ ≤ ‖a n * (∑ k ∈ Finset.range n, V k ω) - 0‖ at hω
      change δ ≤ H ω
      refine hω.trans ?_
      simp only [H, sub_zero, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    refine (measureReal_mono hsubset).trans ?_
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm]
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all p hHn) hH δ).trans ?_
    unfold H
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => (hV k).abs)]
    calc
      _ ≤ |a n| * ∑ _ ∈ Finset.range n, C := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hC k) (abs_nonneg _)
      _ = _ := by simp; ring
  refine squeeze_zero (fun _ => measureReal_nonneg) hbound ?_
  simpa using (ha.mul_const C).div_const δ

private theorem productTransfer {Ω : Type} [MeasurableSpace Ω]
    (p : Measure Ω) [IsProbabilityMeasure p] (V Y : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (ν : ProbabilityMeasure ℝ) (hv : ∀ k, Measurable (V k))
    (hV : ∃ C : ℝ, ∀ k, Integrable (V k) p ∧ (∫ ω, |V k ω| ∂p) ≤ C)
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * |a n|) atTop (𝓝 0)) :
    (TendstoInDistribution (fun n ω => a n * ∑ k ∈ Finset.range n, (Y k ω + V k ω))
      atTop id (fun _ => p) (ν : Measure ℝ) ↔
     TendstoInDistribution (fun n ω => a n * ∑ k ∈ Finset.range n, Y k ω)
      atTop id (fun _ => p) (ν : Measure ℝ)) := by
  obtain ⟨C, hC⟩ := hV
  have h := negligibleProduct p V a C (fun k => (hC k).1) (fun k => (hC k).2) ha
  have hm (n : ℕ) : Measurable (fun ω => a n * ∑ k ∈ Finset.range n, V k ω) :=
    (Finset.measurable_sum _ fun k _ => hv k).const_mul _
  constructor
  · intro hd
    have hn := negligibleProduct p (fun k ω => -V k ω) a C
      (fun k => (hC k).1.neg) (fun k => by simpa using (hC k).2) ha
    have hmn (n : ℕ) : AEMeasurable (fun ω => a n * ∑ k ∈ Finset.range n, -V k ω) p :=
      ((Finset.measurable_sum _ fun k _ => (hv k).neg).const_mul _).aemeasurable
    refine (hd.add_of_tendstoInMeasure_const hn hmn).congr
      (fun n => ae_of_all p fun ω => ?_) (ae_of_all _ fun _ => by simp)
    simp [Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_add]
  · intro hd
    refine (hd.add_of_tendstoInMeasure_const h (fun n => (hm n).aemeasurable)).congr
      (fun n => ae_of_all p fun ω => ?_) (ae_of_all _ fun _ => by simp)
    simp [Finset.sum_add_distrib, mul_add]

private theorem fairProductChar (α : ℝ) (μ : ProbabilityMeasure ℝ)
    (hμ : UnitStable α μ) (t : ℝ) :
    charFun (((μ : Measure ℝ).prod fair).map (fun u : ℝ × ℝ => u.1 * u.2)) t =
      charFun (μ : Measure ℝ) t := by
  let f (u : ℝ × ℝ) := Complex.exp ((↑(t * (u.1 * u.2)) : ℂ) * Complex.I)
  have hf : Integrable f ((μ : Measure ℝ).prod fair) :=
    (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop)
      (ae_of_all _ fun u => by unfold f; rw [Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [← Complex.ofReal_mul]
  change (∫ u, f u ∂(μ : Measure ℝ).prod fair) = _
  rw [integral_prod_symm _ hf, fair, integral_bernoulliMeasure]
  have hneg : (∫ x, f (x, -1) ∂(μ : Measure ℝ)) = charFun (μ : Measure ℝ) (-t) := by
    rw [charFun_apply_real]
    congr 1
    funext x
    simp [f, mul_neg, neg_mul]
  have hpos : (∫ x, f (x, 1) ∂(μ : Measure ℝ)) = charFun (μ : Measure ℝ) t := by
    simp [charFun_apply_real, f]
  rw [hneg, hpos, hμ, hμ, abs_neg]
  norm_num
  ring

private theorem natScalePower {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 0 < n) :
    (((n : ℝ) ^ (1 / β))⁻¹) ^ β = (n : ℝ)⁻¹ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.rpow_neg hnR.le, ← Real.rpow_mul hnR.le,
    show -(1 / β) * β = -1 by field_simp, Real.rpow_neg_one]

private theorem realDistributionOfLaws {Ω : Type} [MeasurableSpace Ω]
    (p : Measure Ω) [IsProbabilityMeasure p] (V : ℕ → Ω → ℝ)
    (hV : ∀ n, Measurable (V n)) (ν : ProbabilityMeasure ℝ)
    (h : Tendsto (fun n => (⟨p.map (V n),
      Measure.isProbabilityMeasure_map (hV n).aemeasurable⟩ : ProbabilityMeasure ℝ))
      atTop (@nhds (ProbabilityMeasure ℝ) _ ν)) :
    TendstoInDistribution V atTop id (fun _ => p) (ν : Measure ℝ) := by
  refine ⟨fun n => (hV n).aemeasurable, aemeasurable_id, ?_⟩
  have hν : (⟨(ν : Measure ℝ).map id,
    Measure.isProbabilityMeasure_map (aemeasurable_id (μ := (ν : Measure ℝ)))⟩ :
      ProbabilityMeasure ℝ) = ν := Subtype.ext Measure.map_id
  change Tendsto _ atTop (@nhds (ProbabilityMeasure ℝ) _ ⟨(ν : Measure ℝ).map id, _⟩)
  rwa [hν]

private theorem productLimit {Ω : Type} [MeasurableSpace Ω]
    (p : Measure Ω) [IsProbabilityMeasure p] (X E : ℕ → Ω → ℝ)
    (α : ℝ) (μ : ProbabilityMeasure ℝ) (hα : 0 < α) (hμ : UnitStable α μ)
    (hX : ∀ k, Measurable (X k)) (hE : ∀ k, Measurable (E k))
    (hp : ∀ k, p.map (fun ω => (X k ω, E k ω)) = (μ : Measure ℝ).prod fair)
    (hi : iIndepFun (fun k ω => (X k ω, E k ω)) p) :
    TendstoInDistribution (powerSum α (fun k ω => X k ω * E k ω))
      atTop id (fun _ => p) (μ : Measure ℝ) := by
  let V := fun k ω => X k ω * E k ω
  have hv (k : ℕ) : Measurable (V k) := (hX k).mul (hE k)
  have hm (n : ℕ) : Measurable (powerSum α V n) :=
    (Finset.measurable_sum _ fun k _ => hv k).const_mul _
  have hj : iIndepFun V p := hi.comp (fun (_ : ℕ) (u : ℝ × ℝ) => u.1 * u.2)
    (fun _ => by fun_prop)
  have hc (k : ℕ) (t : ℝ) : charFun (p.map (V k)) t = charFun (μ : Measure ℝ) t := by
    change charFun (p.map ((fun u : ℝ × ℝ => u.1 * u.2) ∘ fun ω => (X k ω, E k ω))) t = _
    rw [← Measure.map_map (by fun_prop) ((hX k).prodMk (hE k)), hp]
    exact fairProductChar α μ hμ t
  apply realDistributionOfLaws p _ hm μ
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change _ = charFun (p.map (powerSum α V n)) t
  unfold powerSum
  rw [charFun_map_mul_comp (Finset.measurable_sum _ fun k _ => hv k).aemeasurable,
    (hj.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
      (fun k _ => (hv k).aemeasurable)]
  simp only [Finset.prod_apply, hc, Finset.prod_const, Finset.card_range]
  rw [hμ, hμ]
  have hscale : 0 ≤ ((n : ℝ) ^ (1 / α))⁻¹ := by positivity
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, abs_mul, abs_of_nonneg hscale,
    Real.mul_rpow hscale (abs_nonneg _), natScalePower hα hn]
  congr 2
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Gaussian averaging converts the feature characteristic function into the
Laplace transform of its square. -/
private theorem gaussianAverage (α : ℝ) (μ : ProbabilityMeasure ℝ)
    (hμ : UnitStable α μ) (s : ℝ) (hs : 0 ≤ s) :
    (∫ x : ℝ, Real.exp (-s * x ^ 2) ∂(μ : Measure ℝ)) =
    ∫ z : ℝ, Real.exp (- ((Real.sqrt (2 * s) * |z|) ^ α)) ∂gaussianReal 0 1 := by
  let f (u : ℝ × ℝ) := Complex.exp ((↑((Real.sqrt (2 * s) * u.1) * u.2) : ℂ) * Complex.I)
  have hf : Integrable f ((μ : Measure ℝ).prod (gaussianReal 0 1)) :=
    (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop)
      (ae_of_all _ fun u => by unfold f; rw [Complex.norm_exp_ofReal_mul_I])
  have hx (x : ℝ) : (∫ z, f (x, z) ∂gaussianReal 0 1) =
      (Real.exp (-s * x ^ 2) : ℝ) := by
    change charFun (gaussianReal 0 1) (Real.sqrt (2 * s) * x) = _
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    push_cast
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hz (z : ℝ) : (∫ x, f (x, z) ∂(μ : Measure ℝ)) =
      (Real.exp (- ((Real.sqrt (2 * s) * |z|) ^ α)) : ℝ) := by
    have hh : (∫ x, f (x, z) ∂(μ : Measure ℝ)) =
        charFun (μ : Measure ℝ) (Real.sqrt (2 * s) * z) := by
      rw [charFun_apply_real]
      congr 1
      funext x
      simp only [f]
      push_cast
      ring_nf
    rw [hh, hμ, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hswap := (integral_prod _ hf).symm.trans (integral_prod_symm _ hf)
  simp_rw [hx, hz, integral_complex_ofReal] at hswap
  exact Complex.ofReal_injective hswap

private theorem gaussianWeightIntegrable {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun z : ℝ => (Real.sqrt 2 * |z|) ^ α) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) ⟨α, hα⟩).integrable_norm_rpow'
  have h' : Integrable (fun z : ℝ => |z| ^ α) (gaussianReal 0 1) := by
    change Integrable (fun z : ℝ => ‖id z‖ ^ α) (gaussianReal 0 1) at h
    simpa [Real.norm_eq_abs] using h
  simp_rw [Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)]
  exact h'.const_mul _

private theorem gaussianScale (α s c z : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    (Real.sqrt (2 * (s * c)) * |z|) ^ α =
      c ^ (α / 2) * (s ^ (α / 2) * (Real.sqrt 2 * |z|) ^ α) := by
  rw [show (2 : ℝ) * (s * c) = c * (s * 2) by ring, Real.sqrt_mul hc,
    Real.sqrt_mul hs, mul_assoc, mul_assoc, Real.mul_rpow (Real.sqrt_nonneg _) (by positivity),
    Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow c,
    Real.sqrt_eq_rpow s, ← Real.rpow_mul hc, ← Real.rpow_mul hs,
    show (1 / 2 : ℝ) * α = α / 2 by ring]

private theorem expAveragePower {Ω : Type} [MeasurableSpace Ω]
    (p : Measure Ω) [IsProbabilityMeasure p] (w : Ω → ℝ) (hw : Integrable w p)
    (hnn : ∀ ω, 0 ≤ w ω) :
    Tendsto (fun n : ℕ => (∫ ω, Real.exp (-w ω / (n : ℝ)) ∂p) ^ n) atTop
      (𝓝 (Real.exp (-(∫ ω, w ω ∂p)))) := by
  let F (n : ℕ) (ω : Ω) := (n : ℝ) * (Real.exp (-w ω / (n : ℝ)) - 1)
  have hf (n : ℕ) : Integrable (fun ω => Real.exp (-w ω / (n : ℝ))) p :=
    (integrable_const (1 : ℝ)).mono'
      (((Real.continuous_exp.comp ((continuous_id.neg).div_const (n : ℝ)))).comp_aestronglyMeasurable
        hw.aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hnn ω)) (by positivity)))
  have hdc := tendsto_integral_of_dominated_convergence (F := F) (f := fun ω => -w ω)
    w (fun n => (((hf n).sub (integrable_const 1)).const_mul _).aestronglyMeasurable) hw
    (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
  · have hpow := Real.tendsto_one_add_pow_exp_of_tendsto
      (g := fun n => (∫ ω, Real.exp (-w ω / (n : ℝ)) ∂p) - 1) (by
        simp_rw [F, integral_const_mul, integral_sub (hf _) (integrable_const 1),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_neg] at hdc
        exact hdc)
    simpa only [add_sub_cancel] using hpow
  · have hne : Real.exp (-w ω / (n : ℝ)) - 1 ≤ 0 := by
      apply sub_nonpos.mpr
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hnn ω)) (by positivity))
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonpos hne]
    have he := Real.one_sub_le_exp_neg (w ω / (n : ℝ))
    by_cases hn : n = 0
    · simp [hn, hnn ω]
    · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      rw [← neg_div] at he
      calc
        _ ≤ (n : ℝ) * (w ω / (n : ℝ)) := by gcongr; linarith
        _ = _ := by field_simp
  · have hder : HasDerivAt (fun u : ℝ => Real.exp (-w ω * u)) (-w ω) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-w ω)).exp)
    have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)), ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact inv_ne_zero (by exact_mod_cast hn.ne')
    refine (hder.tendsto_slope_zero.comp hn).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [F, div_eq_mul_inv, smul_eq_mul]

private theorem expAverageBound {Ω : Type} [MeasurableSpace Ω]
    (p : Measure Ω) [IsProbabilityMeasure p] (w : Ω → ℝ) (hw : Integrable w p)
    (hnn : ∀ ω, 0 ≤ w ω) {n : ℕ} (hn : 0 < n) :
    1 - (∫ ω, Real.exp (-w ω / (n : ℝ)) ∂p) ^ n ≤ ∫ ω, w ω ∂p := by
  let q := ∫ ω, Real.exp (-w ω / (n : ℝ)) ∂p
  have hq : 0 ≤ q := integral_nonneg fun _ => Real.exp_nonneg _
  have hbern := one_add_mul_sub_le_pow (show -1 ≤ q by linarith) n
  have hin : Integrable (fun ω => Real.exp (-w ω / (n : ℝ))) p :=
    (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.comp (continuous_id.neg.div_const _)).comp_aestronglyMeasurable hw.1)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hnn ω)) (by positivity)))
  have hmean : 1 - (∫ ω, w ω ∂p) / (n : ℝ) ≤ q := by
    have h := integral_mono ((integrable_const 1).sub (hw.div_const (n : ℝ))) hin
      (fun ω => by simpa only [Pi.sub_apply, Pi.one_apply, neg_div]
        using Real.one_sub_le_exp_neg (w ω / (n : ℝ)))
    simpa [q, integral_sub (integrable_const 1) (hw.div_const _), integral_div] using h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul := (le_div_iff₀ hnR).mp (show 1 - q ≤ (∫ ω, w ω ∂p) / (n : ℝ) by linarith)
  linarith

private theorem laplacePowerSum {Ω : Type} [MeasurableSpace Ω]
    (p : Measure Ω) [IsProbabilityMeasure p] (X : ℕ → Ω → ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X p) (μ : ProbabilityMeasure ℝ)
    (hl : ∀ k, p.map (X k) = μ) {α : ℝ} (hα : 0 < α) (hμ : UnitStable α μ)
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n) :
    laplace (p.map (powerSum (α / 2) (fun k ω => X k ω ^ 2) n)) s =
      (∫ z : ℝ, Real.exp (-(s ^ (α / 2) * (Real.sqrt 2 * |z|) ^ α) / (n : ℝ))
        ∂gaussianReal 0 1) ^ n := by
  let c := (((n : ℝ) ^ (1 / (α / 2)))⁻¹)
  have hc : 0 ≤ c := by positivity
  let g (x : ℝ) := Real.exp (-(s * c) * x ^ 2)
  have hg : Measurable g := by unfold g; fun_prop
  have he (ω : Ω) :
      Real.exp (-s * powerSum (α / 2) (fun k ω => X k ω ^ 2) n ω) =
        ∏ k ∈ Finset.range n, g (X k ω) := by
    unfold powerSum g
    rw [← Real.exp_sum]
    simp_rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    unfold c
    ring
  have hsum : Measurable (powerSum (α / 2) (fun k ω => X k ω ^ 2) n) :=
    (Finset.measurable_sum _ fun k _ => (hX k).pow_const 2).const_mul _
  unfold laplace
  rw [integral_map hsum.aemeasurable (by fun_prop)]
  simp_rw [he]
  have hii : iIndepFun (fun (k : ↥(Finset.range n)) ω => g (X k ω)) p :=
    (hi.restrict (Finset.range n)).comp (fun _ => g) (fun _ => hg)
  have hp := hii.integral_fun_prod_eq_prod_integral
    (fun k => (hg.comp (hX k)).aestronglyMeasurable)
  have hprod (ω : Ω) : (∏ k ∈ Finset.range n, g (X k ω)) =
      ∏ k : ↥(Finset.range n), g (X k ω) :=
    (Finset.prod_coe_sort (s := Finset.range n) (f := fun k => g (X k ω))).symm
  simp_rw [hprod]
  rw [hp]
  have hint (k : ℕ) : (∫ ω, g (X k ω) ∂p) = ∫ x, g x ∂(μ : Measure ℝ) := by
    rw [← integral_map (hX k).aemeasurable hg.aestronglyMeasurable, hl]
  simp only [hint, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_range]
  unfold g
  rw [gaussianAverage α μ hμ _ (mul_nonneg hs hc)]
  simp_rw [gaussianScale α s c _ hs hc, show c ^ (α / 2) = (n : ℝ)⁻¹ from
    natScalePower (by linarith) hn]
  congr 2
  funext z
  ring

private theorem squareConstantPos {α : ℝ} (ha : 0 < α) : 0 < squareConstant α := by
  unfold squareConstant
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z => by positivity)
    (gaussianWeightIntegrable ha.le)]
  have hs : Function.support (fun z : ℝ => (Real.sqrt 2 * |z|) ^ α) = {0}ᶜ := by
    ext z
    by_cases hz : z = 0
    · simp [hz, Function.mem_support, Real.zero_rpow ha.ne']
    · have : 0 < (Real.sqrt 2 * |z|) ^ α := by positivity
      simp [Function.mem_support, hz, this.ne']
  have hnull : gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
    gaussianReal_absolutelyContinuous 0 (one_ne_zero (α := ℝ≥0)) (by simp)
  rw [hs, measure_compl (measurableSet_singleton _) (measure_ne_top _ _), hnull, measure_univ]
  simp

private theorem tightOfLaplaceBound (ms : ℕ → ProbabilityMeasure ℝ) {C β : ℝ}
    (hβ : 0 < β)
    (hpos : ∀ n, ∀ᵐ x ∂(ms n : Measure ℝ), 0 ≤ x)
    (hb : ∀ (n : ℕ) (s : ℝ), 0 < s → 1 - laplace (ms n) s ≤ C * s ^ β) :
    IsTightMeasureSet (Set.range (fun n => (ms n : Measure ℝ))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hδR : 0 < (δ : ℝ) := by exact_mod_cast hδ
  let b := 1 - Real.exp (-1)
  have hbp : 0 < b := by
    unfold b
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have ht : Tendsto (fun r : ℝ => C * r ^ (-β) / b) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hβ).const_mul C).div_const b
  obtain ⟨r, hrd, hr⟩ := ((ht.eventually_lt_const hδR).and (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨Icc 0 r, isCompact_Icc, ?_⟩
  rintro m ⟨n, rfl⟩
  let f (x : ℝ) := 1 - Real.exp (-(r⁻¹) * x)
  have hi : Integrable (fun x : ℝ => Real.exp (-(r⁻¹) * x)) (ms n : Measure ℝ) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (by
      filter_upwards [hpos n] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx)
  have hn : 0 ≤ᵐ[(ms n : Measure ℝ)] f := by
    filter_upwards [hpos n] with x hx
    change 0 ≤ 1 - Real.exp (-(r⁻¹) * x)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx))
  have hsub : (Icc (0 : ℝ) r)ᶜ ≤ᵐ[(ms n : Measure ℝ)] {x | b ≤ f x} := by
    filter_upwards [hpos n] with x hx hx'
    have hxr : r < x := lt_of_not_ge fun h => hx' ⟨hx, h⟩
    change b ≤ f x
    unfold b f
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_le_neg_iff, ← div_eq_inv_mul, le_div_iff₀ hr]
    simpa using hxr.le
  have hmark := mul_meas_ge_le_integral_of_nonneg hn ((integrable_const 1).sub hi) b
  have hineq : (ms n : Measure ℝ).real (Icc 0 r)ᶜ ≤ C * r ^ (-β) / b := by
    apply (le_div_iff₀ hbp).mpr
    rw [mul_comm]
    calc
      _ ≤ b * (ms n : Measure ℝ).real {x | b ≤ f x} := by
        apply mul_le_mul_of_nonneg_left _ hbp.le
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
      _ ≤ ∫ x, f x ∂(ms n : Measure ℝ) := hmark
      _ = 1 - laplace (ms n) r⁻¹ := by
        unfold f laplace
        rw [integral_sub (integrable_const 1) hi]
        simp
      _ ≤ _ := by simpa only [Real.rpow_neg hr.le, Real.inv_rpow hr.le] using hb n r⁻¹ (inv_pos.mpr hr)
  have he := ENNReal.ofReal_le_ofReal (hineq.trans hrd.le)
  rw [ofReal_measureReal, ENNReal.ofReal_coe_nnreal] at he
  exact he.trans hδε.le

private def expCompact (x : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-max x 0), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

private theorem expCompactMeasurable : Measurable expCompact :=
  (Real.continuous_exp.comp (continuous_id.max continuous_const).neg).measurable.subtype_mk

private theorem expCompactRecovers (m : Measure ℝ) (hm : ∀ᵐ x ∂m, 0 ≤ x) :
    (m.map expCompact).map (fun u : Icc (0 : ℝ) 1 => -Real.log u) = m := by
  have hlog : Measurable (fun u : Icc (0 : ℝ) 1 => -Real.log u) :=
    (Real.measurable_log.comp measurable_subtype_coe).neg
  rw [Measure.map_map hlog expCompactMeasurable]
  conv_rhs => rw [← Measure.map_id (μ := m)]
  apply Measure.map_congr
  filter_upwards [hm] with x hx
  simp [expCompact, max_eq_left hx]

private theorem expMomentIdentification (m l : ProbabilityMeasure ℝ)
    (hm : ∀ᵐ x ∂(m : Measure ℝ), 0 ≤ x)
    (hl : ∀ᵐ x ∂(l : Measure ℝ), 0 ≤ x)
    (h : ∀ s : ℝ, 0 < s → laplace m s = laplace l s) : m = l := by
  let I := Icc (0 : ℝ) 1
  letI : CompactSpace I := isCompact_iff_compactSpace.mp (show IsCompact I from isCompact_Icc)
  let m' := (m : Measure ℝ).map expCompact
  let l' := (l : Measure ℝ).map expCompact
  letI : IsProbabilityMeasure m' := Measure.isProbabilityMeasure_map expCompactMeasurable.aemeasurable
  letI : IsProbabilityMeasure l' := Measure.isProbabilityMeasure_map expCompactMeasurable.aemeasurable
  have hmoment (n : ℕ) : (∫ u : I, (u : ℝ) ^ n ∂m') = ∫ u : I, (u : ℝ) ^ n ∂l' := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp only [pow_zero]
      exact (integral_eq_const (μ := m') (c := (1 : ℝ)) (ae_of_all _ fun _ => rfl)).trans
        (integral_eq_const (μ := l') (c := (1 : ℝ)) (ae_of_all _ fun _ => rfl)).symm
    have he (v : ProbabilityMeasure ℝ) (hv : ∀ᵐ x ∂(v : Measure ℝ), 0 ≤ x) :
        (∫ u : I, (u : ℝ) ^ n ∂(v : Measure ℝ).map expCompact) = laplace v (n : ℝ) := by
      rw [integral_map expCompactMeasurable.aemeasurable (by fun_prop)]
      apply integral_congr_ae
      filter_upwards [hv] with x hx
      simp [expCompact, max_eq_left hx, ← Real.exp_nat_mul, neg_mul, mul_neg]
    change (∫ u : I, (u : ℝ) ^ n ∂(m : Measure ℝ).map expCompact) =
      ∫ u : I, (u : ℝ) ^ n ∂(l : Measure ℝ).map expCompact
    rw [he m hm, he l hl, h _ (by exact_mod_cast hn)]
  have hcont (v : Measure I) [IsProbabilityMeasure v] :
      Continuous (fun f : C(I, ℝ) => ∫ u, f u ∂v) := by
    have hint (f : C(I, ℝ)) : Integrable f v :=
      BoundedContinuousFunction.integrable v (BoundedContinuousFunction.mkOfCompact f)
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← integral_sub (hint f) (hint g)]
    simpa using norm_integral_le_of_norm_le_const
      (μ := v) (ae_of_all v (f - g).norm_coe_le_norm)
  have hclosed : IsClosed {f : C(I, ℝ) | (∫ u, f u ∂m') = ∫ u, f u ∂l'} :=
    isClosed_eq (hcont m') (hcont l')
  have hpoly : (polynomialFunctions I : Set C(I, ℝ)) ⊆
      {f : C(I, ℝ) | (∫ u, f u ∂m') = ∫ u, f u ∂l'} := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨P, rfl⟩
    change (∫ u : I, P.eval (u : ℝ) ∂m') = ∫ u : I, P.eval (u : ℝ) ∂l'
    simp_rw [Polynomial.eval_eq_sum_range]
    rw [integral_finsetSum, integral_finsetSum]
    · simp only [integral_const_mul]
      exact Finset.sum_congr rfl (fun k _ => congrArg (P.coeff k * ·) (hmoment k))
    all_goals
      intro k _
      exact BoundedContinuousFunction.integrable _
        (BoundedContinuousFunction.mkOfCompact
          (⟨fun u : I => P.coeff k * (u : ℝ) ^ k,
            continuous_const.mul (continuous_subtype_val.pow k)⟩ : C(I, ℝ)))
  have hm' : m' = l' := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    exact closure_minimal hpoly hclosed (continuousMap_mem_polynomialFunctions_closure 0 1 f.toContinuousMap)
  exact Subtype.ext ((expCompactRecovers _ hm).symm.trans
    ((congrArg (Measure.map (fun u : I => -Real.log u)) hm').trans (expCompactRecovers _ hl)))

private def boundedLaplace (s : ℝ) (hs : 0 ≤ s) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => Real.exp (-s * max x 0),
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))⟩ 1
    (fun x y => by
      change |Real.exp (-s * max x 0) - Real.exp (-s * max y 0)| ≤ 1
      have hx := Real.exp_le_one_iff.mpr (show -s * max x 0 ≤ 0 by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (le_max_right _ _))
      have hy := Real.exp_le_one_iff.mpr (show -s * max y 0 ≤ 0 by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (le_max_right _ _))
      exact abs_le.mpr ⟨by linarith [Real.exp_nonneg (-s * max x 0)],
        by linarith [Real.exp_nonneg (-s * max y 0)]⟩)

private theorem boundedLaplace_eq (m : ProbabilityMeasure ℝ)
    (hm : ∀ᵐ x ∂(m : Measure ℝ), 0 ≤ x) (s : ℝ) (hs : 0 ≤ s) :
    (∫ x, boundedLaplace s hs x ∂(m : Measure ℝ)) = laplace m s := by
  apply integral_congr_ae
  filter_upwards [hm] with x hx
  change Real.exp (-s * max x 0) = Real.exp (-s * x)
  rw [max_eq_left hx]

private theorem limitFromLaplace (ms : ℕ → ProbabilityMeasure ℝ) (F : ℝ → ℝ)
    (ht : IsTightMeasureSet (Set.range (fun n => (ms n : Measure ℝ))))
    (hm : ∀ n, ∀ᵐ x ∂(ms n : Measure ℝ), 0 ≤ x)
    (hf : ∀ s : ℝ, 0 < s → Tendsto (fun n => laplace (ms n) s) atTop (𝓝 (F s))) :
    ∃ ν : ProbabilityMeasure ℝ, (∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) ∧
      (∀ s : ℝ, 0 < s → laplace ν s = F s) ∧ Tendsto ms atTop (𝓝 ν) := by
  have hc : IsCompact (closure (Set.range ms)) := isCompact_closure_of_isTightMeasureSet (by
    convert ht using 1
    ext m
    simp [Set.mem_range, eq_comm])
  have limits (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop)
      (ν : ProbabilityMeasure ℝ) (hν : Tendsto (ms ∘ ns) atTop (𝓝 ν)) :
      (∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) ∧ (∀ s : ℝ, 0 < s → laplace ν s = F s) := by
    have hsupp : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x := by
      have hx := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν
        (isOpen_Iio (a := (0 : ℝ)))
      have hz (n : ℕ) : (ms (ns n) : Measure ℝ) (Iio 0) = 0 := by
        have hh := ae_iff.mp (hm (ns n))
        change (ms (ns n) : Measure ℝ) {x : ℝ | x < 0} = 0
        simpa only [not_le] using hh
      simp only [Function.comp_apply, hz, liminf_const, nonpos_iff_eq_zero] at hx
      rw [ae_iff]
      simp only [not_le]
      exact hx
    refine ⟨hsupp, fun s hs => ?_⟩
    have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν (boundedLaplace s hs.le)
    simp only [Function.comp_apply, boundedLaplace_eq _ (hm _) s hs.le,
      boundedLaplace_eq _ hsupp s hs.le] at hT
    exact tendsto_nhds_unique hT ((hf s hs).comp hns)
  obtain ⟨ν, _, a, ha, hν⟩ := hc.tendsto_subseq (x := ms)
    (fun n => subset_closure (mem_range_self n))
  obtain ⟨hνp, hνL⟩ := limits a ha.tendsto_atTop ν hν
  refine ⟨ν, hνp, hνL, ?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ξ, _, b, hb, hξ⟩ := hc.tendsto_subseq (x := ms ∘ ns)
    (fun n => subset_closure (mem_range_self _))
  obtain ⟨hξp, hξL⟩ := limits (ns ∘ b) (hns.comp hb.tendsto_atTop) ξ hξ
  have he : ξ = ν := expMomentIdentification ξ ν hξp hνp
    (fun s hs => (hξL s hs).trans (hνL s hs).symm)
  exact ⟨b, he ▸ hξ⟩

private theorem squareLimit {Ω : Type} [MeasurableSpace Ω]
    (p : Measure Ω) [IsProbabilityMeasure p] (X : ℕ → Ω → ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X p) (μ : ProbabilityMeasure ℝ)
    (hl : ∀ k, p.map (X k) = μ) {α : ℝ} (hα : 0 < α) (hμ : UnitStable α μ) :
    ∃ ν : ProbabilityMeasure ℝ, (∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x) ∧
      (∀ s : ℝ, 0 < s →
        laplace ν s = Real.exp (-(squareConstant α * s ^ (α / 2)))) ∧
      TendstoInDistribution (powerSum (α / 2) (fun k ω => X k ω ^ 2))
        atTop id (fun _ => p) (ν : Measure ℝ) := by
  let Y := powerSum (α / 2) (fun k ω => X k ω ^ 2)
  have hm (n : ℕ) : Measurable (Y n) :=
    (Finset.measurable_sum _ fun k _ => (hX k).pow_const 2).const_mul _
  let ms (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨p.map (Y n), Measure.isProbabilityMeasure_map (hm n).aemeasurable⟩
  have hpos (n : ℕ) : ∀ᵐ x ∂(ms n : Measure ℝ), 0 ≤ x := by
    change ∀ᵐ x ∂p.map (Y n), 0 ≤ x
    rw [ae_map_iff (hm n).aemeasurable (p := fun x => 0 ≤ x) measurableSet_Ici]
    exact ae_of_all _ fun ω => by unfold Y powerSum; positivity
  have hW (s : ℝ) (hs : 0 ≤ s) :
      Integrable (fun z : ℝ => s ^ (α / 2) * (Real.sqrt 2 * |z|) ^ α) (gaussianReal 0 1) :=
    (gaussianWeightIntegrable hα.le).const_mul _
  have hInt (s : ℝ) :
      (∫ z : ℝ, s ^ (α / 2) * (Real.sqrt 2 * |z|) ^ α ∂gaussianReal 0 1) =
        squareConstant α * s ^ (α / 2) := by
    rw [integral_const_mul, squareConstant, mul_comm]
  have hL (s : ℝ) (hs : 0 < s) :
      Tendsto (fun n => laplace (ms n) s) atTop
        (𝓝 (Real.exp (-(squareConstant α * s ^ (α / 2))))) := by
    refine ((expAveragePower _ _ (hW s hs.le) (fun z => by positivity)).congr' ?_).trans_eq ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact (laplacePowerSum p X hX hi μ hl hα hμ hs.le hn).symm
    · rw [hInt]
  have hB (n : ℕ) (s : ℝ) (hs : 0 < s) :
      1 - laplace (ms n) s ≤ squareConstant α * s ^ (α / 2) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · have hL0 : laplace (ms 0) s = 1 := by
        change laplace (p.map (Y 0)) s = 1
        unfold laplace
        rw [integral_map (hm 0).aemeasurable (by fun_prop)]
        simp [Y, powerSum]
      rw [hL0, sub_self]
      exact mul_nonneg (squareConstantPos hα).le (Real.rpow_nonneg hs.le _)
    · change 1 - laplace (p.map (Y n)) s ≤ _
      rw [laplacePowerSum p X hX hi μ hl hα hμ hs.le hn, ← hInt]
      exact expAverageBound _ _ (hW s hs.le) (fun z => by positivity) hn
  obtain ⟨ν, hν, hF, hT⟩ :=
    limitFromLaplace ms _ (tightOfLaplaceBound ms (by linarith) hpos hB) hpos hL
  exact ⟨ν, hν, hF, realDistributionOfLaws p Y hm ν hT⟩

private theorem powerNormalization {β : ℝ} (hb : 0 < β) (hb1 : β < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * |((n : ℝ) ^ (1 / β))⁻¹|) atTop (𝓝 0) := by
  have he : 0 < 1 / β - 1 := sub_pos.mpr ((lt_div_iff₀ hb).mpr (by simpa))
  refine ((tendsto_rpow_neg_atTop he).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  change (n : ℝ) ^ (-(1 / β - 1)) = _
  rw [show -(1 / β - 1) = 1 - 1 / β by ring, Real.rpow_sub hnR, Real.rpow_one,
    abs_of_nonneg (by positivity), div_eq_mul_inv]

private theorem uniformProduct {Ω : Type} [MeasurableSpace Ω] (p : Measure Ω)
    [IsProbabilityMeasure p] (X E : ℕ → Ω → ℝ) (μ η : ProbabilityMeasure ℝ)
    (hX : ∀ k, Measurable (X k)) (hE : ∀ k, Measurable (E k))
    (hx : ∀ k, Integrable (X k) p) (he : ∀ k, Integrable (E k) p)
    (hp : ∀ k, p.map (fun ω => (X k ω, E k ω)) = (μ : Measure ℝ).prod η) :
    ∃ C : ℝ, ∀ k, Integrable (fun ω => X k ω * E k ω) p ∧
      (∫ ω, |X k ω * E k ω| ∂p) ≤ C := by
  have hmX (k : ℕ) : p.map (X k) = (μ : Measure ℝ) := by
    change p.map (Prod.fst ∘ fun ω => (X k ω, E k ω)) = _
    rw [← Measure.map_map measurable_fst ((hX k).prodMk (hE k)), hp]
    simp
  have hmE (k : ℕ) : p.map (E k) = (η : Measure ℝ) := by
    change p.map (Prod.snd ∘ fun ω => (X k ω, E k ω)) = _
    rw [← Measure.map_map measurable_snd ((hX k).prodMk (hE k)), hp]
    simp
  refine ⟨∫ u : ℝ × ℝ, |u.1 * u.2| ∂(μ : Measure ℝ).prod η, fun k => ⟨?_, ?_⟩⟩
  · have hind : X k ⟂ᵢ[p] E k :=
      (indepFun_iff_map_prod_eq_prod_map_map (hX k).aemeasurable (hE k).aemeasurable).mpr
        (by rw [hmX, hmE, hp])
    exact hind.integrable_mul (hx k) (he k)
  · rw [← hp k, integral_map ((hX k).prodMk (hE k)).aemeasurable (by fun_prop)]

theorem fullGradientLimit : type_of% @OMA.S_mo_450707.main := by
  refine ⟨stableGradientLimit, ?_, ?_⟩
  · intro Ω _ p _ X E a d ν hX hE hV ha
    exact productTransfer p (fun k ω => X k ω * E k ω) (fun k ω => d * X k ω ^ 2)
      a ν (fun k => (hX k).mul (hE k)) hV ha
  · intro Ω _ p _ X E α μ η h1 h2 hμ hX hE hx he hp hi
    have hα : 0 < α := by linarith
    have hXi : iIndepFun X p := hi.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
    have hXl (k : ℕ) : p.map (X k) = (μ : Measure ℝ) := by
      change p.map (Prod.fst ∘ fun ω => (X k ω, E k ω)) = _
      rw [← Measure.map_map measurable_fst ((hX k).prodMk (hE k)), hp]
      simp
    obtain ⟨ν, hνp, hνL, hν⟩ := squareLimit p X hX hXi μ hXl hα hμ
    refine ⟨ν, squareConstantPos hα, hνp, hνL, ?_, ?_⟩
    · intro d _
      have h := hν.continuous_comp (g := fun x : ℝ => d * x) (by fun_prop)
      have ha := powerNormalization (β := α / 2) (by linarith) (by linarith)
      obtain ⟨C, hC⟩ := uniformProduct p X E μ η hX hE hx he hp
      have hn := negligibleProduct p (fun k ω => X k ω * E k ω)
        (fun n => ((n : ℝ) ^ (1 / (α / 2)))⁻¹) C
        (fun k => (hC k).1) (fun k => (hC k).2) ha
      have hmeas (n : ℕ) : Measurable (powerSum (α / 2) (fun k ω => X k ω * E k ω) n) :=
        (Finset.measurable_sum _ fun k _ => (hX k).mul (hE k)).const_mul _
      refine (h.add_of_tendstoInMeasure_const hn (fun n => (hmeas n).aemeasurable)).congr
        (fun n => ae_of_all p fun ω => ?_) (ae_of_all _ fun _ => by simp)
      simp only [Pi.add_apply, Function.comp_apply, powerSum, Finset.sum_add_distrib,
        ← Finset.mul_sum, mul_add]
      ring
    · intro hη
      exact productLimit p X E α μ hα hμ hX hE (fun k => (hp k).trans (by rw [hη])) hi

end
end OMA.S_mo_450707

theorem OMA.solution : type_of% @OMA.S_mo_450707.main :=
  OMA.S_mo_450707.fullGradientLimit
