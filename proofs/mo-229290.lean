import OMAStatements.S_mo_229290

namespace MO229290Disproof

open Filter MeasureTheory Set
open scoped Topology BigOperators

/-! ### Counterexample Parameters and Core Definitions -/

private def a₀ : Fin 3 → ℝ := ![1, -1, 1]
private def b₀ : Fin 3 → ℝ := ![1, -1, 1]
private def η₀ (ε δ : ℝ) : Fin 3 → ℝ := ![ε, ε, δ]

private lemma a₀_b₀_ne_zero : ∀ j : Fin 3, a₀ j ≠ 0 ∧ b₀ j ≠ 0 := by
  intro j
  fin_cases j <;> simp [a₀, b₀]

private noncomputable def Φ (ε x : ℝ) : ℂ :=
  Complex.I * ((x : ℂ) ^ 2 + (x : ℂ)) - ((ε * x ^ 2 : ℝ) : ℂ)

private noncomputable def Φ' (ε x : ℝ) : ℂ :=
  2 * Complex.I * ((x : ℂ) + 1 / 2) - 2 * (ε : ℂ) * (x : ℂ)

private noncomputable def Φ'' (ε : ℝ) : ℂ :=
  2 * Complex.I - 2 * (ε : ℂ)

private noncomputable def g (η x : ℝ) : ℂ :=
  Complex.exp (Φ η x)

private noncomputable def hMid (ε t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((t : ℂ) ^ 2 + (t : ℂ))) - ((ε * t ^ 2 : ℝ) : ℂ))

private noncomputable def F (ε t : ℝ) : ℂ :=
  hMid ε t * ∫ x in Ioi t, g ε x

private noncomputable def H (δ t : ℝ) : ℂ :=
  ∫ s in Iic t, g δ s

private noncomputable def C (δ : ℝ) : ℂ :=
  ∫ s : ℝ, g δ s

private noncomputable def R (δ t : ℝ) : ℂ :=
  H δ t - (Ioi (1 : ℝ)).indicator (fun _ => C δ) t

private noncomputable def mainTerm (ε t : ℝ) : ℂ :=
  -((Real.exp (-2 * ε * t ^ 2) : ℝ) : ℂ) / Φ' ε t

/-! ### Basic Pointwise Identities, Norms, and Integrability -/

private lemma norm_g (η x : ℝ) : ‖g η x‖ = Real.exp (-(η * x ^ 2)) := by
  rw [g, Φ, Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, Complex.mul_re, sq]

private lemma norm_g_le_one {η : ℝ} (hη : 0 ≤ η) (x : ℝ) : ‖g η x‖ ≤ 1 := by
  rw [norm_g]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])

private lemma norm_hMid (ε t : ℝ) : ‖hMid ε t‖ = Real.exp (-(ε * t ^ 2)) := by
  rw [hMid, Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, Complex.neg_re, Complex.mul_re, sq]

private lemma norm_hMid_le_one {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : ‖hMid ε t‖ ≤ 1 := by
  rw [norm_hMid]
  exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])

private lemma hMid_mul_g (ε t : ℝ) :
    hMid ε t * g ε t = ((Real.exp (-2 * ε * t ^ 2) : ℝ) : ℂ) := by
  rw [hMid, g, Φ, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private lemma continuous_g (η : ℝ) : Continuous (g η) := by
  unfold g Φ
  fun_prop

private lemma continuous_hMid (ε : ℝ) : Continuous (hMid ε) := by
  unfold hMid
  fun_prop

private lemma integrable_g {η : ℝ} (hη : 0 < η) : Integrable (g η) := by
  refine (integrable_exp_neg_mul_sq hη).mono' (continuous_g η).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_g, neg_mul]

private lemma tendsto_exp_neg_mul_sq_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-(c * x ^ 2))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Filter.Tendsto.const_mul_atTop hc (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))

private lemma tendsto_exp_neg_mul_sq_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-(c * x ^ 2))) atBot (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ => (-x) ^ 2) atBot atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
  have hsq : Tendsto (fun x : ℝ => c * x ^ 2) atBot atTop := by
    have h2 : (fun x : ℝ => c * x ^ 2) = fun x : ℝ => c * (-x) ^ 2 := by ext x; ring
    rw [h2]
    exact Filter.Tendsto.const_mul_atTop hc hneg
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)

private lemma continuous_H {δ : ℝ} (hδ : 0 < δ) : Continuous (H δ) := by
  have hEq : H δ = fun t => (∫ s in Iic (0 : ℝ), g δ s) + ∫ s in (0 : ℝ)..t, g δ s := by
    ext t
    rw [H]
    have hg := integrable_g hδ
    rcases le_total 0 t with ht | ht
    · rw [intervalIntegral.integral_of_le ht]
      have hU : Iic t = Iic 0 ∪ Ioc 0 t := (Iic_union_Ioc_eq_Iic ht).symm
      rw [hU, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hg.integrableOn hg.integrableOn]
    · rw [intervalIntegral.integral_of_ge ht, ← sub_eq_add_neg]
      have hU : Iic 0 = Iic t ∪ Ioc t 0 := (Iic_union_Ioc_eq_Iic ht).symm
      have hadd := setIntegral_union (s := Iic t) (t := Ioc t 0)
        (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (f := g δ) (μ := volume) hg.integrableOn hg.integrableOn
      rw [← hU] at hadd
      linear_combination -hadd
  rw [hEq]
  exact continuous_const.add
    (intervalIntegral.continuous_primitive (fun a b => (continuous_g δ).intervalIntegrable a b) 0)

private lemma integral_Iic_add_Ioi {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    H δ t + ∫ s in Ioi t, g δ s = C δ := by
  rw [H, C, ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    (integrable_g hδ).integrableOn (integrable_g hδ).integrableOn,
    Iic_union_Ioi, setIntegral_univ]

private lemma continuous_F {ε : ℝ} (hε : 0 < ε) : Continuous (F ε) := by
  have hEq : F ε = fun t => hMid ε t * (C ε - H ε t) := by
    ext t
    rw [F]
    congr 1
    linear_combination integral_Iic_add_Ioi hε t
  rw [hEq]
  exact (continuous_hMid ε).mul (continuous_const.sub (continuous_H hε))

/-! ### Unit 1: 3D Fubini Factorization on `{x : Fin 3 → ℝ | Antitone x}` -/

private noncomputable def eThree : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)))

private lemma eThree_measurePreserving : MeasurePreserving eThree volume volume :=
  ((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1)

private lemma eThree_apply (x : Fin 3 → ℝ) : eThree x = (x 1, (x 0, x 2)) := by
  simp [eThree, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.piFinTwo, Fin.succAbove]
  rfl

private lemma eThree_symm_coords (t x0 x2 : ℝ) :
    eThree.symm (t, (x0, x2)) 0 = x0 ∧
    eThree.symm (t, (x0, x2)) 1 = t ∧
    eThree.symm (t, (x0, x2)) 2 = x2 := by
  have h := eThree.apply_symm_apply (t, (x0, x2))
  rw [eThree_apply] at h
  simp only [Prod.mk.injEq] at h
  exact ⟨h.2.1, h.1, h.2.2⟩

private lemma antitone_fin3_iff (x : Fin 3 → ℝ) :
    Antitone x ↔ x 2 ≤ x 1 ∧ x 1 ≤ x 0 := by
  constructor
  · intro hx
    exact ⟨hx (by decide : (1 : Fin 3) ≤ 2), hx (by decide : (0 : Fin 3) ≤ 1)⟩
  · rintro ⟨h21, h10⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    linarith

private lemma measurableSet_antitone_fin3 :
    MeasurableSet {x : Fin 3 → ℝ | Antitone x} := by
  have hEq : {x : Fin 3 → ℝ | Antitone x} =
      {x : Fin 3 → ℝ | x 2 ≤ x 1} ∩ {x : Fin 3 → ℝ | x 1 ≤ x 0} := by
    ext x
    exact antitone_fin3_iff x
  rw [hEq]
  exact (measurableSet_le (measurable_pi_apply 2) (measurable_pi_apply 1)).inter
    (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0))

private lemma damped_eq_iterated {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    OMA.S_mo_229290.damped a₀ b₀ (η₀ ε δ) = ∫ t : ℝ, F ε t * H δ t := by
  let f : (Fin 3 → ℝ) → ℂ := fun x =>
    Complex.exp (∑ j : Fin 3, (Complex.I * (a₀ j * (x j) ^ 2 + b₀ j * x j) -
      ((η₀ ε δ j * (x j) ^ 2 : ℝ) : ℂ)))
  let S : Set (Fin 3 → ℝ) := {x | Antitone x}
  change ∫ x in S, f x = ∫ t : ℝ, F ε t * H δ t
  rw [← integral_indicator measurableSet_antitone_fin3]
  have hcomp := eThree_measurePreserving.symm.integral_comp' (g := S.indicator f)
  rw [← hcomp]
  let G : ℝ × (ℝ × ℝ) → ℂ := fun p =>
    hMid ε p.1 * ((Ici p.1).indicator (g ε) p.2.1 * (Iic p.1).indicator (g δ) p.2.2)
  have hG_eq : ∀ p : ℝ × (ℝ × ℝ), S.indicator f (eThree.symm p) = G p := by
    rintro ⟨t, x0, x2⟩
    obtain ⟨h0, h1, h2⟩ := eThree_symm_coords t x0 x2
    by_cases hcond : x2 ≤ t ∧ t ≤ x0
    · have hmem : eThree.symm (t, (x0, x2)) ∈ S := by
        show Antitone (eThree.symm (t, (x0, x2)))
        rw [antitone_fin3_iff, h0, h1, h2]
        exact hcond
      rw [Set.indicator_of_mem hmem]
      simp only [G, Set.indicator_of_mem (show x0 ∈ Ici t from hcond.2),
        Set.indicator_of_mem (show x2 ∈ Iic t from hcond.1)]
      simp only [f, Fin.sum_univ_three, a₀, b₀, η₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, h0, h1, h2, g, Φ, hMid, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · have hnot : eThree.symm (t, (x0, x2)) ∉ S := by
        show ¬ Antitone (eThree.symm (t, (x0, x2)))
        rw [antitone_fin3_iff, h0, h1, h2]
        exact hcond
      rw [Set.indicator_of_notMem hnot]
      simp only [G]
      by_cases h1' : t ≤ x0
      · have h2' : ¬ x2 ≤ t := fun h => hcond ⟨h, h1'⟩
        simp [Set.indicator_of_notMem (show x2 ∉ Iic t from h2')]
      · simp [Set.indicator_of_notMem (show x0 ∉ Ici t from h1')]
  simp_rw [hG_eq]
  have hG_meas : AEStronglyMeasurable G volume := by
    have h1 : Measurable (fun p : ℝ × (ℝ × ℝ) => hMid ε p.1) :=
      (continuous_hMid ε).measurable.comp measurable_fst
    have h2 : Measurable (fun p : ℝ × (ℝ × ℝ) => (Ici p.1).indicator (g ε) p.2.1) := by
      have hEq : (fun p : ℝ × (ℝ × ℝ) => (Ici p.1).indicator (g ε) p.2.1) =
          {p : ℝ × (ℝ × ℝ) | p.1 ≤ p.2.1}.indicator (fun p => g ε p.2.1) := by
        ext p; by_cases h : p.1 ≤ p.2.1 <;> simp [h]
      rw [hEq]
      exact ((continuous_g ε).measurable.comp (measurable_fst.comp measurable_snd)).indicator
        (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
    have h3 : Measurable (fun p : ℝ × (ℝ × ℝ) => (Iic p.1).indicator (g δ) p.2.2) := by
      have hEq : (fun p : ℝ × (ℝ × ℝ) => (Iic p.1).indicator (g δ) p.2.2) =
          {p : ℝ × (ℝ × ℝ) | p.2.2 ≤ p.1}.indicator (fun p => g δ p.2.2) := by
        ext p; by_cases h : p.2.2 ≤ p.1 <;> simp [h]
      rw [hEq]
      exact ((continuous_g δ).measurable.comp (measurable_snd.comp measurable_snd)).indicator
        (measurableSet_le (measurable_snd.comp measurable_snd) measurable_fst)
    exact (h1.mul (h2.mul h3)).aestronglyMeasurable
  have hG_int : Integrable G volume := by
    have hdom : Integrable (fun p : ℝ × (ℝ × ℝ) =>
        Real.exp (-ε * p.1 ^ 2) * (Real.exp (-ε * p.2.1 ^ 2) * Real.exp (-δ * p.2.2 ^ 2)))
        volume := by
      have hinner : Integrable (fun q : ℝ × ℝ =>
          Real.exp (-ε * q.1 ^ 2) * Real.exp (-δ * q.2 ^ 2)) volume :=
        (integrable_exp_neg_mul_sq hε).mul_prod (integrable_exp_neg_mul_sq hδ)
      exact (integrable_exp_neg_mul_sq hε).mul_prod hinner
    refine hdom.mono' hG_meas ?_
    filter_upwards with ⟨t, x0, x2⟩
    simp only [G, norm_mul, norm_hMid, neg_mul]
    gcongr
    · by_cases hx : x0 ∈ Ici t
      · rw [Set.indicator_of_mem hx, norm_g]
      · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
    · by_cases hx : x2 ∈ Iic t
      · rw [Set.indicator_of_mem hx, norm_g]
      · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
  change ∫ p : ℝ × (ℝ × ℝ), G p ∂(volume.prod volume) = ∫ t : ℝ, F ε t * H δ t
  rw [integral_prod G hG_int]
  congr 1
  ext t
  simp only [G]
  rw [integral_const_mul]
  change hMid ε t * ∫ q : ℝ × ℝ,
      (Ici t).indicator (g ε) q.1 * (Iic t).indicator (g δ) q.2 ∂(volume.prod volume) =
    F ε t * H δ t
  rw [integral_prod_mul, integral_indicator measurableSet_Ici,
    integral_indicator measurableSet_Iic, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  simp only [F, H, mul_assoc]

/-! ### Unit 2: Nonzero Exact Gaussian `C δ` and `L¹` Integrability of `R δ` -/

private lemma C_ne_zero {δ : ℝ} (hδ : 0 < δ) : C δ ≠ 0 := by
  have hEq : g δ = fun x : ℝ =>
      Complex.exp ((Complex.I - (δ : ℂ)) * (x : ℂ) ^ 2 + Complex.I * (x : ℂ) + 0) := by
    ext x
    rw [g, Φ]
    congr 1
    push_cast
    ring
  have hb : (Complex.I - (δ : ℂ)).re < 0 := by simp [hδ]
  rw [C, hEq, integral_cexp_quadratic hb Complex.I 0]
  have hne : -(Complex.I - (δ : ℂ)) ≠ 0 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
    linarith
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [Ne, Complex.cpow_eq_zero_iff]
  push Not
  intro hdiv
  exact absurd hdiv (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hne)

private lemma gauss_tail_Ioi {δ t : ℝ} (hδ : 0 < δ) (ht : 1 ≤ t) :
    ∫ x in Ioi t, Real.exp (-(δ * x ^ 2)) ≤ (2 * δ)⁻¹ * Real.exp (-(δ * t ^ 2)) := by
  let f : ℝ → ℝ := fun x => -(2 * δ)⁻¹ * Real.exp (-(δ * x ^ 2))
  have h2δ : (2 * δ) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Ioi t, HasDerivAt f (x * Real.exp (-(δ * x ^ 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -(δ * y ^ 2)) (-(2 * δ * x)) x :=
      (((hasDerivAt_pow 2 x).const_mul δ).neg).congr_deriv (by norm_num; ring)
    exact ((h1.exp).const_mul (-(2 * δ)⁻¹)).congr_deriv (by field_simp [h2δ])
  have hf_cont : ContinuousWithinAt f (Ici t) t := by
    have : Continuous f := by unfold f; fun_prop
    exact this.continuousWithinAt
  have h_tendsto : Tendsto f atTop (𝓝 0) := by
    simpa [f] using (tendsto_exp_neg_mul_sq_atTop hδ).const_mul (-(2 * δ)⁻¹)
  have hint_x : IntegrableOn (fun x : ℝ => x * Real.exp (-(δ * x ^ 2))) (Ioi t) := by
    have hfull : Integrable (fun x : ℝ => x * Real.exp (-(δ * x ^ 2))) := by
      simpa [neg_mul] using integrable_rpow_mul_exp_neg_mul_sq hδ (show (-1 : ℝ) < 1 by norm_num)
    exact hfull.integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hf_cont hderiv hint_x h_tendsto
  have hval : ∫ x in Ioi t, x * Real.exp (-(δ * x ^ 2)) =
      (2 * δ)⁻¹ * Real.exp (-(δ * t ^ 2)) := by
    rw [hftc]; simp [f]
  rw [← hval]
  refine setIntegral_mono_on ?_ hint_x measurableSet_Ioi ?_
  · exact (integrable_exp_neg_mul_sq hδ).mono' (by fun_prop)
      (by filter_upwards with x; simp [neg_mul]) |>.integrableOn
  · intro x hx
    have hx1 : 1 ≤ x := le_trans ht (le_of_lt hx)
    nlinarith [Real.exp_pos (-(δ * x ^ 2))]

private lemma gauss_tail_Iic {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -1) :
    ∫ x in Iic t, Real.exp (-(δ * x ^ 2)) ≤ (2 * δ)⁻¹ * Real.exp (-(δ * t ^ 2)) := by
  let f : ℝ → ℝ := fun x => (2 * δ)⁻¹ * Real.exp (-(δ * x ^ 2))
  have h2δ : (2 * δ) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Iio t, HasDerivAt f ((-x) * Real.exp (-(δ * x ^ 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => -(δ * y ^ 2)) (-(2 * δ * x)) x :=
      (((hasDerivAt_pow 2 x).const_mul δ).neg).congr_deriv (by norm_num; ring)
    exact ((h1.exp).const_mul (2 * δ)⁻¹).congr_deriv (by field_simp [h2δ])
  have hf_cont : ContinuousWithinAt f (Iic t) t := by
    have : Continuous f := by unfold f; fun_prop
    exact this.continuousWithinAt
  have h_tendsto : Tendsto f atBot (𝓝 0) := by
    simpa [f] using (tendsto_exp_neg_mul_sq_atBot hδ).const_mul (2 * δ)⁻¹
  have hint_x : IntegrableOn (fun x : ℝ => (-x) * Real.exp (-(δ * x ^ 2))) (Iic t) := by
    have hfull : Integrable (fun x : ℝ => x * Real.exp (-(δ * x ^ 2))) := by
      simpa [neg_mul] using integrable_rpow_mul_exp_neg_mul_sq hδ (show (-1 : ℝ) < 1 by norm_num)
    simpa [neg_mul] using hfull.neg.integrableOn
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto hf_cont hderiv hint_x h_tendsto
  have hval : ∫ x in Iic t, (-x) * Real.exp (-(δ * x ^ 2)) =
      (2 * δ)⁻¹ * Real.exp (-(δ * t ^ 2)) := by
    rw [hftc]; simp [f]
  rw [← hval]
  refine setIntegral_mono_on ?_ hint_x measurableSet_Iic ?_
  · exact (integrable_exp_neg_mul_sq hδ).mono' (by fun_prop)
      (by filter_upwards with x; simp [neg_mul]) |>.integrableOn
  · intro x hx
    have hx1 : 1 ≤ -x := by linarith [Set.mem_Iic.mp hx]
    nlinarith [Real.exp_pos (-(δ * x ^ 2))]

private lemma integrable_R {δ : ℝ} (hδ : 0 < δ) : Integrable (R δ) := by
  have hmeas : AEStronglyMeasurable (R δ) volume :=
    ((continuous_H hδ).measurable.sub
      (measurable_const.indicator measurableSet_Ioi)).aestronglyMeasurable
  let M : ℝ := (2 * δ)⁻¹ + (∫ s : ℝ, Real.exp (-(δ * s ^ 2))) * Real.exp δ
  have hdom : Integrable (fun t : ℝ => M * Real.exp (-δ * t ^ 2)) :=
    (integrable_exp_neg_mul_sq hδ).const_mul M
  refine hdom.mono' hmeas ?_
  filter_upwards with t
  have hIpos : 0 ≤ ∫ s : ℝ, Real.exp (-(δ * s ^ 2)) :=
    integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hIint : Integrable (fun s : ℝ => Real.exp (-(δ * s ^ 2))) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq hδ
  have h2δ : 0 ≤ (2 * δ)⁻¹ := by positivity
  by_cases h1 : 1 < t
  · have hRt : R δ t = -(∫ s in Ioi t, g δ s) := by
      rw [R, Set.indicator_of_mem (show t ∈ Ioi (1 : ℝ) from h1)]
      linear_combination integral_Iic_add_Ioi hδ t
    rw [hRt, norm_neg]
    calc ‖∫ s in Ioi t, g δ s‖
        ≤ ∫ s in Ioi t, ‖g δ s‖ := norm_integral_le_integral_norm _
      _ = ∫ s in Ioi t, Real.exp (-(δ * s ^ 2)) := by simp_rw [norm_g]
      _ ≤ (2 * δ)⁻¹ * Real.exp (-(δ * t ^ 2)) := gauss_tail_Ioi hδ h1.le
      _ ≤ M * Real.exp (-δ * t ^ 2) := by
          rw [neg_mul]
          have hM : (2 * δ)⁻¹ ≤ M := by
            dsimp [M]; linarith [mul_nonneg hIpos (Real.exp_pos δ).le]
          exact mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le
  · push Not at h1
    have hRt : R δ t = H δ t := by
      rw [R, Set.indicator_of_notMem (by simp [h1]), sub_zero]
    rw [hRt]
    by_cases h2 : t ≤ -1
    · calc ‖H δ t‖
          ≤ ∫ s in Iic t, ‖g δ s‖ := norm_integral_le_integral_norm _
        _ = ∫ s in Iic t, Real.exp (-(δ * s ^ 2)) := by simp_rw [norm_g]
        _ ≤ (2 * δ)⁻¹ * Real.exp (-(δ * t ^ 2)) := gauss_tail_Iic hδ h2
        _ ≤ M * Real.exp (-δ * t ^ 2) := by
            rw [neg_mul]
            have hM : (2 * δ)⁻¹ ≤ M := by
              dsimp [M]; linarith [mul_nonneg hIpos (Real.exp_pos δ).le]
            exact mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le
    · push Not at h2
      have htsq : t ^ 2 ≤ 1 := by nlinarith
      have hexp1 : 1 ≤ Real.exp δ * Real.exp (-δ * t ^ 2) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc ‖H δ t‖
          ≤ ∫ s in Iic t, ‖g δ s‖ := norm_integral_le_integral_norm _
        _ = ∫ s in Iic t, Real.exp (-(δ * s ^ 2)) := by simp_rw [norm_g]
        _ ≤ ∫ s : ℝ, Real.exp (-(δ * s ^ 2)) :=
            setIntegral_le_integral hIint (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        _ ≤ (∫ s : ℝ, Real.exp (-(δ * s ^ 2))) * (Real.exp δ * Real.exp (-δ * t ^ 2)) := by
            nlinarith
        _ = ((∫ s : ℝ, Real.exp (-(δ * s ^ 2))) * Real.exp δ) * Real.exp (-δ * t ^ 2) := by ring
        _ ≤ M * Real.exp (-δ * t ^ 2) := by
            have hM : (∫ s : ℝ, Real.exp (-(δ * s ^ 2))) * Real.exp δ ≤ M := by
              dsimp [M]; linarith
            exact mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le

/-! ### Unit 3: Uniform Damped Fresnel Bound `‖F ε t‖ ≤ 6` -/

private lemma hasDerivAt_Φ (ε x : ℝ) : HasDerivAt (Φ ε) (Φ' ε x) x := by
  have h1r : HasDerivAt (fun y : ℝ => y ^ 2 + y) (2 * x + 1) x :=
    ((hasDerivAt_pow 2 x).add (hasDerivAt_id x)).congr_deriv (by norm_num)
  have h2r : HasDerivAt (fun y : ℝ => ε * y ^ 2) (2 * ε * x) x :=
    ((hasDerivAt_pow 2 x).const_mul ε).congr_deriv (by norm_num; ring)
  have hsub := ((h1r.ofReal_comp).const_mul Complex.I).sub h2r.ofReal_comp
  have hfun : ((fun y : ℝ => Complex.I * ((y ^ 2 + y : ℝ) : ℂ)) -
      fun y : ℝ => ((ε * y ^ 2 : ℝ) : ℂ)) = Φ ε := by
    ext y; simp [Φ]
  rw [hfun] at hsub
  exact hsub.congr_deriv (by simp only [Φ']; push_cast; ring)

private lemma hasDerivAt_Φ' (ε x : ℝ) : HasDerivAt (Φ' ε) (Φ'' ε) x := by
  have h1r : HasDerivAt (fun y : ℝ => y + 1 / 2) 1 x := (hasDerivAt_id x).add_const (1 / 2)
  have h2r : HasDerivAt (fun y : ℝ => 2 * ε * y) (2 * ε) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * ε)
  have hsub := ((h1r.ofReal_comp).const_mul (2 * Complex.I)).sub h2r.ofReal_comp
  have hfun : ((fun y : ℝ => 2 * Complex.I * ((y + 1 / 2 : ℝ) : ℂ)) -
      fun y : ℝ => ((2 * ε * y : ℝ) : ℂ)) = Φ' ε := by
    ext y; simp only [Pi.sub_apply, Φ']; push_cast; ring
  rw [hfun] at hsub
  exact hsub.congr_deriv (by simp only [Φ'']; push_cast; ring)

private lemma hasDerivAt_g (ε x : ℝ) : HasDerivAt (g ε) (Φ' ε x * g ε x) x := by
  have h := (Complex.hasDerivAt_exp (Φ ε x)).scomp x (hasDerivAt_Φ ε x)
  exact h.congr_deriv (by simp [g, smul_eq_mul, mul_comm])

private lemma Φ'_im (ε x : ℝ) : (Φ' ε x).im = 2 * x + 1 := by
  unfold Φ'
  simp [Complex.sub_im, Complex.mul_im]
  ring

private lemma Φ'_re (ε x : ℝ) : (Φ' ε x).re = -(2 * ε * x) := by
  unfold Φ'
  simp [Complex.sub_re, Complex.mul_re]

private lemma norm_Φ'_ge_abs (ε x : ℝ) : |2 * x + 1| ≤ ‖Φ' ε x‖ := by
  rw [← Φ'_im ε x]
  exact Complex.abs_im_le_norm (Φ' ε x)

private lemma Φ'_ne_zero_of_ne {ε x : ℝ} (hx : 2 * x + 1 ≠ 0) : Φ' ε x ≠ 0 := by
  intro h
  have := norm_Φ'_ge_abs ε x
  rw [h, norm_zero] at this
  exact hx (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))

private lemma norm_Φ''_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) : ‖Φ'' ε‖ ≤ 3 := by
  calc ‖Φ'' ε‖ = ‖2 * Complex.I - 2 * (ε : ℂ)‖ := rfl
    _ ≤ ‖2 * Complex.I‖ + ‖2 * (ε : ℂ)‖ := norm_sub_le _ _
    _ = 2 + 2 * ε := by
        simp [Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    _ ≤ 3 := by linarith

private lemma integrableOn_Ioi_inv_lin_sq {A : ℝ} (hA : 1 ≤ A) :
    IntegrableOn (fun x : ℝ => ((2 * x + 1) ^ 2)⁻¹) (Ioi A) := by
  have hpow : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi A) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
  refine hpow.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hx0.le, Real.rpow_two]
  exact inv_anti₀ (by positivity) (by nlinarith)

private lemma integral_Ioi_inv_lin_sq {A : ℝ} (hA : 1 ≤ A) :
    ∫ x in Ioi A, ((2 * x + 1) ^ 2)⁻¹ = (2 * (2 * A + 1))⁻¹ := by
  let f : ℝ → ℝ := fun x => -(2 * (2 * x + 1))⁻¹
  have hpos : ∀ x, A ≤ x → 0 < 2 * x + 1 := fun x hx => by linarith
  have hderiv : ∀ x ∈ Ioi A, HasDerivAt f (((2 * x + 1) ^ 2)⁻¹) x := by
    intro x hx
    have hne : 2 * x + 1 ≠ 0 := (hpos x (le_of_lt hx)).ne'
    have hlin : HasDerivAt (fun y : ℝ => 2 * (2 * y + 1)) 4 x :=
      ((((hasDerivAt_id x).const_mul 2).add_const 1).const_mul 2).congr_deriv (by ring)
    exact ((hlin.inv (by positivity)).neg).congr_deriv (by field_simp [hne]; ring)
  have hf_cont : ContinuousWithinAt f (Ici A) A := by
    have hne : 2 * (2 * A + 1) ≠ 0 := by linarith
    refine ContinuousAt.continuousWithinAt ?_
    exact ((continuousAt_const.mul
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const)).inv₀ hne).neg
  have h_tendsto : Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 2 * (2 * x + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num)
        ((Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id).atTop_add tendsto_const_nhds)
    simpa [f] using (tendsto_inv_atTop_zero.comp h1).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hf_cont hderiv
    (integrableOn_Ioi_inv_lin_sq hA) h_tendsto
  rw [hftc]; simp [f]

private lemma integrableOn_Iic_inv_lin_sq {A : ℝ} (hA : A ≤ -2) :
    IntegrableOn (fun x : ℝ => ((2 * x + 1) ^ 2)⁻¹) (Iic A) := by
  have hpow : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi (-A)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)
  have hpre : -Ioi (-A) = Iio A := by ext x; simp
  have hneg_pow : IntegrableOn (fun x : ℝ => (-x) ^ (-2 : ℝ)) (Iio A) := by
    have := hpow.comp_neg
    rwa [hpre] at this
  have hneg_pow' : IntegrableOn (fun x : ℝ => (-x) ^ (-2 : ℝ)) (Iic A) :=
    (integrableOn_congr_set_ae Iio_ae_eq_Iic).mp hneg_pow
  refine hneg_pow'.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  have hx0 : 0 < -x := by linarith [Set.mem_Iic.mp hx]
  have hx2 : -(2 * x + 1) ≥ -x := by linarith [Set.mem_Iic.mp hx]
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hx0.le, Real.rpow_two]
  exact inv_anti₀ (by positivity) (by nlinarith)

private lemma integral_Iic_inv_lin_sq {A : ℝ} (hA : A ≤ -2) :
    ∫ x in Iic A, ((2 * x + 1) ^ 2)⁻¹ = (2 * (-(2 * A + 1)))⁻¹ := by
  let f : ℝ → ℝ := fun x => -(2 * (2 * x + 1))⁻¹
  have hneg : ∀ x, x ≤ A → 2 * x + 1 < 0 := fun x hx => by linarith
  have hderiv : ∀ x ∈ Iio A, HasDerivAt f (((2 * x + 1) ^ 2)⁻¹) x := by
    intro x hx
    have hne : 2 * x + 1 ≠ 0 := (hneg x (le_of_lt hx)).ne
    have hlin : HasDerivAt (fun y : ℝ => 2 * (2 * y + 1)) 4 x :=
      ((((hasDerivAt_id x).const_mul 2).add_const 1).const_mul 2).congr_deriv (by ring)
    exact ((hlin.inv (mul_ne_zero (by norm_num) hne)).neg).congr_deriv (by field_simp [hne]; ring)
  have hf_cont : ContinuousWithinAt f (Iic A) A := by
    have hne : 2 * (2 * A + 1) ≠ 0 := by linarith
    refine ContinuousAt.continuousWithinAt ?_
    exact ((continuousAt_const.mul
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const)).inv₀ hne).neg
  have h_tendsto : Tendsto f atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -(2 * (2 * x + 1))) atBot atTop := by
      have : Tendsto (fun x : ℝ => 2 * (-x) - 1) atBot atTop :=
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_neg_atBot_atTop).atTop_add
          tendsto_const_nhds
      have h2 := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) this
      convert h2 using 1; ext x; ring
    have h2 : Tendsto (fun x : ℝ => (-(2 * (2 * x + 1)))⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h1
    convert h2 using 1; ext x; simp [f]
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto hf_cont hderiv
    (integrableOn_Iic_inv_lin_sq hA) h_tendsto
  rw [hftc]; simp only [f, sub_zero, neg_inv, mul_neg]

private lemma ibp_step1_Ioi {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∫ x in Ioi A, g ε x =
      -(g ε A / Φ' ε A) + ∫ x in Ioi A, g ε x * (Φ'' ε / (Φ' ε x) ^ 2) := by
  let u : ℝ → ℂ := fun x => (Φ' ε x)⁻¹
  let u' : ℝ → ℂ := fun x => -(Φ'' ε / (Φ' ε x) ^ 2)
  let v : ℝ → ℂ := g ε
  let v' : ℝ → ℂ := fun x => Φ' ε x * g ε x
  have hne : ∀ x, A ≤ x → Φ' ε x ≠ 0 := fun x hx =>
    Φ'_ne_zero_of_ne (by linarith)
  have hu : ∀ x ∈ Ioi A, HasDerivAt u (u' x) x := by
    intro x hx
    have h := (hasDerivAt_inv (hne x (le_of_lt hx))).scomp x (hasDerivAt_Φ' ε x)
    exact h.congr_deriv (by simp [u', smul_eq_mul, div_eq_mul_inv])
  have hv : ∀ x ∈ Ioi A, HasDerivAt v (v' x) x := fun x _ => hasDerivAt_g ε x
  have huv'_eq : ∀ x ∈ Ioi A, u x * v' x = g ε x := by
    intro x hx
    simp only [u, v']
    rw [← mul_assoc, inv_mul_cancel₀ (hne x (le_of_lt hx)), one_mul]
  have huv' : IntegrableOn (u * v') (Ioi A) :=
    (integrable_g hε).integrableOn.congr_fun (fun x hx => (huv'_eq x hx).symm) measurableSet_Ioi
  have hu'v : IntegrableOn (u' * v) (Ioi A) := by
    have hmeas : AEStronglyMeasurable (u' * v) (volume.restrict (Ioi A)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      have hΦ'_cont : ContinuousAt (Φ' ε) x := (hasDerivAt_Φ' ε x).continuousAt
      have hne' : (Φ' ε x) ^ 2 ≠ 0 := pow_ne_zero 2 (hne x (le_of_lt hx))
      exact ((continuousAt_const.div (hΦ'_cont.pow 2) hne').neg.mul
        (continuous_g ε).continuousAt).continuousWithinAt
    refine ((integrable_exp_neg_mul_sq hε).const_mul (‖Φ'' ε‖ / 9)).integrableOn.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hΦ : (3 : ℝ) ≤ ‖Φ' ε x‖ := by
      have := norm_Φ'_ge_abs ε x
      rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hx])] at this
      linarith [Set.mem_Ioi.mp hx]
    simp only [Pi.mul_apply, u', v, norm_mul, norm_neg, norm_div, norm_pow, norm_g, neg_mul]
    have hdiv : ‖Φ'' ε‖ / ‖Φ' ε x‖ ^ 2 ≤ ‖Φ'' ε‖ / 9 :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by nlinarith)
    exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
  have h_zero : Tendsto (u * v) (𝓝[>] A) (𝓝 (g ε A / Φ' ε A)) := by
    have hcont : ContinuousAt (u * v) A :=
      ((hasDerivAt_Φ' ε A).continuousAt.inv₀ (hne A le_rfl)).mul (continuous_g ε).continuousAt
    have hval : (u * v) A = g ε A / Φ' ε A := by simp [u, v, div_eq_inv_mul]
    rw [← hval]
    exact hcont.continuousWithinAt
  have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_exp_neg_mul_sq_atTop hε)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hΦ : (1 : ℝ) ≤ ‖Φ' ε x‖ := by
      have := norm_Φ'_ge_abs ε x
      rw [abs_of_pos (by linarith)] at this; linarith
    simp only [Pi.mul_apply, u, v, norm_mul, norm_inv, norm_g]
    calc ‖Φ' ε x‖⁻¹ * Real.exp (-(ε * x ^ 2))
        ≤ 1 * Real.exp (-(ε * x ^ 2)) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hΦ) (Real.exp_pos _).le
      _ = Real.exp (-(ε * x ^ 2)) := one_mul _
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  rw [setIntegral_congr_fun measurableSet_Ioi huv'_eq] at hibp
  rw [hibp, zero_sub]
  have hsub : -∫ x in Ioi A, u' x * v x = ∫ x in Ioi A, g ε x * (Φ'' ε / (Φ' ε x) ^ 2) := by
    rw [← integral_neg]
    congr 1; ext x; simp [u', v, mul_comm]
  rw [sub_eq_add_neg, hsub]

private lemma ibp_step1_Iic {ε A : ℝ} (hε : 0 < ε) (hA : A ≤ -2) :
    ∫ x in Iic A, g ε x =
      g ε A / Φ' ε A + ∫ x in Iic A, g ε x * (Φ'' ε / (Φ' ε x) ^ 2) := by
  let u : ℝ → ℂ := fun x => (Φ' ε x)⁻¹
  let u' : ℝ → ℂ := fun x => -(Φ'' ε / (Φ' ε x) ^ 2)
  let v : ℝ → ℂ := g ε
  let v' : ℝ → ℂ := fun x => Φ' ε x * g ε x
  have hne : ∀ x, x ≤ A → Φ' ε x ≠ 0 := fun x hx =>
    Φ'_ne_zero_of_ne (by linarith)
  have hu : ∀ x ∈ Iio A, HasDerivAt u (u' x) x := by
    intro x hx
    have h := (hasDerivAt_inv (hne x (le_of_lt hx))).scomp x (hasDerivAt_Φ' ε x)
    exact h.congr_deriv (by simp [u', smul_eq_mul, div_eq_mul_inv])
  have hv : ∀ x ∈ Iio A, HasDerivAt v (v' x) x := fun x _ => hasDerivAt_g ε x
  have huv'_eq : ∀ x ∈ Iic A, u x * v' x = g ε x := by
    intro x hx
    simp only [u, v']
    rw [← mul_assoc, inv_mul_cancel₀ (hne x hx), one_mul]
  have huv' : IntegrableOn (u * v') (Iic A) :=
    (integrable_g hε).integrableOn.congr_fun (fun x hx => (huv'_eq x hx).symm) measurableSet_Iic
  have hu'v : IntegrableOn (u' * v) (Iic A) := by
    have hmeas : AEStronglyMeasurable (u' * v) (volume.restrict (Iic A)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iic
      intro x hx
      have hΦ'_cont : ContinuousAt (Φ' ε) x := (hasDerivAt_Φ' ε x).continuousAt
      have hne' : (Φ' ε x) ^ 2 ≠ 0 := pow_ne_zero 2 (hne x hx)
      exact ((continuousAt_const.div (hΦ'_cont.pow 2) hne').neg.mul
        (continuous_g ε).continuousAt).continuousWithinAt
    refine ((integrable_exp_neg_mul_sq hε).const_mul (‖Φ'' ε‖ / 9)).integrableOn.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    have hΦ : (3 : ℝ) ≤ ‖Φ' ε x‖ := by
      have := norm_Φ'_ge_abs ε x
      rw [abs_of_neg (by linarith [Set.mem_Iic.mp hx])] at this
      linarith [Set.mem_Iic.mp hx]
    simp only [Pi.mul_apply, u', v, norm_mul, norm_neg, norm_div, norm_pow, norm_g, neg_mul]
    have hdiv : ‖Φ'' ε‖ / ‖Φ' ε x‖ ^ 2 ≤ ‖Φ'' ε‖ / 9 :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by nlinarith)
    exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
  have h_zero : Tendsto (u * v) (𝓝[<] A) (𝓝 (g ε A / Φ' ε A)) := by
    have hcont : ContinuousAt (u * v) A :=
      ((hasDerivAt_Φ' ε A).continuousAt.inv₀ (hne A le_rfl)).mul (continuous_g ε).continuousAt
    have hval : (u * v) A = g ε A / Φ' ε A := by simp [u, v, div_eq_inv_mul]
    rw [← hval]
    exact hcont.continuousWithinAt
  have h_infty : Tendsto (u * v) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_exp_neg_mul_sq_atBot hε)
    filter_upwards [eventually_le_atBot (-2 : ℝ)] with x hx
    have hΦ : (1 : ℝ) ≤ ‖Φ' ε x‖ := by
      have := norm_Φ'_ge_abs ε x
      rw [abs_of_neg (by linarith)] at this; linarith
    simp only [Pi.mul_apply, u, v, norm_mul, norm_inv, norm_g]
    calc ‖Φ' ε x‖⁻¹ * Real.exp (-(ε * x ^ 2))
        ≤ 1 * Real.exp (-(ε * x ^ 2)) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hΦ) (Real.exp_pos _).le
      _ = Real.exp (-(ε * x ^ 2)) := one_mul _
  have hibp := integral_Iic_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  rw [setIntegral_congr_fun measurableSet_Iic huv'_eq] at hibp
  rw [hibp, sub_zero]
  have hsub : -∫ x in Iic A, u' x * v x = ∫ x in Iic A, g ε x * (Φ'' ε / (Φ' ε x) ^ 2) := by
    rw [← integral_neg]
    congr 1; ext x; simp [u', v, mul_comm]
  rw [sub_eq_add_neg, hsub]

private lemma norm_integral_Ioi_g_le {ε A : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hA : 1 ≤ A) :
    ‖∫ x in Ioi A, g ε x‖ ≤ 5 / 6 := by
  rw [ibp_step1_Ioi hε0 hA]
  have hΦA : 3 ≤ ‖Φ' ε A‖ := by
    have := norm_Φ'_ge_abs ε A
    rw [abs_of_pos (by linarith)] at this; linarith
  have h1 : ‖-(g ε A / Φ' ε A)‖ ≤ 1 / 3 := by
    rw [norm_neg, norm_div]
    exact div_le_div₀ zero_le_one (norm_g_le_one hε0.le A) (by norm_num) hΦA
  have hint_lin : IntegrableOn (fun x : ℝ => 3 * ((2 * x + 1) ^ 2)⁻¹) (Ioi A) :=
    (integrableOn_Ioi_inv_lin_sq hA).const_mul 3
  have hpt : ∀ x ∈ Ioi A, ‖g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖ ≤ 3 * ((2 * x + 1) ^ 2)⁻¹ := by
    intro x hx
    have hpos : 0 < 2 * x + 1 := by linarith [Set.mem_Ioi.mp hx]
    have hΦ : 2 * x + 1 ≤ ‖Φ' ε x‖ := by
      have := norm_Φ'_ge_abs ε x
      rw [abs_of_pos hpos] at this; exact this
    have hinv : (‖Φ' ε x‖ ^ 2)⁻¹ ≤ ((2 * x + 1) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    rw [norm_mul, norm_div, norm_pow, div_eq_mul_inv]
    calc ‖g ε x‖ * (‖Φ'' ε‖ * (‖Φ' ε x‖ ^ 2)⁻¹)
        ≤ 1 * (3 * ((2 * x + 1) ^ 2)⁻¹) :=
          mul_le_mul (norm_g_le_one hε0.le x)
            (mul_le_mul (norm_Φ''_le hε0 hε1) hinv (by positivity) (by norm_num))
            (by positivity) zero_le_one
      _ = 3 * ((2 * x + 1) ^ 2)⁻¹ := one_mul _
  have h2 : ‖∫ x in Ioi A, g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖ ≤ 1 / 2 := by
    calc ‖∫ x in Ioi A, g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖
        ≤ ∫ x in Ioi A, ‖g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi A, 3 * ((2 * x + 1) ^ 2)⁻¹ := by
          have hmeas : AEStronglyMeasurable (fun x => ‖g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖)
              (volume.restrict (Ioi A)) := by
            refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
            intro x hx
            have hne' : (Φ' ε x) ^ 2 ≠ 0 :=
              pow_ne_zero 2 (Φ'_ne_zero_of_ne (by linarith [Set.mem_Ioi.mp hx]))
            exact (((continuous_g ε).continuousAt.mul
              (continuousAt_const.div ((hasDerivAt_Φ' ε x).continuousAt.pow 2) hne')).norm).continuousWithinAt
          refine setIntegral_mono_on (hint_lin.mono' hmeas (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hpt x hx)) hint_lin measurableSet_Ioi hpt
      _ = 3 * (2 * (2 * A + 1))⁻¹ := by
          rw [integral_const_mul, integral_Ioi_inv_lin_sq hA]
      _ ≤ 1 / 2 := by
          have : (6 : ℝ) ≤ 2 * (2 * A + 1) := by linarith
          have hinv : (2 * (2 * A + 1))⁻¹ ≤ (6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
          linarith
  calc ‖-(g ε A / Φ' ε A) + ∫ x in Ioi A, g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖
      ≤ ‖-(g ε A / Φ' ε A)‖ + ‖∫ x in Ioi A, g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖ := norm_add_le _ _
    _ ≤ 1 / 3 + 1 / 2 := add_le_add h1 h2
    _ = 5 / 6 := by norm_num

private lemma norm_integral_Iic_g_le {ε A : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hA : A ≤ -2) :
    ‖∫ x in Iic A, g ε x‖ ≤ 5 / 6 := by
  rw [ibp_step1_Iic hε0 hA]
  have hΦA : 3 ≤ ‖Φ' ε A‖ := by
    have := norm_Φ'_ge_abs ε A
    rw [abs_of_neg (by linarith)] at this; linarith
  have h1 : ‖g ε A / Φ' ε A‖ ≤ 1 / 3 := by
    rw [norm_div]
    exact div_le_div₀ zero_le_one (norm_g_le_one hε0.le A) (by norm_num) hΦA
  have hint_lin : IntegrableOn (fun x : ℝ => 3 * ((2 * x + 1) ^ 2)⁻¹) (Iic A) :=
    (integrableOn_Iic_inv_lin_sq hA).const_mul 3
  have hpt : ∀ x ∈ Iic A, ‖g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖ ≤ 3 * ((2 * x + 1) ^ 2)⁻¹ := by
    intro x hx
    have hneg : 2 * x + 1 < 0 := by linarith [Set.mem_Iic.mp hx]
    have hΦ : -(2 * x + 1) ≤ ‖Φ' ε x‖ := by
      have := norm_Φ'_ge_abs ε x
      rw [abs_of_neg hneg] at this; exact this
    have hsq : (2 * x + 1) ^ 2 ≤ ‖Φ' ε x‖ ^ 2 := by
      have h1' : (-(2 * x + 1)) ^ 2 ≤ ‖Φ' ε x‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) hΦ 2
      linarith
    have hinv : (‖Φ' ε x‖ ^ 2)⁻¹ ≤ ((2 * x + 1) ^ 2)⁻¹ :=
      inv_anti₀ (by nlinarith) hsq
    rw [norm_mul, norm_div, norm_pow, div_eq_mul_inv]
    calc ‖g ε x‖ * (‖Φ'' ε‖ * (‖Φ' ε x‖ ^ 2)⁻¹)
        ≤ 1 * (3 * ((2 * x + 1) ^ 2)⁻¹) :=
          mul_le_mul (norm_g_le_one hε0.le x)
            (mul_le_mul (norm_Φ''_le hε0 hε1) hinv (by positivity) (by norm_num))
            (by positivity) zero_le_one
      _ = 3 * ((2 * x + 1) ^ 2)⁻¹ := one_mul _
  have h2 : ‖∫ x in Iic A, g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖ ≤ 1 / 2 := by
    calc ‖∫ x in Iic A, g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖
        ≤ ∫ x in Iic A, ‖g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Iic A, 3 * ((2 * x + 1) ^ 2)⁻¹ := by
          have hmeas : AEStronglyMeasurable (fun x => ‖g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖)
              (volume.restrict (Iic A)) := by
            refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iic
            intro x hx
            have hne' : (Φ' ε x) ^ 2 ≠ 0 :=
              pow_ne_zero 2 (Φ'_ne_zero_of_ne (by linarith [Set.mem_Iic.mp hx]))
            exact (((continuous_g ε).continuousAt.mul
              (continuousAt_const.div ((hasDerivAt_Φ' ε x).continuousAt.pow 2) hne')).norm).continuousWithinAt
          refine setIntegral_mono_on (hint_lin.mono' hmeas (by
            filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hpt x hx)) hint_lin measurableSet_Iic hpt
      _ = 3 * (2 * (-(2 * A + 1)))⁻¹ := by
          rw [integral_const_mul, integral_Iic_inv_lin_sq hA]
      _ ≤ 1 / 2 := by
          have : (6 : ℝ) ≤ 2 * (-(2 * A + 1)) := by linarith
          have hinv : (2 * (-(2 * A + 1)))⁻¹ ≤ (6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
          linarith
  calc ‖g ε A / Φ' ε A + ∫ x in Iic A, g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖
      ≤ ‖g ε A / Φ' ε A‖ + ‖∫ x in Iic A, g ε x * (Φ'' ε / (Φ' ε x) ^ 2)‖ := norm_add_le _ _
    _ ≤ 1 / 3 + 1 / 2 := add_le_add h1 h2
    _ = 5 / 6 := by norm_num

private lemma norm_integral_Ioc_g_le {ε a b : ℝ} (hε : 0 ≤ ε) (hab : a ≤ b) :
    ‖∫ x in Ioc a b, g ε x‖ ≤ b - a := by
  calc ‖∫ x in Ioc a b, g ε x‖
      ≤ ∫ x in Ioc a b, ‖g ε x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc a b, (1 : ℝ) :=
        setIntegral_mono_on ((continuous_g ε).norm.integrableOn_Ioc)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc (fun x _ => norm_g_le_one hε x)
    _ = b - a := by simp [hab]

private lemma norm_F_le_six {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (t : ℝ) :
    ‖F ε t‖ ≤ 6 := by
  have hIoi : ‖∫ x in Ioi t, g ε x‖ ≤ 6 := by
    have hg := integrable_g hε0
    by_cases h1 : 1 ≤ t
    · exact (norm_integral_Ioi_g_le hε0 hε1 h1).trans (by norm_num)
    · push Not at h1
      by_cases h2 : -2 ≤ t
      · have hU : Ioi t = Ioc t 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi h1.le).symm
        rw [hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hg.integrableOn hg.integrableOn]
        calc ‖(∫ x in Ioc t 1, g ε x) + ∫ x in Ioi 1, g ε x‖
            ≤ ‖∫ x in Ioc t 1, g ε x‖ + ‖∫ x in Ioi 1, g ε x‖ := norm_add_le _ _
          _ ≤ (1 - t) + 5 / 6 :=
              add_le_add (norm_integral_Ioc_g_le hε0.le h1.le) (norm_integral_Ioi_g_le hε0 hε1 le_rfl)
          _ ≤ 6 := by linarith
      · push Not at h2
        have hU1 : Ioi t = Ioc t (-2) ∪ Ioi (-2) := (Ioc_union_Ioi_eq_Ioi h2.le).symm
        have hU2 : Ioi (-2 : ℝ) = Ioc (-2) 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
        have hU3 : Iic (-2 : ℝ) = Iic t ∪ Ioc t (-2) := (Iic_union_Ioc_eq_Iic h2.le).symm
        have hsplit3 : ∫ x in Ioc t (-2), g ε x =
            (∫ x in Iic (-2), g ε x) - ∫ x in Iic t, g ε x := by
          have h := setIntegral_union (s := Iic t) (t := Ioc t (-2))
            (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            (f := g ε) (μ := volume) hg.integrableOn hg.integrableOn
          rw [← hU3] at h
          linear_combination -h
        rw [hU1, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hg.integrableOn hg.integrableOn,
          hU2, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          hg.integrableOn hg.integrableOn, hsplit3]
        have hb1 := norm_integral_Iic_g_le hε0 hε1 (le_refl (-2 : ℝ))
        have hb2 := norm_integral_Iic_g_le hε0 hε1 h2.le
        have hb3 := norm_integral_Ioc_g_le hε0.le (show (-2 : ℝ) ≤ 1 by norm_num)
        have hb4 := norm_integral_Ioi_g_le hε0 hε1 le_rfl
        have htri1 : ‖(∫ x in Iic (-2), g ε x) - ∫ x in Iic t, g ε x‖ ≤ 5 / 6 + 5 / 6 :=
          (norm_sub_le _ _).trans (add_le_add hb1 hb2)
        have htri2 : ‖(∫ x in Ioc (-2) 1, g ε x) + ∫ x in Ioi 1, g ε x‖ ≤ (1 - (-2)) + 5 / 6 :=
          (norm_add_le _ _).trans (add_le_add hb3 hb4)
        exact (norm_add_le _ _).trans ((add_le_add htri1 htri2).trans (by norm_num))
  rw [F, norm_mul]
  calc ‖hMid ε t‖ * ‖∫ x in Ioi t, g ε x‖ ≤ 1 * 6 :=
        mul_le_mul (norm_hMid_le_one hε0.le t) hIoi (norm_nonneg _) zero_le_one
    _ = 6 := one_mul 6

/-! ### Unit 4: Two-Step Integration by Parts on `F ε t` for `t ≥ 1` -/

private lemma integrableOn_Ioi_inv_pow {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 2 ≤ k) :
    IntegrableOn (fun x : ℝ => (x ^ k)⁻¹) (Ioi t) := by
  have hk' : -((k : ℕ) : ℝ) < -1 := by
    have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    linarith
  refine (integrableOn_Ioi_rpow_of_lt hk' ht).congr_fun (fun x hx => ?_) measurableSet_Ioi
  dsimp only
  have hx0 : 0 < x := lt_trans ht hx
  rw [Real.rpow_neg hx0.le, Real.rpow_natCast]

private lemma integral_Ioi_inv_pow {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 2 ≤ k) :
    ∫ x in Ioi t, (x ^ k)⁻¹ = (((k - 1 : ℕ) : ℝ) * t ^ (k - 1))⁻¹ := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
    linarith
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    simpa using (Nat.cast_sub (show 1 ≤ k by omega) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - (1 : ℕ))
  have h1 : ∫ x in Ioi t, x ^ (-(k : ℝ)) = -t ^ (-(k : ℝ) + 1) / (-(k : ℝ) + 1) :=
    integral_Ioi_rpow_of_lt (by have : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk; linarith) ht
  have hEq : Set.EqOn (fun x : ℝ => (x ^ k)⁻¹) (fun x : ℝ => x ^ (-(k : ℝ))) (Ioi t) := by
    intro x hx
    dsimp only
    have hx0 : 0 < x := lt_trans ht hx
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, h1]
  have hexp : -(k : ℝ) + 1 = -((k - 1 : ℕ) : ℝ) := by rw [hk_cast]; ring
  rw [hexp, Real.rpow_neg ht.le, Real.rpow_natCast]
  field_simp [hk_cast ▸ hk1, pow_ne_zero (k - 1) ht.ne']

private lemma ibp_step2_Ioi {ε t : ℝ} (hε : 0 < ε) (ht : 1 ≤ t) :
    ∫ x in Ioi t, g ε x * (Φ'' ε / (Φ' ε x) ^ 2) =
      -(Φ'' ε * g ε t / (Φ' ε t) ^ 3) +
        ∫ x in Ioi t, g ε x * (3 * (Φ'' ε) ^ 2 / (Φ' ε x) ^ 4) := by
  let u : ℝ → ℂ := fun x => Φ'' ε / (Φ' ε x) ^ 3
  let u' : ℝ → ℂ := fun x => -(3 * (Φ'' ε) ^ 2 / (Φ' ε x) ^ 4)
  let v : ℝ → ℂ := g ε
  let v' : ℝ → ℂ := fun x => Φ' ε x * g ε x
  have hne : ∀ x, t ≤ x → Φ' ε x ≠ 0 := fun x hx =>
    Φ'_ne_zero_of_ne (by linarith)
  have hu : ∀ x ∈ Ioi t, HasDerivAt u (u' x) x := by
    intro x hx
    have hne_x := hne x (le_of_lt hx)
    have hpow : HasDerivAt (fun y : ℝ => (Φ' ε y) ^ 3) (3 * (Φ' ε x) ^ 2 * Φ'' ε) x :=
      ((hasDerivAt_pow 3 (Φ' ε x)).scomp x (hasDerivAt_Φ' ε x)).congr_deriv
        (by simp only [Nat.cast_ofNat, smul_eq_mul]; ring)
    have hinv : HasDerivAt (fun y : ℝ => ((Φ' ε y) ^ 3)⁻¹)
        (-(3 * (Φ' ε x) ^ 2 * Φ'' ε) / ((Φ' ε x) ^ 3) ^ 2) x :=
      ((hasDerivAt_inv (pow_ne_zero 3 hne_x)).scomp x hpow).congr_deriv
        (by simp [smul_eq_mul, div_eq_mul_inv])
    have hmul := hinv.const_mul (Φ'' ε)
    have hfun : (fun y : ℝ => Φ'' ε * ((Φ' ε y) ^ 3)⁻¹) = u := by
      ext y; simp [u, div_eq_mul_inv]
    rw [hfun] at hmul
    exact hmul.congr_deriv (by dsimp only [u']; field_simp [hne_x])
  have hv : ∀ x ∈ Ioi t, HasDerivAt v (v' x) x := fun x _ => hasDerivAt_g ε x
  have huv'_eq : ∀ x ∈ Ioi t, u x * v' x = g ε x * (Φ'' ε / (Φ' ε x) ^ 2) := by
    intro x hx
    have hne_x := hne x (le_of_lt hx)
    simp only [u, v']
    field_simp [hne_x]
  have huv' : IntegrableOn (u * v') (Ioi t) := by
    have hmeas : AEStronglyMeasurable (u * v') (volume.restrict (Ioi t)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      have hne' : (Φ' ε x) ^ 3 ≠ 0 := pow_ne_zero 3 (hne x (le_of_lt hx))
      exact ((continuousAt_const.div ((hasDerivAt_Φ' ε x).continuousAt.pow 3) hne').mul
        ((hasDerivAt_Φ' ε x).continuousAt.mul (continuous_g ε).continuousAt)).continuousWithinAt
    refine ((integrable_exp_neg_mul_sq hε).const_mul (‖Φ'' ε‖ / 4)).integrableOn.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Pi.mul_apply, huv'_eq x hx, norm_mul, norm_div, norm_pow, norm_g, neg_mul]
    have hΦ : (2 : ℝ) ≤ ‖Φ' ε x‖ := by
      have := norm_Φ'_ge_abs ε x
      rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hx])] at this
      linarith [Set.mem_Ioi.mp hx]
    have hdiv : ‖Φ'' ε‖ / ‖Φ' ε x‖ ^ 2 ≤ ‖Φ'' ε‖ / 4 :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by nlinarith)
    calc Real.exp (-(ε * x ^ 2)) * (‖Φ'' ε‖ / ‖Φ' ε x‖ ^ 2)
        ≤ Real.exp (-(ε * x ^ 2)) * (‖Φ'' ε‖ / 4) :=
          mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
      _ = ‖Φ'' ε‖ / 4 * Real.exp (-(ε * x ^ 2)) := mul_comm _ _
  have hu'v : IntegrableOn (u' * v) (Ioi t) := by
    have hmeas : AEStronglyMeasurable (u' * v) (volume.restrict (Ioi t)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      have hne' : (Φ' ε x) ^ 4 ≠ 0 := pow_ne_zero 4 (hne x (le_of_lt hx))
      exact (((continuousAt_const.div ((hasDerivAt_Φ' ε x).continuousAt.pow 4) hne').neg).mul
        (continuous_g ε).continuousAt).continuousWithinAt
    refine ((integrable_exp_neg_mul_sq hε).const_mul (3 * ‖Φ'' ε‖ ^ 2 / 16)).integrableOn.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Pi.mul_apply, u', v, norm_mul, norm_neg, norm_div, norm_pow, norm_g, neg_mul]
    have hΦ : (2 : ℝ) ≤ ‖Φ' ε x‖ := by
      have := norm_Φ'_ge_abs ε x
      rw [abs_of_pos (by linarith [Set.mem_Ioi.mp hx])] at this
      linarith [Set.mem_Ioi.mp hx]
    have hΦ4 : (16 : ℝ) ≤ ‖Φ' ε x‖ ^ 4 := by
      have h2 : (4 : ℝ) ≤ ‖Φ' ε x‖ ^ 2 := by nlinarith
      nlinarith
    have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [h3]
    have hdiv : 3 * ‖Φ'' ε‖ ^ 2 / ‖Φ' ε x‖ ^ 4 ≤ 3 * ‖Φ'' ε‖ ^ 2 / 16 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hΦ4
    exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
  have h_zero : Tendsto (u * v) (𝓝[>] t) (𝓝 (Φ'' ε * g ε t / (Φ' ε t) ^ 3)) := by
    have hcont : ContinuousAt (u * v) t :=
      (continuousAt_const.div ((hasDerivAt_Φ' ε t).continuousAt.pow 3)
        (pow_ne_zero 3 (hne t le_rfl))).mul (continuous_g ε).continuousAt
    have hval : (u * v) t = Φ'' ε * g ε t / (Φ' ε t) ^ 3 := by
      simp [u, v, div_mul_eq_mul_div]
    rw [← hval]
    exact hcont.continuousWithinAt
  have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => ‖Φ'' ε‖ * Real.exp (-(ε * x ^ 2))) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_sq_atTop hε).const_mul ‖Φ'' ε‖
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hΦ : (1 : ℝ) ≤ ‖Φ' ε x‖ := by
      have := norm_Φ'_ge_abs ε x
      rw [abs_of_pos (by linarith)] at this; linarith
    have hΦ3 : (1 : ℝ) ≤ ‖Φ' ε x‖ ^ 3 := one_le_pow₀ hΦ
    simp only [Pi.mul_apply, u, v, norm_mul, norm_div, norm_pow, norm_g]
    calc ‖Φ'' ε‖ / ‖Φ' ε x‖ ^ 3 * Real.exp (-(ε * x ^ 2))
        ≤ ‖Φ'' ε‖ / 1 * Real.exp (-(ε * x ^ 2)) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hΦ3) (Real.exp_pos _).le
      _ = ‖Φ'' ε‖ * Real.exp (-(ε * x ^ 2)) := by rw [div_one]
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  rw [setIntegral_congr_fun measurableSet_Ioi huv'_eq] at hibp
  rw [hibp, zero_sub]
  have hsub : -∫ x in Ioi t, u' x * v x =
      ∫ x in Ioi t, g ε x * (3 * (Φ'' ε) ^ 2 / (Φ' ε x) ^ 4) := by
    rw [← integral_neg]
    congr 1; ext x; simp [u', v, mul_comm]
  rw [sub_eq_add_neg, hsub]

private lemma F_ibp_decomp {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (ht : 1 ≤ t) :
    ‖F ε t - mainTerm ε t‖ ≤ (t ^ 3)⁻¹ := by
  have hF : F ε t = mainTerm ε t +
      hMid ε t * (-(Φ'' ε * g ε t / (Φ' ε t) ^ 3) +
        ∫ x in Ioi t, g ε x * (3 * (Φ'' ε) ^ 2 / (Φ' ε x) ^ 4)) := by
    rw [F, ibp_step1_Ioi hε0 ht, ibp_step2_Ioi hε0 ht, mul_add]
    congr 1
    rw [mul_neg, mul_div_assoc', hMid_mul_g, mainTerm, neg_div]
  rw [hF, add_sub_cancel_left, norm_mul]
  have ht0 : 0 < t := by linarith
  have hΦt : 2 * t ≤ ‖Φ' ε t‖ := by
    have := norm_Φ'_ge_abs ε t
    rw [abs_of_pos (by linarith)] at this; linarith
  have hΦ'' : ‖Φ'' ε‖ ≤ 3 := norm_Φ''_le hε0 hε1
  have hb1 : ‖-(Φ'' ε * g ε t / (Φ' ε t) ^ 3)‖ ≤ 3 / (8 * t ^ 3) := by
    rw [norm_neg, norm_div, norm_mul, norm_pow]
    have hnum : ‖Φ'' ε‖ * ‖g ε t‖ ≤ 3 := by
      calc ‖Φ'' ε‖ * ‖g ε t‖ ≤ 3 * 1 :=
            mul_le_mul hΦ'' (norm_g_le_one hε0.le t) (norm_nonneg _) (by norm_num)
        _ = 3 := mul_one 3
    have hden : 8 * t ^ 3 ≤ ‖Φ' ε t‖ ^ 3 := by
      have : (2 * t) ^ 3 ≤ ‖Φ' ε t‖ ^ 3 := pow_le_pow_left₀ (by positivity) hΦt 3
      linarith
    exact div_le_div₀ (by norm_num) hnum (by positivity) hden
  have hint4 : IntegrableOn (fun x : ℝ => (27 / 16 : ℝ) * (x ^ 4)⁻¹) (Ioi t) :=
    (integrableOn_Ioi_inv_pow ht0 (by norm_num : 2 ≤ 4)).const_mul (27 / 16)
  have hb2 : ‖∫ x in Ioi t, g ε x * (3 * (Φ'' ε) ^ 2 / (Φ' ε x) ^ 4)‖ ≤ 9 / (16 * t ^ 3) := by
    have hpt : ∀ x ∈ Ioi t,
        ‖g ε x * (3 * (Φ'' ε) ^ 2 / (Φ' ε x) ^ 4)‖ ≤ (27 / 16 : ℝ) * (x ^ 4)⁻¹ := by
      intro x hx
      have hx0 : 0 < x := lt_trans ht0 hx
      have hΦx : 2 * x ≤ ‖Φ' ε x‖ := by
        have := norm_Φ'_ge_abs ε x
        rw [abs_of_pos (by linarith)] at this; linarith
      have hden : 16 * x ^ 4 ≤ ‖Φ' ε x‖ ^ 4 := by
        have : (2 * x) ^ 4 ≤ ‖Φ' ε x‖ ^ 4 := pow_le_pow_left₀ (by positivity) hΦx 4
        linarith
      have hnum : 3 * ‖Φ'' ε‖ ^ 2 ≤ 27 := by nlinarith [norm_nonneg (Φ'' ε)]
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, show ‖(3 : ℂ)‖ = 3 by norm_num]
      calc ‖g ε x‖ * (3 * ‖Φ'' ε‖ ^ 2 / ‖Φ' ε x‖ ^ 4)
          ≤ 1 * (27 / (16 * x ^ 4)) := by
            refine mul_le_mul (norm_g_le_one hε0.le x)
              (div_le_div₀ (by norm_num) hnum (by positivity) hden) (by positivity) zero_le_one
        _ = (27 / 16 : ℝ) * (x ^ 4)⁻¹ := by ring
    have hmeas : AEStronglyMeasurable (fun x => ‖g ε x * (3 * (Φ'' ε) ^ 2 / (Φ' ε x) ^ 4)‖)
        (volume.restrict (Ioi t)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      have hne' : (Φ' ε x) ^ 4 ≠ 0 :=
        pow_ne_zero 4 (Φ'_ne_zero_of_ne (by linarith [Set.mem_Ioi.mp hx]))
      exact (((continuous_g ε).continuousAt.mul
        (continuousAt_const.div ((hasDerivAt_Φ' ε x).continuousAt.pow 4) hne')).norm).continuousWithinAt
    calc ‖∫ x in Ioi t, g ε x * (3 * (Φ'' ε) ^ 2 / (Φ' ε x) ^ 4)‖
        ≤ ∫ x in Ioi t, ‖g ε x * (3 * (Φ'' ε) ^ 2 / (Φ' ε x) ^ 4)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi t, (27 / 16 : ℝ) * (x ^ 4)⁻¹ :=
          setIntegral_mono_on (hint4.mono' hmeas (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact hpt x hx)) hint4 measurableSet_Ioi hpt
      _ = (27 / 16 : ℝ) * (((4 - 1 : ℕ) : ℝ) * t ^ (4 - 1))⁻¹ := by
          rw [integral_const_mul, integral_Ioi_inv_pow ht0 (by norm_num : 2 ≤ 4)]
      _ = 9 / (16 * t ^ 3) := by
          norm_num
          field_simp [ht0.ne']
          ring
  have hsum : ‖-(Φ'' ε * g ε t / (Φ' ε t) ^ 3) +
      ∫ x in Ioi t, g ε x * (3 * (Φ'' ε) ^ 2 / (Φ' ε x) ^ 4)‖ ≤ (t ^ 3)⁻¹ := by
    calc _ ≤ ‖-(Φ'' ε * g ε t / (Φ' ε t) ^ 3)‖ +
            ‖∫ x in Ioi t, g ε x * (3 * (Φ'' ε) ^ 2 / (Φ' ε x) ^ 4)‖ := norm_add_le _ _
      _ ≤ 3 / (8 * t ^ 3) + 9 / (16 * t ^ 3) := add_le_add hb1 hb2
      _ = (15 / 16 : ℝ) * (t ^ 3)⁻¹ := by ring
      _ ≤ 1 * (t ^ 3)⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (t ^ 3)⁻¹ := one_mul _
  calc ‖hMid ε t‖ * ‖-(Φ'' ε * g ε t / (Φ' ε t) ^ 3) +
          ∫ x in Ioi t, g ε x * (3 * (Φ'' ε) ^ 2 / (Φ' ε x) ^ 4)‖
      ≤ 1 * (t ^ 3)⁻¹ := mul_le_mul (norm_hMid_le_one hε0.le t) hsum (norm_nonneg _) zero_le_one
    _ = (t ^ 3)⁻¹ := one_mul _

/-! ### Unit 5: Logarithmic Blowup and Final Disproof -/

private lemma im_mainTerm_ge {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (ht : 1 ≤ t) :
    (1 / 5 : ℝ) * Real.exp (-2 * ε * t ^ 2) * t⁻¹ ≤ (mainTerm ε t).im := by
  have hre : (Φ' ε t).re = -(2 * ε * t) := Φ'_re ε t
  have him : (Φ' ε t).im = 2 * t + 1 := Φ'_im ε t
  have hns : Complex.normSq (Φ' ε t) = (2 * ε * t) ^ 2 + (2 * t + 1) ^ 2 := by
    rw [Complex.normSq_apply, hre, him]; ring
  have him_eq : (mainTerm ε t).im =
      Real.exp (-2 * ε * t ^ 2) * (2 * t + 1) / ((2 * ε * t) ^ 2 + (2 * t + 1) ^ 2) := by
    simp only [mainTerm, neg_div, Complex.neg_im, Complex.div_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, zero_div, zero_sub, neg_neg, him, hns]
  rw [him_eq]
  have ht0 : 0 < t := by linarith
  have hden_pos : 0 < (2 * ε * t) ^ 2 + (2 * t + 1) ^ 2 := by positivity
  have hden_le : (2 * ε * t) ^ 2 + (2 * t + 1) ^ 2 ≤ 10 * t ^ 2 := by
    have h2εt : 2 * ε * t ≤ t := by nlinarith
    have h1 : (2 * ε * t) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) h2εt 2
    have h2 : (2 * t + 1) ^ 2 ≤ 9 * t ^ 2 := by nlinarith
    linarith
  have hnum_ge : 2 * t ≤ 2 * t + 1 := by linarith
  have hfrac : (1 / 5 : ℝ) * t⁻¹ ≤ (2 * t + 1) / ((2 * ε * t) ^ 2 + (2 * t + 1) ^ 2) := by
    rw [one_div, div_eq_mul_inv, le_mul_inv_iff₀ hden_pos]
    calc (5 : ℝ)⁻¹ * t⁻¹ * ((2 * ε * t) ^ 2 + (2 * t + 1) ^ 2)
        ≤ (5 : ℝ)⁻¹ * t⁻¹ * (10 * t ^ 2) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = 2 * t := by field_simp [ht0.ne']; ring
      _ ≤ 2 * t + 1 := hnum_ge
  calc (1 / 5 : ℝ) * Real.exp (-2 * ε * t ^ 2) * t⁻¹
      = Real.exp (-2 * ε * t ^ 2) * ((1 / 5 : ℝ) * t⁻¹) := by ring
    _ ≤ Real.exp (-2 * ε * t ^ 2) * ((2 * t + 1) / ((2 * ε * t) ^ 2 + (2 * t + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le
    _ = Real.exp (-2 * ε * t ^ 2) * (2 * t + 1) / ((2 * ε * t) ^ 2 + (2 * t + 1) ^ 2) := by
        ring

private lemma integrableOn_mainTerm {ε : ℝ} (hε0 : 0 < ε) :
    IntegrableOn (mainTerm ε) (Ioi 1) := by
  have hmeas : AEStronglyMeasurable (mainTerm ε) (volume.restrict (Ioi 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have hne : Φ' ε t ≠ 0 := Φ'_ne_zero_of_ne (by linarith [Set.mem_Ioi.mp ht])
    have hnum : ContinuousAt (fun s : ℝ => -((Real.exp (-2 * ε * s ^ 2) : ℝ) : ℂ)) t := by
      fun_prop
    exact (hnum.div (hasDerivAt_Φ' ε t).continuousAt hne).continuousWithinAt
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(2 * ε) * t ^ 2)) (Ioi 1) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < 2 * ε)).integrableOn
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [mainTerm, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hΦ : (1 : ℝ) ≤ ‖Φ' ε t‖ := by
    have := norm_Φ'_ge_abs ε t
    rw [abs_of_pos (by linarith [Set.mem_Ioi.mp ht])] at this; linarith [Set.mem_Ioi.mp ht]
  have hexp_eq : -2 * ε * t ^ 2 = -(2 * ε) * t ^ 2 := by ring
  rw [hexp_eq]
  exact div_le_self (Real.exp_pos _).le hΦ

private lemma integrableOn_F {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    IntegrableOn (F ε) (Ioi 1) := by
  have hdiff : IntegrableOn (fun t => F ε t - mainTerm ε t) (Ioi 1) := by
    have hmeas : AEStronglyMeasurable (fun t => F ε t - mainTerm ε t)
        (volume.restrict (Ioi 1)) :=
      (continuous_F hε0).aestronglyMeasurable.sub (integrableOn_mainTerm hε0).aestronglyMeasurable
    refine (integrableOn_Ioi_inv_pow zero_lt_one (by norm_num : 2 ≤ 3)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact F_ibp_decomp hε0 hε1 (le_of_lt ht)
  exact (hdiff.add (integrableOn_mainTerm hε0)).congr_fun
    (fun t _ => by simp) measurableSet_Ioi

private lemma norm_integral_F_Ioi_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    (1 / 5 : ℝ) * Real.exp (-2) * Real.log (Real.sqrt ε)⁻¹ - 1 / 2 ≤
      ‖∫ t in Ioi 1, F ε t‖ := by
  have hεhalf : ε ≤ 1 / 2 := by linarith
  have hF_int := integrableOn_F hε0 hεhalf
  have hM_int := integrableOn_mainTerm hε0
  have hE_int : IntegrableOn (fun t => F ε t - mainTerm ε t) (Ioi 1) := hF_int.sub hM_int
  have hE_bound : ‖∫ t in Ioi 1, (F ε t - mainTerm ε t)‖ ≤ 1 / 2 := by
    calc ‖∫ t in Ioi 1, (F ε t - mainTerm ε t)‖
        ≤ ∫ t in Ioi 1, ‖F ε t - mainTerm ε t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi 1, (t ^ 3)⁻¹ :=
          setIntegral_mono_on hE_int.norm
            (integrableOn_Ioi_inv_pow zero_lt_one (by norm_num : 2 ≤ 3)) measurableSet_Ioi
            (fun t ht => F_ibp_decomp hε0 hεhalf (le_of_lt ht))
      _ = 1 / 2 := by
          rw [integral_Ioi_inv_pow zero_lt_one (by norm_num : 2 ≤ 3)]
          norm_num
  set B : ℝ := (Real.sqrt ε)⁻¹
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hB_gt : 1 < B := by
    rw [one_lt_inv₀ hsq_pos]
    calc Real.sqrt ε ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hε1
      _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < 1 := by norm_num
  have hIm_ge : (1 / 5 : ℝ) * Real.exp (-2) * Real.log B ≤
      (∫ t in Ioi 1, mainTerm ε t).im := by
    have hcomm : (∫ t in Ioi 1, mainTerm ε t).im = ∫ t in Ioi 1, (mainTerm ε t).im :=
      (Complex.imCLM.integral_comp_comm hM_int).symm
    rw [hcomm]
    have hIm_int : IntegrableOn (fun t => (mainTerm ε t).im) (Ioi 1) :=
      Complex.imCLM.integrable_comp hM_int
    have hIm_nonneg : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ (mainTerm ε t).im := fun t ht => by
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      exact le_trans (by positivity) (im_mainTerm_ge hε0 hεhalf (le_of_lt ht))
    have hsub : ∫ t in Ioc 1 B, (mainTerm ε t).im ≤ ∫ t in Ioi 1, (mainTerm ε t).im :=
      setIntegral_mono_set hIm_int
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hIm_nonneg t ht)
        (Eventually.of_forall (fun _ h => h.1))
    have hlow_int : IntegrableOn (fun t : ℝ => (1 / 5 : ℝ) * Real.exp (-2) * t⁻¹) (Ioc 1 B) := by
      have hcont : ContinuousOn (fun t : ℝ => (1 / 5 : ℝ) * Real.exp (-2) * t⁻¹) (Icc 1 B) := by
        intro t ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        exact (continuousAt_const.mul (continuousAt_id.inv₀ ht0)).continuousWithinAt
      exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hlow_le : ∫ t in Ioc 1 B, (1 / 5 : ℝ) * Real.exp (-2) * t⁻¹ ≤
        ∫ t in Ioc 1 B, (mainTerm ε t).im := by
      refine setIntegral_mono_on hlow_int
        (hIm_int.mono_set (fun _ h => h.1)) measurableSet_Ioc ?_
      intro t ht
      have ht1 : 1 ≤ t := le_of_lt ht.1
      have htsq : t ^ 2 ≤ ε⁻¹ := by
        have h1 : t ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by linarith) ht.2 2
        have hB2 : B ^ 2 = ε⁻¹ := by
          dsimp [B]; rw [inv_pow, Real.sq_sqrt hε0.le]
        rwa [hB2] at h1
      have hexp : Real.exp (-2) ≤ Real.exp (-2 * ε * t ^ 2) := by
        apply Real.exp_le_exp.mpr
        have : ε * t ^ 2 ≤ 1 := by
          calc ε * t ^ 2 ≤ ε * ε⁻¹ := mul_le_mul_of_nonneg_left htsq hε0.le
            _ = 1 := mul_inv_cancel₀ hε0.ne'
        linarith
      calc (1 / 5 : ℝ) * Real.exp (-2) * t⁻¹
          ≤ (1 / 5 : ℝ) * Real.exp (-2 * ε * t ^ 2) * t⁻¹ := by
            gcongr
        _ ≤ (mainTerm ε t).im := im_mainTerm_ge hε0 hεhalf ht1
    have hlog_eq : ∫ t in Ioc 1 B, (1 / 5 : ℝ) * Real.exp (-2) * t⁻¹ =
        (1 / 5 : ℝ) * Real.exp (-2) * Real.log B := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hB_gt.le,
        integral_inv_of_pos zero_lt_one (lt_trans zero_lt_one hB_gt), div_one]
    linarith
  have hnorm_M : (1 / 5 : ℝ) * Real.exp (-2) * Real.log B ≤ ‖∫ t in Ioi 1, mainTerm ε t‖ :=
    le_trans hIm_ge (le_trans (le_abs_self _) (Complex.abs_im_le_norm _))
  have hsplit : ∫ t in Ioi 1, F ε t =
      (∫ t in Ioi 1, mainTerm ε t) + ∫ t in Ioi 1, (F ε t - mainTerm ε t) := by
    rw [← integral_add hM_int hE_int]
    congr 1; ext t; ring
  have hrev : ‖∫ t in Ioi 1, mainTerm ε t‖ - ‖∫ t in Ioi 1, (F ε t - mainTerm ε t)‖ ≤
      ‖∫ t in Ioi 1, F ε t‖ := by
    have hdiff_eq : (∫ t in Ioi 1, F ε t) - ∫ t in Ioi 1, (F ε t - mainTerm ε t) =
        ∫ t in Ioi 1, mainTerm ε t := by rw [hsplit]; ring
    have h1 := norm_add_le (∫ t in Ioi 1, F ε t) (-(∫ t in Ioi 1, (F ε t - mainTerm ε t)))
    rw [← sub_eq_add_neg, hdiff_eq, norm_neg] at h1
    linarith
  linarith

private lemma integrable_F_mul_R {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ : 0 < δ) :
    Integrable (fun t => F ε t * R δ t) := by
  refine ((integrable_R hδ).norm.const_mul 6).mono'
    ((continuous_F hε0).aestronglyMeasurable.mul (integrable_R hδ).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_F_le_six hε0 hε1 t) (norm_nonneg _)

private lemma damped_split {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ : 0 < δ) :
    OMA.S_mo_229290.damped a₀ b₀ (η₀ ε δ) =
      C δ * (∫ t in Ioi 1, F ε t) + ∫ t : ℝ, F ε t * R δ t := by
  rw [damped_eq_iterated hε0 hδ]
  have hFR : Integrable (fun t => F ε t * R δ t) := integrable_F_mul_R hε0 hε1 hδ
  have hFC : Integrable (fun t => F ε t * (Ioi (1 : ℝ)).indicator (fun _ => C δ) t) := by
    have hEq : (fun t => F ε t * (Ioi (1 : ℝ)).indicator (fun _ => C δ) t) =
        (Ioi (1 : ℝ)).indicator (fun t => F ε t * C δ) := by
      ext t; by_cases h : t ∈ Ioi (1 : ℝ) <;> simp [h]
    rw [hEq, integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_F hε0 hε1).mul_const (C δ)
  have hpt : (fun t => F ε t * H δ t) =
      fun t => F ε t * (Ioi (1 : ℝ)).indicator (fun _ => C δ) t + F ε t * R δ t := by
    ext t; simp [R, mul_sub]
  rw [hpt, integral_add hFC hFR]
  congr 1
  have hEq : (fun t => F ε t * (Ioi (1 : ℝ)).indicator (fun _ => C δ) t) =
      (Ioi (1 : ℝ)).indicator (fun t => C δ * F ε t) := by
    ext t; by_cases h : t ∈ Ioi (1 : ℝ) <;> simp [h, mul_comm]
  rw [hEq, integral_indicator measurableSet_Ioi, integral_const_mul]

private theorem mo_229290_disproof :
    ¬ (∀ (n : ℕ), 0 < n → ∀ (a b : Fin n → ℝ),
        (∀ j, a j ≠ 0 ∧ b j ≠ 0) →
        ∃ L : ℂ, Tendsto (OMA.S_mo_229290.damped a b)
          (𝓝[{η : Fin n → ℝ | ∀ j, 0 < η j}] 0) (𝓝 L)) := by
  intro hmain
  obtain ⟨L, hL⟩ := hmain 3 (by norm_num) a₀ b₀ a₀_b₀_ne_zero
  have hball : Metric.ball L 1 ∈ 𝓝 L := Metric.ball_mem_nhds L zero_lt_one
  have hev := hL hball
  rw [Filter.mem_map, mem_nhdsWithin] at hev
  obtain ⟨U, hU_open, h0U, hU_sub⟩ := hev
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  set δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hC_pos : 0 < ‖C δ‖ := norm_pos_iff.mpr (C_ne_zero hδ_pos)
  set I_R : ℝ := ∫ t : ℝ, ‖R δ t‖
  set c0 : ℝ := (1 / 5 : ℝ) * Real.exp (-2)
  have hc0_pos : 0 < c0 := by positivity
  set M : ℝ := ((‖L‖ + 2 + 6 * I_R) / ‖C δ‖ + 1 / 2) / c0
  set ε : ℝ := min (δ / 2) (Real.exp (-2 * M))
  have hε_pos : 0 < ε := lt_min (by linarith) (Real.exp_pos _)
  have hε_le_qtr : ε ≤ 1 / 4 := le_trans (min_le_left _ _) (by linarith)
  have hε_le_half : ε ≤ 1 / 2 := by linarith
  have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη_in : η₀ ε δ ∈ U ∩ {η : Fin 3 → ℝ | ∀ j, 0 < η j} := by
    refine ⟨hrU ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
      intro j
      fin_cases j
      · simpa [η₀, Real.norm_of_nonneg hε_pos.le] using hε_lt_r
      · simpa [η₀, Real.norm_of_nonneg hε_pos.le] using hε_lt_r
      · simpa [η₀, Real.norm_of_nonneg hδ_pos.le] using hδ_lt_r
    · intro j
      fin_cases j
      · simpa [η₀] using hε_pos
      · simpa [η₀] using hε_pos
      · simpa [η₀] using hδ_pos
  have hupper : ‖OMA.S_mo_229290.damped a₀ b₀ (η₀ ε δ)‖ ≤ ‖L‖ + 1 := by
    have hmem : OMA.S_mo_229290.damped a₀ b₀ (η₀ ε δ) ∈ Metric.ball L 1 := hU_sub hη_in
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    have htri := norm_add_le (OMA.S_mo_229290.damped a₀ b₀ (η₀ ε δ) - L) L
    rw [sub_add_cancel] at htri
    linarith
  have hlog_ge : M ≤ Real.log (Real.sqrt ε)⁻¹ := by
    have hle : Real.sqrt ε ≤ Real.exp (-M) := by
      calc Real.sqrt ε ≤ Real.sqrt (Real.exp (-2 * M)) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = Real.sqrt ((Real.exp (-M)) ^ 2) := by
            congr 1; rw [← Real.exp_nat_mul]; congr 1; ring
        _ = Real.exp (-M) := Real.sqrt_sq (Real.exp_pos _).le
    have hinv : Real.exp M ≤ (Real.sqrt ε)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos M) (Real.sqrt_pos.mpr hε_pos), ← Real.exp_neg]
      exact hle
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log (Real.sqrt ε)⁻¹ := Real.log_le_log (Real.exp_pos M) hinv
  have hFR_bound : ‖∫ t : ℝ, F ε t * R δ t‖ ≤ 6 * I_R := by
    calc ‖∫ t : ℝ, F ε t * R δ t‖
        ≤ ∫ t : ℝ, ‖F ε t * R δ t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, 6 * ‖R δ t‖ := by
          refine integral_mono (integrable_F_mul_R hε_pos hε_le_half hδ_pos).norm
            ((integrable_R hδ_pos).norm.const_mul 6) ?_
          intro t
          dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_F_le_six hε_pos hε_le_half t) (norm_nonneg _)
      _ = 6 * I_R := integral_const_mul 6 _
  have hF_ge : (‖L‖ + 2 + 6 * I_R) / ‖C δ‖ ≤ ‖∫ t in Ioi 1, F ε t‖ := by
    have h1 := norm_integral_F_Ioi_ge hε_pos hε_le_qtr
    have h3 : (‖L‖ + 2 + 6 * I_R) / ‖C δ‖ + 1 / 2 ≤ c0 * Real.log (Real.sqrt ε)⁻¹ := by
      calc (‖L‖ + 2 + 6 * I_R) / ‖C δ‖ + 1 / 2
          = c0 * M := by dsimp only [M]; field_simp [hc0_pos.ne']
        _ ≤ c0 * Real.log (Real.sqrt ε)⁻¹ := mul_le_mul_of_nonneg_left hlog_ge hc0_pos.le
    dsimp only [c0] at h3
    linarith
  have hCF_ge : ‖L‖ + 2 + 6 * I_R ≤ ‖C δ * ∫ t in Ioi 1, F ε t‖ := by
    rw [norm_mul]
    calc ‖L‖ + 2 + 6 * I_R = ‖C δ‖ * ((‖L‖ + 2 + 6 * I_R) / ‖C δ‖) := by
          field_simp [hC_pos.ne']
      _ ≤ ‖C δ‖ * ‖∫ t in Ioi 1, F ε t‖ := mul_le_mul_of_nonneg_left hF_ge hC_pos.le
  have hlower : ‖L‖ + 2 ≤ ‖OMA.S_mo_229290.damped a₀ b₀ (η₀ ε δ)‖ := by
    rw [damped_split hε_pos hε_le_half hδ_pos]
    have htri := norm_add_le
      (C δ * (∫ t in Ioi 1, F ε t) + ∫ t : ℝ, F ε t * R δ t)
      (-(∫ t : ℝ, F ε t * R δ t))
    rw [add_neg_cancel_right, norm_neg] at htri
    linarith
  linarith

end MO229290Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229290.main) :=
  MO229290Disproof.mo_229290_disproof
