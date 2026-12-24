import OMAStatements.S_mo_78082

open MeasureTheory Filter Topology

private lemma hasDerivAt_two_div_pi_arctan_exp (x : ℝ) :
    HasDerivAt (fun t => (2 / Real.pi) * Real.arctan (Real.exp t))
      (Real.pi * Real.cosh x)⁻¹ x := by
  have h1 : HasDerivAt (fun t => Real.arctan (Real.exp t))
      (1 / (1 + (Real.exp x) ^ 2) * Real.exp x) x :=
    (Real.hasDerivAt_arctan (Real.exp x)).comp x (Real.hasDerivAt_exp x)
  have h2 := h1.const_mul (2 / Real.pi)
  have h3 : (Real.pi * Real.cosh x)⁻¹ =
      (2 / Real.pi) * (1 / (1 + (Real.exp x) ^ 2) * Real.exp x) := by
    have hexp : 0 < Real.exp x := Real.exp_pos x
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp [hpi, hexp.ne']
    ring
  rw [h3]
  exact h2

private lemma integrable_inv_pi_cosh :
    Integrable (fun x : ℝ => (Real.pi * Real.cosh x)⁻¹) := by
  have hcont : Continuous (fun x : ℝ => (Real.pi * Real.cosh x)⁻¹) := by
    refine Continuous.inv₀ (continuous_const.mul Real.continuous_cosh) (fun x => ?_)
    exact mul_ne_zero Real.pi_ne_zero (Real.cosh_pos x).ne'
  have hdom : Integrable (fun x : ℝ => (2 / Real.pi) * Real.exp (-|x|)) := by
    have h1 : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
      have hpos : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := by
        simpa using (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0)
      have hneg : IntegrableOn (fun x : ℝ => Real.exp x) (Set.Iic 0) := by
        simpa using (integrableOn_exp_mul_Iic (a := 1) (by norm_num) 0)
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      refine IntegrableOn.union ?_ ?_
      · refine hneg.congr_fun (fun x hx => ?_) measurableSet_Iic
        simp [abs_of_nonpos (Set.mem_Iic.mp hx)]
      · refine hpos.congr_fun (fun x hx => ?_) measurableSet_Ioi
        simp [abs_of_pos (Set.mem_Ioi.mp hx)]
    exact h1.const_mul (2 / Real.pi)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hpos : 0 < Real.pi * Real.cosh x := mul_pos Real.pi_pos (Real.cosh_pos x)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hcosh : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]
      linarith [Real.exp_pos x]
  have h1 : (Real.pi * Real.cosh x)⁻¹ ≤ (Real.pi * (Real.exp |x| / 2))⁻¹ :=
    inv_anti₀ (mul_pos Real.pi_pos (by positivity)) (mul_le_mul_of_nonneg_left hcosh Real.pi_pos.le)
  calc (Real.pi * Real.cosh x)⁻¹
      ≤ (Real.pi * (Real.exp |x| / 2))⁻¹ := h1
    _ = (2 / Real.pi) * Real.exp (-|x|) := by
        rw [Real.exp_neg]
        field_simp [Real.pi_ne_zero, (Real.exp_pos |x|).ne']

private lemma integral_inv_pi_cosh :
    ∫ x : ℝ, (Real.pi * Real.cosh x)⁻¹ = 1 := by
  have hbot : Tendsto (fun t => (2 / Real.pi) * Real.arctan (Real.exp t)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t => Real.arctan (Real.exp t)) atBot (𝓝 (Real.arctan 0)) :=
      (Real.continuous_arctan.tendsto 0).comp Real.tendsto_exp_atBot
    simpa [Real.arctan_zero] using h1.const_mul (2 / Real.pi)
  have htop : Tendsto (fun t => (2 / Real.pi) * Real.arctan (Real.exp t)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t => Real.arctan (Real.exp t)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_exp_atTop
    have h2 := h1.const_mul (2 / Real.pi)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    simpa [div_mul_div_cancel₀, hpi] using h2
  have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto
    hasDerivAt_two_div_pi_arctan_exp integrable_inv_pi_cosh hbot htop
  simpa using h

private lemma integral_kernel (β : ℝ) :
    ∫ β' : ℝ, (Real.pi * Real.cosh (β - β'))⁻¹ = 1 := by
  rw [MeasureTheory.integral_sub_left_eq_self (fun x => (Real.pi * Real.cosh x)⁻¹) volume β]
  exact integral_inv_pi_cosh

private lemma integrable_kernel (β : ℝ) :
    Integrable (fun β' : ℝ => (Real.pi * Real.cosh (β - β'))⁻¹) := by
  exact integrable_inv_pi_cosh.comp_sub_left β

private lemma abs_log_one_add_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.log (1 + a) - Real.log (1 + b)| ≤ |a - b| := by
  wlog hle : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hle)
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  have hlog_le : Real.log (1 + a) ≤ Real.log (1 + b) := Real.log_le_log h1a (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hlog_le), abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, neg_sub]
  rw [← Real.log_div h1b.ne' h1a.ne']
  have hsub : (1 + b) / (1 + a) - 1 ≤ b - a := by
    have : (1 + b) / (1 + a) - 1 = (b - a) / (1 + a) := by field_simp [h1a.ne']; ring
    rw [this]
    exact div_le_self (by linarith) (by linarith)
  exact (Real.log_le_sub_one_of_pos (div_pos h1b h1a)).trans hsub

private lemma abs_exp_sub_le {x y A : ℝ} (hx : x ≤ A) (hy : y ≤ A) :
    |Real.exp x - Real.exp y| ≤ Real.exp A * |x - y| := by
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hle)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)),
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, neg_sub]
  have h1 : 1 - Real.exp (x - y) ≤ y - x := by
    have := Real.add_one_le_exp (x - y)
    linarith
  have h2 : Real.exp y - Real.exp x = Real.exp y * (1 - Real.exp (x - y)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  rw [h2]
  calc Real.exp y * (1 - Real.exp (x - y))
      ≤ Real.exp y * (y - x) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
    _ ≤ Real.exp A * (y - x) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy) (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_78082.main := by
  intro R hR
  have hexpR : 1 < Real.exp R := Real.one_lt_exp_iff.mpr hR
  have hMpos : 0 < (Real.exp R - 1)⁻¹ := inv_pos.mpr (by linarith)
  have honeM : 1 + (Real.exp R - 1)⁻¹ = Real.exp R * (Real.exp R - 1)⁻¹ := by
    field_simp [(by linarith : Real.exp R - 1 ≠ 0)]
    ring
  have hbound_int : ∀ (u : ℝ → ℝ), Continuous u →
      (∀ β, 0 ≤ u β ∧ u β ≤ (Real.exp R - 1)⁻¹) →
      ∀ β, Integrable (fun β' => Real.log (1 + u β') / (Real.pi * Real.cosh (β - β'))) ∧
        ∫ β', Real.log (1 + u β') / (Real.pi * Real.cosh (β - β')) ≤
          Real.log (1 + (Real.exp R - 1)⁻¹) := by
    intro u hu hbu β
    have hcont : Continuous (fun β' => Real.log (1 + u β') / (Real.pi * Real.cosh (β - β'))) := by
      refine Continuous.div ?_ (continuous_const.mul (Real.continuous_cosh.comp (continuous_const.sub continuous_id)))
        (fun β' => mul_ne_zero Real.pi_ne_zero (Real.cosh_pos _).ne')
      exact (continuous_const.add hu).log (fun β' => by simp only [Pi.add_apply]; linarith [(hbu β').1])
    have hint : Integrable (fun β' => Real.log (1 + u β') / (Real.pi * Real.cosh (β - β'))) := by
      refine ((integrable_kernel β).const_mul (Real.log (1 + (Real.exp R - 1)⁻¹))).mono'
        hcont.aestronglyMeasurable (ae_of_all _ fun β' => ?_)
      have hlog_nn : 0 ≤ Real.log (1 + u β') := Real.log_nonneg (by linarith [(hbu β').1])
      have hlog_le : Real.log (1 + u β') ≤ Real.log (1 + (Real.exp R - 1)⁻¹) :=
        Real.log_le_log (by linarith [(hbu β').1]) (by linarith [(hbu β').2])
      have hk_pos : 0 < Real.pi * Real.cosh (β - β') := mul_pos Real.pi_pos (Real.cosh_pos _)
      rw [Real.norm_of_nonneg (div_nonneg hlog_nn hk_pos.le), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hlog_le (inv_nonneg.mpr hk_pos.le)
    refine ⟨hint, ?_⟩
    have hle : ∫ β', Real.log (1 + u β') / (Real.pi * Real.cosh (β - β')) ≤
        ∫ β', Real.log (1 + (Real.exp R - 1)⁻¹) * (Real.pi * Real.cosh (β - β'))⁻¹ := by
      refine integral_mono hint ((integrable_kernel β).const_mul _) (fun β' => ?_)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (Real.log_le_log (by linarith [(hbu β').1]) (by linarith [(hbu β').2]))
        (inv_nonneg.mpr (mul_pos Real.pi_pos (Real.cosh_pos _)).le)
    rw [integral_const_mul, integral_kernel, mul_one] at hle
    exact hle
  constructor
  · intro u hu hbu β
    refine ⟨mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le, ?_⟩
    have h1 : Real.exp (-R * Real.cosh β) ≤ Real.exp (-R) := by
      refine Real.exp_le_exp.mpr ?_
      have := Real.one_le_cosh β
      nlinarith
    have h2 : Real.exp (∫ β', Real.log (1 + u β') / (Real.pi * Real.cosh (β - β'))) ≤
        1 + (Real.exp R - 1)⁻¹ := by
      calc Real.exp (∫ β', Real.log (1 + u β') / (Real.pi * Real.cosh (β - β')))
          ≤ Real.exp (Real.log (1 + (Real.exp R - 1)⁻¹)) :=
            Real.exp_le_exp.mpr (hbound_int u hu hbu β).2
        _ = 1 + (Real.exp R - 1)⁻¹ := Real.exp_log (by linarith)
    calc OMA.S_mo_78082.tbaOp R u β
        ≤ Real.exp (-R) * (1 + (Real.exp R - 1)⁻¹) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = (Real.exp R - 1)⁻¹ := by
          rw [honeM, Real.exp_neg]
          field_simp [(Real.exp_pos R).ne']
  · intro u v hu hv hbu hbv C hC β
    have hCnn : 0 ≤ C := (abs_nonneg (u 0 - v 0)).trans (hC 0)
    have hiu := hbound_int u hu hbu β
    have hiv := hbound_int v hv hbv β
    have hdiff_int : |(∫ β', Real.log (1 + u β') / (Real.pi * Real.cosh (β - β'))) -
        (∫ β', Real.log (1 + v β') / (Real.pi * Real.cosh (β - β')))| ≤ C := by
      rw [← integral_sub hiu.1 hiv.1]
      calc |∫ β', (Real.log (1 + u β') / (Real.pi * Real.cosh (β - β')) -
              Real.log (1 + v β') / (Real.pi * Real.cosh (β - β')))|
          ≤ ∫ β', |Real.log (1 + u β') / (Real.pi * Real.cosh (β - β')) -
              Real.log (1 + v β') / (Real.pi * Real.cosh (β - β'))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ β', C * (Real.pi * Real.cosh (β - β'))⁻¹ := by
            refine integral_mono (hiu.1.sub hiv.1).norm ((integrable_kernel β).const_mul C) (fun β' => ?_)
            have hk_pos : 0 < Real.pi * Real.cosh (β - β') := mul_pos Real.pi_pos (Real.cosh_pos _)
            rw [← sub_div, abs_div, abs_of_pos hk_pos, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right
              ((abs_log_one_add_sub_le (hbu β').1 (hbv β').1).trans (hC β'))
              (inv_nonneg.mpr hk_pos.le)
        _ = C := by rw [integral_const_mul, integral_kernel, mul_one]
    have hexp_diff : |Real.exp (∫ β', Real.log (1 + u β') / (Real.pi * Real.cosh (β - β'))) -
        Real.exp (∫ β', Real.log (1 + v β') / (Real.pi * Real.cosh (β - β')))| ≤
        (1 + (Real.exp R - 1)⁻¹) * C := by
      calc _ ≤ Real.exp (Real.log (1 + (Real.exp R - 1)⁻¹)) *
            |(∫ β', Real.log (1 + u β') / (Real.pi * Real.cosh (β - β'))) -
              (∫ β', Real.log (1 + v β') / (Real.pi * Real.cosh (β - β')))| :=
            abs_exp_sub_le hiu.2 hiv.2
        _ = (1 + (Real.exp R - 1)⁻¹) *
            |(∫ β', Real.log (1 + u β') / (Real.pi * Real.cosh (β - β'))) -
              (∫ β', Real.log (1 + v β') / (Real.pi * Real.cosh (β - β')))| := by
            rw [Real.exp_log (by linarith)]
        _ ≤ (1 + (Real.exp R - 1)⁻¹) * C :=
            mul_le_mul_of_nonneg_left hdiff_int (by linarith)
    have h1 : Real.exp (-R * Real.cosh β) ≤ Real.exp (-R) := by
      refine Real.exp_le_exp.mpr ?_
      have := Real.one_le_cosh β
      nlinarith
    simp only [OMA.S_mo_78082.tbaOp]
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-R * Real.cosh β) *
          |Real.exp (∫ β', Real.log (1 + u β') / (Real.pi * Real.cosh (β - β'))) -
            Real.exp (∫ β', Real.log (1 + v β') / (Real.pi * Real.cosh (β - β')))|
        ≤ Real.exp (-R) * ((1 + (Real.exp R - 1)⁻¹) * C) :=
          mul_le_mul h1 hexp_diff (abs_nonneg _) (Real.exp_pos _).le
      _ = (Real.exp R - 1)⁻¹ * C := by
          rw [← mul_assoc, honeM, Real.exp_neg]
          field_simp [(Real.exp_pos R).ne']
