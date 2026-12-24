import OMAStatements.S_mo_184818

open OMA.S_mo_184818 MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.P_mo_184818

noncomputable def g (m s x : ℝ) : ℝ :=
  gaussianPDFReal m ⟨s ^ 2, sq_nonneg s⟩ x

lemma g_formula (m s x : ℝ) :
    g m s x = (1 / (|s| * Real.sqrt (2 * Real.pi))) *
      Real.exp (-(x-m)^2 / (2*s^2)) := by
  change (Real.sqrt (2 * Real.pi * s^2))⁻¹ * Real.exp (-(x-m)^2 / (2*s^2)) = _
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq_eq_abs, mul_comm (Real.sqrt (2 * Real.pi)), one_div]

lemma g_nonneg (m s x : ℝ) : 0 ≤ g m s x :=
  gaussianPDFReal_nonneg _ _ _

lemma g_meas : Measurable (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) := by
  simp only [g_formula]
  fun_prop

lemma moments (m s : ℝ) (hs : s ≠ 0) :
    Integrable (g m s) ∧ Integrable (fun x => x * g m s x) ∧
    Integrable (fun x => x^2 * g m s x) ∧
    (∫ x, g m s x) = 1 ∧ (∫ x, x * g m s x) = m ∧
    (∫ x, x^2 * g m s x) = m^2+s^2 := by
  let v : ℝ≥0 := ⟨s^2, sq_nonneg s⟩
  have hv : v ≠ 0 := by
    intro h
    have hh := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    change s^2 = 0 at hh
    exact hs (by nlinarith)
  have H (f : ℝ → ℝ) (hf : Integrable f (gaussianReal m v)) :
      Integrable (fun x => f x * g m s x) := by
    rw [gaussianReal_of_var_ne_zero m hv] at hf
    have hh := (integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF m v) (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hf
    change Integrable (fun x => (gaussianPDF m v x).toReal • f x) volume at hh
    simp only [toReal_gaussianPDF, smul_eq_mul] at hh
    change Integrable (fun x => f x * gaussianPDFReal m v x)
    simpa only [mul_comm] using hh
  have h2 := memLp_id_gaussianReal (μ := m) (v := v) 2
  have hsq : (∫ x, x^2 ∂gaussianReal m v) = m^2+s^2 := by
    have h := variance_eq_sub h2
    rw [variance_id_gaussianReal] at h
    change (v : ℝ) = (∫ x, x^2 ∂gaussianReal m v) - (∫ x, x ∂gaussianReal m v)^2 at h
    rw [integral_id_gaussianReal] at h
    change s^2 = _ at h
    linarith
  refine ⟨integrable_gaussianPDFReal _ _, H id (h2.integrable (by norm_num)),
    H (fun x => x^2) h2.integrable_sq, integral_gaussianPDFReal_eq_one m hv, ?_, ?_⟩
  · have hh := integral_id_gaussianReal (μ := m) (v := v)
    rw [integral_gaussianReal_eq_integral_smul hv] at hh
    simpa only [smul_eq_mul, g, v, mul_comm] using hh
  · rw [← hsq, integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul, g, v, mul_comm]

noncomputable def w (m s a b : ℝ) (p : ℝ × ℝ) := g m a p.1 * g s b p.2

lemma mix_eq (m s a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    mixPDF m s a b x = ∫ p, g p.1 p.2 x * w m s a b p := by
  unfold mixPDF w
  congr 1
  funext p
  simp only [g_formula, abs_of_pos ha, abs_of_pos hb]
  ring

lemma g_weight_integrable (m s : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (h : Integrable (fun x => f x * g m s x)) (u : ℝ) :
    Integrable (fun x => f x * g m s x * u) := h.mul_const u

lemma combine (m s a b : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hs : ∀ t u, Integrable (fun x => f x * g t u x))
    (hn : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun p : ℝ × ℝ => (∫ x, f x * g p.1 p.2 x) * w m s a b p)) :
    Integrable (fun z : ℝ × (ℝ × ℝ) => f z.1 * g z.2.1 z.2.2 z.1 * w m s a b z.2)
      (volume.prod volume) := by
  have hh : Measurable (fun z : ℝ × (ℝ × ℝ) => f z.1 * g z.2.1 z.2.2 z.1 * w m s a b z.2) := by
    unfold w
    simp only [g_formula]
    fun_prop
  apply (integrable_prod_iff' hh.aestronglyMeasurable).2
  refine ⟨ae_of_all _ (fun p => ?_), ?_⟩
  · change Integrable (fun x => f x * g p.1 p.2 x * w m s a b p)
    exact (hs p.1 p.2).mul_const _
  · refine hi.congr (ae_of_all _ fun p => ?_)
    change (∫ x, f x * g p.1 p.2 x) * w m s a b p =
      ∫ x, ‖f x * g p.1 p.2 x * w m s a b p‖
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hn _) (g_nonneg _ _ _))
      (mul_nonneg (g_nonneg _ _ _) (g_nonneg _ _ _)))).symm

end OMA.P_mo_184818

open OMA.P_mo_184818

theorem OMA.solution : type_of% @OMA.S_mo_184818.main := by
  intro m s a b ha hb
  obtain ⟨ia0, ia1, ia2, ea0, ea1, ea2⟩ := moments m a ha.ne'
  obtain ⟨ib0, ib1, ib2, eb0, eb1, eb2⟩ := moments s b hb.ne'
  let W := w m s a b
  have hW : Integrable W := by
    rw [Measure.volume_eq_prod]
    exact ia0.mul_prod ib0
  have ha2 : Integrable (fun p : ℝ × ℝ => p.1^2 * W p) := by
    rw [Measure.volume_eq_prod]
    refine (ia2.mul_prod ib0).congr (ae_of_all _ fun p => ?_)
    dsimp [W, w]
    ring
  have hb2 : Integrable (fun p : ℝ × ℝ => p.2^2 * W p) := by
    rw [Measure.volume_eq_prod]
    refine (ia0.mul_prod ib2).congr (ae_of_all _ fun p => ?_)
    dsimp [W, w]
    ring
  have hne : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (volume.ae_ne 0)
  have h0 : Integrable (fun z : ℝ × (ℝ × ℝ) => 1 * g z.2.1 z.2.2 z.1 * W z.2) (volume.prod volume) := by
    apply combine _ _ _ _ (fun _ => 1) measurable_const
    · intro t u
      simpa [g] using integrable_gaussianPDFReal t (⟨u^2, sq_nonneg u⟩ : ℝ≥0)
    · intro; norm_num
    · apply hW.congr
      filter_upwards [hne] with p hp
      simp only [one_mul, (moments _ _ hp).2.2.2.1, W]
  have h2 : Integrable (fun z : ℝ × (ℝ × ℝ) => z.1^2 * g z.2.1 z.2.2 z.1 * W z.2) (volume.prod volume) := by
    apply combine _ _ _ _ (fun x => x^2) (by fun_prop)
    · intro t u
      by_cases hu : u = 0
      · simp [hu, g_formula]
      · exact (moments t u hu).2.2.1
    · exact sq_nonneg
    · apply (ha2.add hb2).congr
      filter_upwards [hne] with p hp
      rw [(moments _ _ hp).2.2.2.2.2]
      simp only [Pi.add_apply, W]
      ring
  have h1 : Integrable (fun z : ℝ × (ℝ × ℝ) => z.1 * g z.2.1 z.2.2 z.1 * W z.2) (volume.prod volume) := by
    apply (h0.add h2).mono' (by dsimp [W, w]; simp only [g_formula]; fun_prop)
    filter_upwards with z
    have hwp : 0 ≤ W z.2 := mul_nonneg (g_nonneg _ _ _) (g_nonneg _ _ _)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (g_nonneg _ _ _),
      abs_of_nonneg hwp, one_mul]
    have hh : |z.1| ≤ 1 + z.1^2 := by rw [abs_le]; constructor <;> nlinarith
    calc
      _ ≤ (1 + z.1^2) * g z.2.1 z.2.2 z.1 * W z.2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (g_nonneg _ _ _))
          (mul_nonneg (g_nonneg _ _ _) (g_nonneg _ _ _))
      _ = _ := by ring
  have swap (f : ℝ → ℝ)
      (h : Integrable (fun z : ℝ × (ℝ × ℝ) => f z.1 * g z.2.1 z.2.2 z.1 * W z.2) (volume.prod volume)) :
      Integrable (fun x => f x * mixPDF m s a b x) ∧
      (∫ x, f x * mixPDF m s a b x) = ∫ p, (∫ x, f x * g p.1 p.2 x) * W p := by
    have E (x : ℝ) : f x * mixPDF m s a b x = ∫ p, f x * g p.1 p.2 x * W p := by
      rw [mix_eq _ _ _ _ ha hb, ← integral_const_mul]
      congr 1
      funext p
      ring
    refine ⟨h.integral_prod_left.congr (ae_of_all _ fun x => (E x).symm), ?_⟩
    simp_rw [E]
    rw [integral_integral_swap h]
    simp_rw [integral_mul_const]
  obtain ⟨i0,e0⟩ := swap (fun _ => 1) h0
  obtain ⟨i1,e1⟩ := swap id h1
  obtain ⟨i2,e2⟩ := swap (fun x => x^2) h2
  refine ⟨fun x => ?_, ?_, ?_, i1, ?_, i2, ?_⟩
  · rw [mix_eq _ _ _ _ ha hb]
    exact integral_nonneg (fun p => mul_nonneg (g_nonneg _ _ _) (mul_nonneg (g_nonneg _ _ _) (g_nonneg _ _ _)))
  · simpa using i0
  · simp only [one_mul] at e0
    rw [e0]
    calc
      _ = ∫ p, W p := integral_congr_ae (by filter_upwards [hne] with p hp; simp [(moments _ _ hp).2.2.2.1])
      _ = 1 := by rw [Measure.volume_eq_prod]; exact (integral_prod_mul _ _).trans (by rw [ea0,eb0,mul_one])
  · change (∫ x, x * mixPDF m s a b x) = _
    simp only [id_eq] at e1
    rw [e1]
    calc
      _ = ∫ p, (p.1 * g m a p.1) * g s b p.2 := integral_congr_ae (by filter_upwards [hne] with p hp; simp only [id_eq, (moments _ _ hp).2.2.2.2.1, W, w]; ring)
      _ = m := by rw [Measure.volume_eq_prod, integral_prod_mul (fun x => x * g m a x) (g s b), ea1, eb0, mul_one]
  · rw [e2]
    calc
      _ = ∫ p, (p.1^2 * W p + p.2^2 * W p) := integral_congr_ae (by filter_upwards [hne] with p hp; rw [(moments _ _ hp).2.2.2.2.2]; ring)
      _ = (∫ p, p.1^2 * W p) + ∫ p, p.2^2 * W p := integral_add ha2 hb2
      _ = _ := by
        have E (p : ℝ × ℝ) : p.1^2 * W p = (p.1^2 * g m a p.1) * g s b p.2 := by dsimp [W,w]; ring
        have F (p : ℝ × ℝ) : p.2^2 * W p = g m a p.1 * (p.2^2 * g s b p.2) := by dsimp [W,w]; ring
        simp_rw [E,F]
        rw [Measure.volume_eq_prod, integral_prod_mul (fun x => x^2 * g m a x) (g s b),
          integral_prod_mul (g m a) (fun x => x^2 * g s b x), ea2, eb2, ea0, eb0]
        ring
