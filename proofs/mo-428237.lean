import OMAStatements.S_mo_428237
import Mathlib

open OMA.S_mo_428237 Set MeasureTheory
open scoped Interval ContDiff

noncomputable def OMA.mo428237_v (d x : ℝ) : ℝ := Real.exp (x - d) - Real.exp (-(x - d))

theorem OMA.mo428237_hu (d x : ℝ) : HasDerivAt (positiveSeed d) (OMA.mo428237_v d x) x := by
  have h1 : HasDerivAt (fun y => Real.exp (y - d)) (Real.exp (x - d) * 1) x :=
    ((hasDerivAt_id x).sub_const d).exp
  have h2 : HasDerivAt (fun y => Real.exp (-(y - d))) (Real.exp (-(x - d)) * (-1)) x :=
    ((hasDerivAt_id x).sub_const d).neg.exp
  have h := h1.add h2
  unfold positiveSeed OMA.mo428237_v
  exact h.congr_deriv (by ring)

theorem OMA.mo428237_hv (d x : ℝ) : HasDerivAt (OMA.mo428237_v d) (positiveSeed d x) x := by
  have h1 : HasDerivAt (fun y => Real.exp (y - d)) (Real.exp (x - d) * 1) x :=
    ((hasDerivAt_id x).sub_const d).exp
  have h2 : HasDerivAt (fun y => Real.exp (-(y - d))) (Real.exp (-(x - d)) * (-1)) x :=
    ((hasDerivAt_id x).sub_const d).neg.exp
  have h := h1.sub h2
  unfold positiveSeed OMA.mo428237_v
  exact h.congr_deriv (by ring)

theorem OMA.mo428237_upos (d x : ℝ) : 0 < positiveSeed d x := by
  unfold positiveSeed; positivity

theorem OMA.mo428237_uv (d x : ℝ) : positiveSeed d x ^ 2 - OMA.mo428237_v d x ^ 2 = 4 := by
  unfold positiveSeed OMA.mo428237_v
  have : Real.exp (x - d) * Real.exp (-(x - d)) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [this]

theorem OMA.mo428237_f (σ d : ℝ) :
    alternativeDrift σ d = fun x => -σ ^ 2 * OMA.mo428237_v d x / positiveSeed d x := by
  funext x
  unfold alternativeDrift logarithmicDrift
  rw [(OMA.mo428237_hu d x).deriv]

theorem OMA.mo428237_hf (σ d x : ℝ) : HasDerivAt (alternativeDrift σ d)
    (-σ ^ 2 * ((positiveSeed d x * positiveSeed d x - OMA.mo428237_v d x * OMA.mo428237_v d x) /
      positiveSeed d x ^ 2)) x := by
  rw [OMA.mo428237_f]
  have h := ((OMA.mo428237_hv d x).div (OMA.mo428237_hu d x) (OMA.mo428237_upos d x).ne').const_mul (-σ ^ 2)
  have e : (fun x => -σ ^ 2 * OMA.mo428237_v d x / positiveSeed d x) =
      fun y => -σ ^ 2 * ((OMA.mo428237_v d / positiveSeed d) y) := by
    funext y; simp only [Pi.div_apply]; ring
  rw [e]; exact h

theorem OMA.mo428237_pt (σ d y : ℝ) (hσ : σ ≠ 0) :
    alternativeDrift σ d y ^ 2 / σ ^ 2 - deriv (alternativeDrift σ d) y = σ ^ 2 := by
  rw [(OMA.mo428237_hf σ d y).deriv, OMA.mo428237_f]
  have hu := OMA.mo428237_upos d y
  have huv := OMA.mo428237_uv d y
  have hs : σ ^ 2 ≠ 0 := pow_ne_zero _ hσ
  field_simp
  nlinarith [huv]

noncomputable def OMA.mo428237_G (σ d x : ℝ) : ℝ := -σ ^ 2 * Real.log (positiveSeed d x)

theorem OMA.mo428237_hG (σ d x : ℝ) : HasDerivAt (OMA.mo428237_G σ d) (alternativeDrift σ d x) x := by
  rw [OMA.mo428237_f]
  unfold OMA.mo428237_G
  have h := ((OMA.mo428237_hu d x).log (OMA.mo428237_upos d x).ne').const_mul (-σ ^ 2)
  exact h.congr_deriv (by ring)

theorem OMA.mo428237_fcont (σ d : ℝ) : Continuous (alternativeDrift σ d) :=
  continuous_iff_continuousAt.mpr fun x => (OMA.mo428237_hf σ d x).continuousAt

theorem OMA.mo428237_action (σ d a b : ℝ) (hσ : σ ≠ 0) (z : ℝ → ℝ) (hz : ContDiff ℝ 1 z) :
    action σ a b (alternativeDrift σ d) z =
      (∫ t in a..b, deriv z t ^ 2) / σ ^ 2 + σ ^ 2 * (b - a) -
        2 / σ ^ 2 * (OMA.mo428237_G σ d (z b) - OMA.mo428237_G σ d (z a)) := by
  have hdz : Continuous (deriv z) := hz.continuous_deriv le_rfl
  have hfz : Continuous fun t => alternativeDrift σ d (z t) :=
    (OMA.mo428237_fcont σ d).comp hz.continuous
  have hpt : ∀ t, (alternativeDrift σ d (z t) - deriv z t) ^ 2 / σ ^ 2 -
      deriv (alternativeDrift σ d) (z t) =
      deriv z t ^ 2 / σ ^ 2 + σ ^ 2 - 2 / σ ^ 2 * (alternativeDrift σ d (z t) * deriv z t) := by
    intro t
    have := OMA.mo428237_pt σ d (z t) hσ
    have hs : σ ^ 2 ≠ 0 := pow_ne_zero _ hσ
    field_simp at this ⊢
    linear_combination this
  unfold action
  simp_rw [hpt]
  have hFTC : ∫ t in a..b, alternativeDrift σ d (z t) * deriv z t =
      OMA.mo428237_G σ d (z b) - OMA.mo428237_G σ d (z a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      exact (OMA.mo428237_hG σ d (z t)).comp t
        ((hz.differentiable one_ne_zero t).hasDerivAt)
    · exact (hfz.mul hdz).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    hFTC, intervalIntegral.integral_div]
  · simp; ring
  · exact ((hdz.pow 2).div_const _).intervalIntegrable _ _
  · exact intervalIntegrable_const
  · exact (((hdz.pow 2).div_const _).add continuous_const).intervalIntegrable _ _
  · exact ((hfz.mul hdz).const_mul _).intervalIntegrable _ _

theorem OMA.mo428237_cs (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (p q : ℝ) (hpq : p < q) :
    (g q - g p) ^ 2 ≤ (q - p) * ∫ t in p..q, deriv g t ^ 2 := by
  have hdg : Continuous (deriv g) := hg.continuous_deriv le_rfl
  set c := (g q - g p) / (q - p) with hc
  have hqp : 0 < q - p := by linarith
  have hnn : 0 ≤ ∫ t in p..q, (deriv g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hpq.le fun t _ => sq_nonneg _
  have hint : ∫ t in p..q, deriv g t = g q - g p := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _; exact (hg.differentiable one_ne_zero t).hasDerivAt
    · exact hdg.intervalIntegrable _ _
  have hexp : ∫ t in p..q, (deriv g t - c) ^ 2 =
      (∫ t in p..q, deriv g t ^ 2) - 2 * c * (g q - g p) + c ^ 2 * (q - p) := by
    have : (fun t => (deriv g t - c) ^ 2) = fun t => deriv g t ^ 2 - 2 * c * deriv g t + c ^ 2 := by
      funext t; ring
    rw [this, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, hint]
    · simp; ring
    · exact (hdg.pow 2).intervalIntegrable _ _
    · exact (hdg.const_mul _).intervalIntegrable _ _
    · exact ((hdg.pow 2).sub (hdg.const_mul _)).intervalIntegrable _ _
    · exact intervalIntegrable_const
  rw [hexp] at hnn
  have : (g q - g p) = c * (q - p) := by rw [hc]; field_simp
  rw [this] at hnn ⊢
  nlinarith [hnn]

theorem OMA.solution : type_of% @OMA.S_mo_428237.main := by
  intro σ hσ
  have hs : σ ^ 2 ≠ 0 := pow_ne_zero _ hσ
  have hs' : 0 < σ ^ 2 := by positivity
  have hv0 : ∀ d, OMA.mo428237_v d d = 0 := by intro d; simp [OMA.mo428237_v]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d e hde
    have h := congrFun hde d
    rw [OMA.mo428237_f, OMA.mo428237_f] at h
    simp only [hv0, mul_zero, zero_div] at h
    have hu := OMA.mo428237_upos e d
    have : OMA.mo428237_v e d = 0 := by
      field_simp at h
      rw [zero_mul] at h
      have h' := h.symm
      rw [neg_eq_zero] at h'
      rcases mul_eq_zero.mp h' with h1 | h1
      · exact absurd h1 hs
      · exact h1
    unfold OMA.mo428237_v at this
    have := Real.exp_injective (sub_eq_zero.mp this)
    linarith
  · intro d
    refine ⟨?_, ?_⟩
    · rw [OMA.mo428237_f]
      apply ContDiff.div
      · unfold OMA.mo428237_v; fun_prop
      · unfold positiveSeed; fun_prop
      · intro x; exact (OMA.mo428237_upos d x).ne'
    · rintro ⟨c, hc⟩
      have h0 := congrFun hc d
      have h1 := congrFun hc (d + 1)
      rw [OMA.mo428237_f] at h0 h1
      simp only [hv0, mul_zero, zero_div] at h0
      rw [← h0] at h1
      have hu := OMA.mo428237_upos d (d + 1)
      have hv : OMA.mo428237_v d (d + 1) ≠ 0 := by
        unfold OMA.mo428237_v
        simp only [add_sub_cancel_left]
        have : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
        linarith
      field_simp at h1
      rw [mul_zero, neg_eq_zero] at h1
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact hs h2
      · exact hv h2
  · intro d e a b x₀ x₁ z
    have key : ∀ w : ℝ → ℝ, ContDiff ℝ 1 w → w a = x₀ → w b = x₁ →
        action σ a b (alternativeDrift σ d) w = action σ a b (alternativeDrift σ e) w +
          (2 / σ ^ 2 * (OMA.mo428237_G σ e x₁ - OMA.mo428237_G σ e x₀) -
            2 / σ ^ 2 * (OMA.mo428237_G σ d x₁ - OMA.mo428237_G σ d x₀)) := by
      intro w hw ha hb
      rw [OMA.mo428237_action σ d a b hσ w hw, OMA.mo428237_action σ e a b hσ w hw, ha, hb]
      ring
    unfold IsGlobalMinimizer
    constructor
    · rintro ⟨hz, ha, hb, hmin⟩
      refine ⟨hz, ha, hb, fun w hw hwa hwb => ?_⟩
      have := hmin w hw hwa hwb
      rw [key z hz ha hb, key w hw hwa hwb] at this
      linarith
    · rintro ⟨hz, ha, hb, hmin⟩
      refine ⟨hz, ha, hb, fun w hw hwa hwb => ?_⟩
      have := hmin w hw hwa hwb
      rw [key z hz ha hb, key w hw hwa hwb]
      linarith
  · intro d a b x₀ x₁ hab
    set m := (x₁ - x₀) / (b - a) with hm
    have hba : 0 < b - a := by linarith
    have hline : ContDiff ℝ 1 (line a b x₀ x₁) := by unfold line; fun_prop
    have hlinea : line a b x₀ x₁ a = x₀ := by simp [line]
    have hlineb : line a b x₀ x₁ b = x₁ := by simp [line]; field_simp; ring
    have hdl : ∀ t, deriv (line a b x₀ x₁) t = m := by
      intro t
      unfold line
      have := ((hasDerivAt_id t).sub_const a).mul_const m
      have h2 := this.const_add x₀
      simp only [id, one_mul] at h2
      exact h2.deriv
    have hIline : ∫ t in a..b, deriv (line a b x₀ x₁) t ^ 2 = (x₁ - x₀) ^ 2 / (b - a) := by
      simp_rw [hdl]
      simp [hm]
      field_simp
    have hmin_line : ∀ w : ℝ → ℝ, ContDiff ℝ 1 w → w a = x₀ → w b = x₁ →
        action σ a b (alternativeDrift σ d) (line a b x₀ x₁) ≤ action σ a b (alternativeDrift σ d) w := by
      intro w hw hwa hwb
      rw [OMA.mo428237_action σ d a b hσ _ hw, OMA.mo428237_action σ d a b hσ _ hline, hlinea, hlineb,
        hwa, hwb, hIline]
      have hcs := OMA.mo428237_cs w hw a b hab
      rw [hwa, hwb] at hcs
      have : (x₁ - x₀) ^ 2 / (b - a) ≤ ∫ t in a..b, deriv w t ^ 2 := by
        rw [div_le_iff₀ hba]; linarith
      have : (x₁ - x₀) ^ 2 / (b - a) / σ ^ 2 ≤ (∫ t in a..b, deriv w t ^ 2) / σ ^ 2 :=
        div_le_div_of_nonneg_right this hs'.le
      linarith
    refine ⟨⟨hline, hlinea, hlineb, hmin_line⟩, ?_⟩
    rintro z ⟨hz, hza, hzb, hzmin⟩ t ht
    have hle := hzmin _ hline hlinea hlineb
    rw [OMA.mo428237_action σ d a b hσ _ hz, OMA.mo428237_action σ d a b hσ _ hline, hlinea, hlineb,
      hza, hzb, hIline] at hle
    have hIz : (∫ s in a..b, deriv z s ^ 2) ≤ (x₁ - x₀) ^ 2 / (b - a) := by
      have : (∫ s in a..b, deriv z s ^ 2) / σ ^ 2 ≤ (x₁ - x₀) ^ 2 / (b - a) / σ ^ 2 := by linarith
      exact (div_le_div_iff_of_pos_right hs').mp this
    -- h = z - line has zero energy
    set h : ℝ → ℝ := fun s => z s - line a b x₀ x₁ s with hh
    have hhC : ContDiff ℝ 1 h := hz.sub hline
    have hdh : ∀ s, deriv h s = deriv z s - m := by
      intro s
      rw [hh, deriv_fun_sub (hz.differentiable one_ne_zero s) (hline.differentiable one_ne_zero s), hdl]
    have hdz : Continuous (deriv z) := hz.continuous_deriv le_rfl
    have hEh : ∫ s in a..b, deriv h s ^ 2 ≤ 0 := by
      simp_rw [hdh]
      have : (fun s => (deriv z s - m) ^ 2) = fun s => deriv z s ^ 2 - 2 * m * deriv z s + m ^ 2 := by
        funext s; ring
      rw [this, intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul]
      · have hint : ∫ s in a..b, deriv z s = x₁ - x₀ := by
          rw [← hza, ← hzb]
          apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          · intro s _; exact (hz.differentiable one_ne_zero s).hasDerivAt
          · exact hdz.intervalIntegrable _ _
        rw [hint]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        have : (x₁ - x₀) = m * (b - a) := by rw [hm]; field_simp
        rw [this] at hIz ⊢
        have : m * (b - a) * (m * (b - a)) / (b - a) = m ^ 2 * (b - a) := by field_simp
        rw [sq, this] at hIz
        nlinarith
      · exact (hdz.pow 2).intervalIntegrable _ _
      · exact (hdz.const_mul _).intervalIntegrable _ _
      · exact ((hdz.pow 2).sub (hdz.const_mul _)).intervalIntegrable _ _
      · exact intervalIntegrable_const
    have hha : h a = 0 := by simp [hh, hza, hlinea]
    rcases eq_or_lt_of_le ht.1 with hta | hta
    · subst hta; exact sub_eq_zero.mp hha
    · have hcs := OMA.mo428237_cs h hhC a t hta
      have hdhc : Continuous (deriv h) := hhC.continuous_deriv le_rfl
      have hmono : ∫ s in a..t, deriv h s ^ 2 ≤ ∫ s in a..b, deriv h s ^ 2 := by
        have hi1 : IntervalIntegrable (fun s => deriv h s ^ 2) volume a t :=
          (hdhc.pow 2).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun s => deriv h s ^ 2) volume t b :=
          (hdhc.pow 2).intervalIntegrable _ _
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have : 0 ≤ ∫ s in t..b, deriv h s ^ 2 :=
          intervalIntegral.integral_nonneg ht.2 fun s _ => sq_nonneg _
        linarith
      rw [hha, sub_zero] at hcs
      have : h t ^ 2 ≤ 0 := by nlinarith
      have : h t = 0 := by nlinarith [sq_nonneg (h t)]
      simp only [hh] at this
      linarith
