import OMAStatements.S_arxiv_2406_16735
import Mathlib

namespace OMA_H_S
open MeasureTheory

lemma hp (t : ℝ) : HasDerivAt (fun t : ℝ => (max t 0)^2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h | h | h
  · have : (fun t : ℝ => (max t 0)^2) =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      rw [max_eq_right (le_of_lt hs)]; ring
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq this
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h^2) ?_ (Asymptotics.isLittleO_pow_id one_lt_two)
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun s => ?_)
    rw [one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total s 0 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]
  · have : (fun t : ℝ => (max t 0)^2) =ᶠ[nhds t] fun s => s^2 := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      rw [max_eq_left (le_of_lt hs)]
    rw [max_eq_left h.le]
    have h2 := (hasDerivAt_pow 2 t).congr_of_eventuallyEq this
    simpa using h2

end OMA_H_S

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_16735.main := by
  intro E _ _ _ _ _ μ A lam Lam D hlam hLam hD hellip hbdd
  have hC : 0 < 64 * Lam * √D / lam := by
    have := Real.sqrt_pos.2 hD
    positivity
  refine ⟨64 * Lam * √D / lam, hC, ?_⟩
  have key : ∀ (Ω : Set E) (_hΩ : MeasurableSet Ω) (x₀ : E) (r : ℝ) (_hr : 0 < r)
          (u : E → ℝ) (gu : E → E)
          (_hu : ∀ x, HasFDerivAt u (innerSL ℝ (gu x)) x)
          (_hgu_cont : Continuous gu)
          (_hA_int : ∀ (φ : E → ℝ) (gφ : E → E),
            (∀ x, HasFDerivAt φ (innerSL ℝ (gφ x)) x) →
            Continuous gφ →
            (∀ x, x ∉ Metric.ball x₀ (2 * r) → φ x = 0) →
            IntegrableOn (fun x => inner ℝ (A x (gu x)) (gφ x)) (Metric.ball x₀ (2 * r) ∩ Ω) μ ∧
            ∫ x in Metric.ball x₀ (2 * r) ∩ Ω, inner ℝ (A x (gu x)) (gφ x) ∂μ = 0)
          (_hA_grad_int : ∀ (η : E → ℝ), Continuous η →
            IntegrableOn (fun x => inner ℝ (A x (gu x)) ((η x) ^ 2 • gu x)) (Metric.ball x₀ (2 * r) ∩ Ω) μ)
          (_hA_cut_int : ∀ (η : E → ℝ) (gη : E → E), Continuous η → Continuous gη →
            IntegrableOn (fun x => inner ℝ (A x (gu x)) ((2 * η x * u x) • gη x)) (Metric.ball x₀ (2 * r) ∩ Ω) μ)
          (_hgu_sq_int : IntegrableOn (fun x => ‖gu x‖ ^ 2) (Metric.ball x₀ (2 * r) ∩ Ω) μ)
          (_hu_sq_int : IntegrableOn (fun x => (u x) ^ 2) (Metric.ball x₀ (2 * r) ∩ Ω) μ)
          (_hB_pos : 0 < μ.real (Metric.ball x₀ r ∩ Ω))
          (_hB2_fin : μ (Metric.ball x₀ (2 * r) ∩ Ω) ≠ ⊤)
          (_hdoub : μ.real (Metric.ball x₀ (2 * r) ∩ Ω) ≤ D * μ.real (Metric.ball x₀ r ∩ Ω)),
          √((μ.real (Metric.ball x₀ r ∩ Ω))⁻¹ * ∫ x in Metric.ball x₀ r ∩ Ω, ‖gu x‖ ^ 2 ∂μ) ≤
            (64 * Lam * √D / lam) * (1 / r) *
              √((μ.real (Metric.ball x₀ (2 * r) ∩ Ω))⁻¹ * ∫ x in Metric.ball x₀ (2 * r) ∩ Ω, (u x) ^ 2 ∂μ) := by
    intro Ω hΩ x₀ r hr u gu hu hgc hAint hAg hAc hgs hus hBpos hfin hdoub
    obtain ⟨η, hη⟩ : ∃ η : E → ℝ, η = fun x => (max (4*r^2 - ‖x - x₀‖^2) 0)^2 / r^4 := ⟨_, rfl⟩
    obtain ⟨gη, hgη⟩ : ∃ g : E → E, g = fun x => (-(4 * max (4*r^2 - ‖x - x₀‖^2) 0) / r^4) • (x - x₀) := ⟨_, rfl⟩
    have hηc : Continuous η := by rw [hη]; fun_prop
    have hgηc : Continuous gη := by rw [hgη]; fun_prop
    have hηd : ∀ x, HasFDerivAt η (innerSL ℝ (gη x)) x := by
      intro x
      have h1 := (((hasFDerivAt_id x).sub_const x₀).norm_sq).const_sub (4*r^2)
      have h2 := ((OMA_H_S.hp _).comp_hasFDerivAt x h1).mul_const ((r^4)⁻¹)
      have e : η = fun x => (max (4*r^2 - ‖x - x₀‖^2) 0)^2 * (r^4)⁻¹ := by
        rw [hη]; funext y; rw [div_eq_mul_inv]
      rw [e]
      refine h2.congr_fderiv ?_
      ext v
      simp [hgη, inner_smul_left]
      ring
    have hout : ∀ x, x ∉ Metric.ball x₀ (2 * r) → η x = 0 := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
      have : 4*r^2 - ‖x - x₀‖^2 ≤ 0 := by nlinarith
      simp [hη, max_eq_right this]
    have hη0 : ∀ x, 0 ≤ η x := fun x => by rw [hη]; positivity
    have hη16 : ∀ x, η x ≤ 16 := by
      intro x
      rw [hη]
      simp only
      rw [div_le_iff₀ (by positivity)]
      have h1 : max (4*r^2 - ‖x - x₀‖^2) 0 ≤ 4*r^2 :=
        max_le (by nlinarith [sq_nonneg ‖x - x₀‖]) (by positivity)
      have h2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
      nlinarith
    have hgηb : ∀ x, ‖gη x‖ ≤ 32 / r := by
      intro x
      rcases le_total (4*r^2 - ‖x - x₀‖^2) 0 with h | h
      · simp [hgη, max_eq_right h]; positivity
      · have hn : ‖x - x₀‖ ≤ 2 * r := by
          nlinarith [norm_nonneg (x - x₀)]
        have h1 : max (4*r^2 - ‖x - x₀‖^2) 0 ≤ 4*r^2 :=
          max_le (by nlinarith [sq_nonneg ‖x - x₀‖]) (by positivity)
        have h0 : 0 ≤ max (4*r^2 - ‖x - x₀‖^2) 0 := le_max_right _ _
        rw [hgη]
        simp only
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * max (4*r^2 - ‖x - x₀‖^2) 0), abs_of_pos (by positivity : (0:ℝ) < r^4)]
        calc 4 * max (4*r^2 - ‖x - x₀‖^2) 0 / r^4 * ‖x - x₀‖ ≤ 4 * (4*r^2) / r^4 * (2*r) := by
              gcongr
          _ = 32 / r := by field_simp; ring
    have hφd : ∀ x, HasFDerivAt (fun x => (η x)^2 * u x) (innerSL ℝ ((η x)^2 • gu x + (2 * η x * u x) • gη x)) x := by
      intro x
      have h := ((hηd x).pow 2).mul (hu x)
      refine h.congr_fderiv ?_
      ext v
      simp [inner_add_left, inner_smul_left]
      ring
    have huc : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
    have h0 := (hAint _ _ hφd (((hηc.pow 2).smul hgc).add (((continuous_const.mul hηc).mul huc).smul hgηc))
      (fun x hx => by simp [hout x hx])).2
    simp only [inner_add_right] at h0
    rw [integral_add (hAg η hηc) (hAc η gη hηc hgηc)] at h0
    set S := Metric.ball x₀ (2 * r) ∩ Ω with hS
    have hI : IntegrableOn (fun x => (η x)^2 * ‖gu x‖^2) S μ := by
      refine Integrable.mono' (hgs.const_mul 256) ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact ((hηc.pow 2).mul (hgc.norm.pow 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have : (η x)^2 ≤ 256 := by nlinarith [hη0 x, hη16 x]
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    set I := ∫ x in S, (η x)^2 * ‖gu x‖^2 ∂μ with hIdef
    set U := ∫ x in S, (u x)^2 ∂μ with hUdef
    have h1 : lam * I ≤ ∫ x in S, inner ℝ (A x (gu x)) ((η x) ^ 2 • gu x) ∂μ := by
      rw [hIdef, ← integral_const_mul]
      refine integral_mono (hI.const_mul lam) (hAg η hηc) fun x => ?_
      simp only [inner_smul_right]
      have := mul_le_mul_of_nonneg_left (hellip x (gu x)) (sq_nonneg (η x))
      linarith
    have h2 : -(∫ x in S, inner ℝ (A x (gu x)) ((2 * η x * u x) • gη x) ∂μ) ≤ lam/2 * I + 2 * Lam^2/lam * (32/r)^2 * U := by
      rw [hIdef, hUdef, ← integral_const_mul, ← integral_const_mul, ← integral_add (hI.const_mul _) (hus.const_mul _), ← integral_neg]
      refine integral_mono (hAc η gη hηc hgηc).neg ((hI.const_mul _).add (hus.const_mul _)) fun x => ?_
      simp only [inner_smul_right]
      have hb := hbdd x (gu x) (gη x)
      have hb2 : |inner ℝ (A x (gu x)) (gη x)| ≤ Lam * ‖gu x‖ * (32/r) :=
        hb.trans (mul_le_mul_of_nonneg_left (hgηb x) (by positivity))
      have h3 : -(2 * η x * u x * inner ℝ (A x (gu x)) (gη x)) ≤ 2 * η x * |u x| * (Lam * ‖gu x‖ * (32/r)) := by
        refine (neg_le_abs _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by have := hη0 x; positivity : (0:ℝ) ≤ 2 * η x)]
        have := hη0 x
        gcongr
      refine h3.trans ?_
      have h4 : 0 ≤ (lam * (η x * ‖gu x‖) - 2 * Lam * (32/r) * |u x|)^2 / (2 * lam) := by positivity
      have h5 : (lam * (η x * ‖gu x‖) - 2 * Lam * (32/r) * |u x|)^2 / (2 * lam)
          = lam/2 * ((η x)^2 * ‖gu x‖^2) + 2 * Lam^2/lam * (32/r)^2 * (u x)^2 - 2 * η x * |u x| * (Lam * ‖gu x‖ * (32/r)) := by
        rw [← sq_abs (u x)]
        field_simp
        ring
      linarith
    have h6 : lam/2 * I ≤ 2 * Lam^2/lam * (32/r)^2 * U := by linarith
    have h7 : I ≤ (64 * Lam / (lam * r))^2 * U := by
      have e : (64 * Lam / (lam * r))^2 * U = (2/lam) * (2 * Lam^2/lam * (32/r)^2 * U) := by
        field_simp
        ring
      rw [e]
      have := mul_le_mul_of_nonneg_left h6 (by positivity : (0:ℝ) ≤ 2/lam)
      have e2 : 2/lam * (lam/2 * I) = I := by field_simp
      linarith
    have hsub : Metric.ball x₀ r ∩ Ω ⊆ S :=
      Set.inter_subset_inter_left _ (Metric.ball_subset_ball (by linarith))
    have h8 : ∫ x in Metric.ball x₀ r ∩ Ω, ‖gu x‖ ^ 2 ∂μ ≤ I := by
      have a : ∫ x in Metric.ball x₀ r ∩ Ω, ‖gu x‖ ^ 2 ∂μ ≤ ∫ x in Metric.ball x₀ r ∩ Ω, (η x)^2 * ‖gu x‖^2 ∂μ := by
        refine setIntegral_mono_on (hgs.mono_set hsub) (hI.mono_set hsub) (measurableSet_ball.inter hΩ) fun x hx => ?_
        have hx1 := hx.1
        rw [Metric.mem_ball, dist_eq_norm] at hx1
        have h9 : 1 ≤ η x := by
          rw [hη]
          simp only
          rw [le_div_iff₀ (by positivity)]
          have : r^2 ≤ max (4*r^2 - ‖x - x₀‖^2) 0 :=
            le_trans (by nlinarith [norm_nonneg (x - x₀)]) (le_max_left _ _)
          have := pow_le_pow_left₀ (sq_nonneg r) this 2
          nlinarith
        exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h9)
      exact a.trans (setIntegral_mono_set hI (Filter.Eventually.of_forall fun x => by positivity) hsub.eventuallyLE)
    have hU0 : 0 ≤ U := integral_nonneg fun x => sq_nonneg _
    have hS0 : 0 < μ.real S := lt_of_lt_of_le hBpos (measureReal_mono hsub hfin)
    have hinv : (μ.real (Metric.ball x₀ r ∩ Ω))⁻¹ ≤ D * (μ.real S)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hS0, inv_mul_le_iff₀ hBpos, mul_comm]
      exact hdoub
    rw [Real.sqrt_le_left (by have := Real.sqrt_nonneg ((μ.real S)⁻¹ * U); positivity)]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have e : (64 * Lam * √D / lam * (1 / r))^2 = D * (64 * Lam / (lam * r))^2 := by
      rw [show 64 * Lam * √D / lam * (1 / r) = √D * (64 * Lam / (lam * r)) by field_simp, mul_pow, Real.sq_sqrt hD.le]
    rw [e]
    calc _ ≤ (D * (μ.real S)⁻¹) * ((64 * Lam / (lam * r))^2 * U) :=
          mul_le_mul hinv (h8.trans h7) (integral_nonneg fun x => sq_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨key, ?_⟩
  intro Ω hΩ x₀ r hr hsub u gu hu hgc hAint hAg hAc hgs hus hBpos hfin hdoub
  have e2 : Metric.ball x₀ (2 * r) ∩ Ω = Metric.ball x₀ (2 * r) := Set.inter_eq_left.2 hsub
  have e1 : Metric.ball x₀ r ∩ Ω = Metric.ball x₀ r :=
    Set.inter_eq_left.2 ((Metric.ball_subset_ball (by linarith)).trans hsub)
  have h := key Ω hΩ x₀ r hr u gu hu hgc
  rw [e1, e2] at h
  exact h hAint hAg hAc hgs hus hBpos hfin hdoub
