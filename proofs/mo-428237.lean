import OMAStatements.S_mo_428237
import Mathlib

open Set MeasureTheory OMA.S_mo_428237
open scoped Interval ContDiff

noncomputable section

namespace Aux428237

def s (d x : ℝ) : ℝ := Real.exp (x - d) - Real.exp (-(x - d))

lemma upos (d x : ℝ) : 0 < positiveSeed d x := by
  unfold positiveSeed; positivity

lemma hu (d x : ℝ) : HasDerivAt (positiveSeed d) (s d x) x := by
  have h1 : HasDerivAt (fun x : ℝ => x - d) 1 x := (hasDerivAt_id x).sub_const d
  have h2 := h1.exp.add h1.neg.exp
  unfold positiveSeed s
  exact h2.congr_deriv (by simp <;> ring)

lemma hs (d x : ℝ) : HasDerivAt (s d) (positiveSeed d x) x := by
  have h1 : HasDerivAt (fun x : ℝ => x - d) 1 x := (hasDerivAt_id x).sub_const d
  have h2 := h1.exp.sub h1.neg.exp
  unfold positiveSeed s
  exact h2.congr_deriv (by simp <;> ring)

lemma drift_eq (σ d : ℝ) :
    alternativeDrift σ d = fun x => -σ ^ 2 * s d x / positiveSeed d x := by
  funext x
  unfold alternativeDrift logarithmicDrift
  rw [(hu d x).deriv]

lemma drift_deriv (σ d x : ℝ) :
    deriv (alternativeDrift σ d) x =
      ((-σ ^ 2 * positiveSeed d x) * positiveSeed d x - (-σ ^ 2 * s d x) * s d x)
        / positiveSeed d x ^ 2 := by
  rw [drift_eq]
  exact (((hs d x).const_mul (-σ ^ 2)).div (hu d x) (upos d x).ne').deriv

lemma drift_zero (σ d : ℝ) : alternativeDrift σ d d = 0 := by
  simp [drift_eq, s]

lemma drift_zero_iff (σ d x : ℝ) (hσ : σ ≠ 0) (h : alternativeDrift σ d x = 0) : x = d := by
  simp only [drift_eq] at h
  rcases div_eq_zero_iff.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd (neg_eq_zero.mp h) (pow_ne_zero 2 hσ)
    · unfold s at h
      have h' := Real.exp_injective (sub_eq_zero.mp h)
      linarith
  · exact absurd h (upos d x).ne'

def K (σ a b : ℝ) (w : ℝ → ℝ) : ℝ := ∫ t in a..b, (deriv w t ^ 2 / σ ^ 2 + σ ^ 2)

lemma action_eq (σ d a b : ℝ) (hσ : σ ≠ 0) (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) :
    action σ a b (alternativeDrift σ d) w =
      K σ a b w + 2 * (Real.log (positiveSeed d (w b)) - Real.log (positiveSeed d (w a))) := by
  have hw' : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hwc : Continuous w := hw.continuous
  have cu : Continuous (fun t => positiveSeed d (w t)) := by
    unfold positiveSeed; fun_prop
  have cs : Continuous (fun t => s d (w t)) := by
    unfold s; fun_prop
  have cq : Continuous (fun t => s d (w t) * deriv w t / positiveSeed d (w t)) :=
    (cs.mul hw').div cu (fun t => (upos d (w t)).ne')
  have cq2 : Continuous (fun t => 2 * (s d (w t) * deriv w t / positiveSeed d (w t))) :=
    continuous_const.mul cq
  have ck : Continuous (fun t => deriv w t ^ 2 / σ ^ 2 + σ ^ 2) := by fun_prop
  have hlog : (∫ t in a..b, s d (w t) * deriv w t / positiveSeed d (w t)) =
      Real.log (positiveSeed d (w b)) - Real.log (positiveSeed d (w a)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.log (positiveSeed d (w t)))
    · intro t _
      have h1 : HasDerivAt w (deriv w t) t := ((hw.differentiable (by simp)) t).hasDerivAt
      have h2 := (hu d (w t)).comp t h1
      exact h2.log (upos d (w t)).ne'
    · exact cq.intervalIntegrable _ _
  have hpt : ∀ t, (alternativeDrift σ d (w t) - deriv w t) ^ 2 / σ ^ 2
        - deriv (alternativeDrift σ d) (w t)
      = (deriv w t ^ 2 / σ ^ 2 + σ ^ 2)
        + 2 * (s d (w t) * deriv w t / positiveSeed d (w t)) := by
    intro t
    have := (upos d (w t)).ne'
    simp only [drift_deriv]
    simp only [drift_eq]
    field_simp
    ring
  unfold action K
  simp only [hpt]
  rw [intervalIntegral.integral_add (ck.intervalIntegrable _ _) (cq2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hlog]

lemma min_iff (σ d a b x₀ x₁ : ℝ) (hσ : σ ≠ 0) (z : ℝ → ℝ) :
    IsGlobalMinimizer σ a b x₀ x₁ (alternativeDrift σ d) z ↔
      ContDiff ℝ 1 z ∧ z a = x₀ ∧ z b = x₁ ∧
        ∀ w : ℝ → ℝ, ContDiff ℝ 1 w → w a = x₀ → w b = x₁ → K σ a b z ≤ K σ a b w := by
  unfold IsGlobalMinimizer
  constructor
  · rintro ⟨hz, ha, hb, h⟩
    refine ⟨hz, ha, hb, fun w hw wa wb => ?_⟩
    have := h w hw wa wb
    rw [action_eq σ d a b hσ z hz, action_eq σ d a b hσ w hw, ha, hb, wa, wb] at this
    linarith
  · rintro ⟨hz, ha, hb, h⟩
    refine ⟨hz, ha, hb, fun w hw wa wb => ?_⟩
    have := h w hw wa wb
    rw [action_eq σ d a b hσ z hz, action_eq σ d a b hσ w hw, ha, hb, wa, wb]
    linarith

lemma line_deriv (a b x₀ x₁ t : ℝ) :
    HasDerivAt (line a b x₀ x₁) ((x₁ - x₀) / (b - a)) t := by
  have h := (((hasDerivAt_id t).sub_const a).mul_const ((x₁ - x₀) / (b - a))).const_add x₀
  unfold line
  exact h.congr_deriv (by simp)

lemma K_split (σ a b x₀ x₁ : ℝ) (hab : a < b) (w : ℝ → ℝ)
    (hw : ContDiff ℝ 1 w) (wa : w a = x₀) (wb : w b = x₁) :
    K σ a b w = (∫ t in a..b, (deriv w t - (x₁ - x₀) / (b - a)) ^ 2 / σ ^ 2)
      + K σ a b (line a b x₀ x₁) := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (x₁ - x₀) / (b - a) := ⟨_, rfl⟩
  have hw' : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hint : (∫ t in a..b, deriv w t) = x₁ - x₀ := by
    rw [← wa, ← wb]
    apply intervalIntegral.integral_deriv_eq_sub
    · intro t _
      exact (hw.differentiable (by simp)) t
    · exact hw'.intervalIntegrable _ _
  have hx : x₁ - x₀ = m * (b - a) := by
    rw [hm, div_mul_cancel₀ _ hne]
  have hline : K σ a b (line a b x₀ x₁) = (b - a) * (m ^ 2 / σ ^ 2 + σ ^ 2) := by
    unfold K
    have : ∀ t, deriv (line a b x₀ x₁) t = m := by
      intro t
      rw [hm]
      exact (line_deriv a b x₀ x₁ t).deriv
    simp only [this]
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have c1 : Continuous (fun t => (deriv w t - m) ^ 2 / σ ^ 2) := by fun_prop
  have c2 : Continuous (fun t => 2 * m / σ ^ 2 * deriv w t) := by fun_prop
  have c3 : Continuous (fun t => 2 * m / σ ^ 2 * deriv w t + (σ ^ 2 - m ^ 2 / σ ^ 2)) := by
    fun_prop
  have hpt : ∀ t, deriv w t ^ 2 / σ ^ 2 + σ ^ 2 =
      (deriv w t - m) ^ 2 / σ ^ 2 + (2 * m / σ ^ 2 * deriv w t + (σ ^ 2 - m ^ 2 / σ ^ 2)) := by
    intro t; ring
  have hKw : K σ a b w = (∫ t in a..b, (deriv w t - m) ^ 2 / σ ^ 2)
      + (2 * m / σ ^ 2 * (x₁ - x₀) + (b - a) * (σ ^ 2 - m ^ 2 / σ ^ 2)) := by
    unfold K
    rw [intervalIntegral.integral_congr (g := fun t => (deriv w t - m) ^ 2 / σ ^ 2
          + (2 * m / σ ^ 2 * deriv w t + (σ ^ 2 - m ^ 2 / σ ^ 2))) (fun t _ => hpt t),
      intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
      intervalIntegral.integral_add (c2.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hint, intervalIntegral.integral_const, smul_eq_mul]
  rw [← hm, hKw, hline, hx]
  ring

end Aux428237

open Aux428237

theorem OMA.solution : type_of% @OMA.S_mo_428237.main := by
  intro σ hσ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d e h
    have h1 : alternativeDrift σ e d = 0 := by
      rw [← h]; exact drift_zero σ d
    exact drift_zero_iff σ e d hσ h1
  · intro d
    constructor
    · rw [drift_eq]
      apply ContDiff.div
      · unfold s; fun_prop
      · unfold positiveSeed; fun_prop
      · intro x; exact (upos d x).ne'
    · rintro ⟨c, hc⟩
      have h0 : c = 0 := by
        have h2 := congrFun hc d
        rw [drift_zero] at h2
        exact h2.symm
      have h1 : alternativeDrift σ d (d + 1) = 0 := by
        rw [hc]; exact h0
      have := drift_zero_iff σ d (d + 1) hσ h1
      linarith
  · intro d e a b x₀ x₁ z
    rw [min_iff σ d a b x₀ x₁ hσ, min_iff σ e a b x₀ x₁ hσ]
  · intro d a b x₀ x₁ hab
    have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    have lc : ContDiff ℝ 1 (line a b x₀ x₁) := by
      unfold line; fun_prop
    have la : line a b x₀ x₁ a = x₀ := by simp [line]
    have lb : line a b x₀ x₁ b = x₁ := by
      unfold line
      rw [mul_div_cancel₀ _ hne]
      ring
    have hle : ∀ w : ℝ → ℝ, ContDiff ℝ 1 w → w a = x₀ → w b = x₁ →
        K σ a b (line a b x₀ x₁) ≤ K σ a b w := by
      intro w hw wa wb
      rw [K_split σ a b x₀ x₁ hab w hw wa wb]
      have : 0 ≤ ∫ t in a..b, (deriv w t - (x₁ - x₀) / (b - a)) ^ 2 / σ ^ 2 :=
        intervalIntegral.integral_nonneg hab.le (fun t _ => by positivity)
      linarith
    refine ⟨(min_iff σ d a b x₀ x₁ hσ _).mpr ⟨lc, la, lb, hle⟩, ?_⟩
    intro z hz
    obtain ⟨zc, za, zb, zmin⟩ := (min_iff σ d a b x₀ x₁ hσ z).mp hz
    have h1 := zmin _ lc la lb
    rw [K_split σ a b x₀ x₁ hab z zc za zb] at h1
    have zc' : Continuous (deriv z) := zc.continuous_deriv le_rfl
    have c1 : Continuous (fun t => (deriv z t - (x₁ - x₀) / (b - a)) ^ 2 / σ ^ 2) := by
      fun_prop
    have hd : ∀ t ∈ Icc a b, deriv z t = (x₁ - x₀) / (b - a) := by
      intro t ht
      by_contra hcon
      have hpos : 0 < ∫ t in a..b, (deriv z t - (x₁ - x₀) / (b - a)) ^ 2 / σ ^ 2 := by
        apply intervalIntegral.integral_pos hab c1.continuousOn
        · intro x _; positivity
        · refine ⟨t, ht, ?_⟩
          have h2 : deriv z t - (x₁ - x₀) / (b - a) ≠ 0 := sub_ne_zero.mpr hcon
          have h3 : 0 < (deriv z t - (x₁ - x₀) / (b - a)) ^ 2 := by positivity
          have h4 : 0 < σ ^ 2 := by positivity
          exact div_pos h3 h4
      linarith
    have hg : ∀ t, HasDerivAt (fun t => z t - line a b x₀ x₁ t)
        (deriv z t - (x₁ - x₀) / (b - a)) t := by
      intro t
      exact (((zc.differentiable (by simp)) t).hasDerivAt).sub (line_deriv a b x₀ x₁ t)
    have hconst := constant_of_has_deriv_right_zero
      (f := fun t => z t - line a b x₀ x₁ t) (a := a) (b := b)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t ht => by
        have h2 := hg t
        rw [hd t (Ico_subset_Icc_self ht), sub_self] at h2
        exact h2.hasDerivWithinAt)
    intro t ht
    have h2 := hconst t ht
    simp only [za, la, sub_self] at h2
    exact sub_eq_zero.mp h2

end
