import OMAStatements.S_mo_438284
import Mathlib

open MeasureTheory Set in
theorem OMA.W298.L1 (t s : ℝ) (ht : 0 < t) (hs : 0 ≤ s) (hst : s + t ≤ 1) :
    OMA.S_mo_438284.ballMean t s = 1 := by
  unfold OMA.S_mo_438284.ballMean
  have : {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s^2 + 2*s*t*u + t^2 ≤ 1} = Icc (-1) 1 := by
    ext u
    simp only [Set.mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      have h3 : s * t * u ≤ s * t := by
        have : 0 ≤ s * t := mul_nonneg hs ht.le
        nlinarith
      nlinarith [mul_nonneg hs ht.le]
  rw [this, Real.volume_real_Icc]
  norm_num

open MeasureTheory Set in
theorem OMA.W298.L2 (t s : ℝ) (ht : 0 < t) (ht1 : t < 1) (hs : 0 < s) (hs1 : s < 1)
    (hst : 1 < s + t) :
    OMA.S_mo_438284.ballMean t s ≤ 1 - (s + t - 1) / 2 := by
  unfold OMA.S_mo_438284.ballMean
  have hsub : {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s^2 + 2*s*t*u + t^2 ≤ 1} ⊆ Icc (-1) (2 - s - t) := by
    intro u hu
    simp only [Set.mem_ofPred_eq] at hu
    obtain ⟨h1, -, h3⟩ := hu
    refine ⟨h1, ?_⟩
    by_contra hcon
    have hcon := not_le.mp hcon
    have hp : 0 < s * t := mul_pos hs ht
    have h4 : 0 < (s * t) * (u - (2 - s - t)) := mul_pos hp (by linarith)
    have h5 : s * t < 1 := by nlinarith
    have h6 : 0 ≤ (s + t - 1) * (s + t + 1 - 2 * (s * t)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hle : volume.real {u : ℝ | -1 ≤ u ∧ u ≤ 1 ∧ s^2 + 2*s*t*u + t^2 ≤ 1}
      ≤ volume.real (Icc (-1 : ℝ) (2 - s - t)) :=
    measureReal_mono hsub (by simp)
  rw [Real.volume_real_Icc] at hle
  have : max (2 - s - t - (-1)) 0 = 3 - s - t := by
    rw [max_eq_left (by linarith)]; ring
  rw [this] at hle
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_438284.main := by
  intro t ht0 ht1 hd
  have hD := hd.hasDerivAt
  rw [hasDerivAt_iff_isLittleO] at hD
  have hev := hD.def (c := 1 / 8) (by norm_num)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set d := deriv (OMA.S_mo_438284.ballMean t) (1 - t)
  have hx : OMA.S_mo_438284.ballMean t (1 - t) = 1 :=
    OMA.W298.L1 t (1 - t) ht0 (by linarith) (by linarith)
  set δ := min (ε / 2) (min ((1 - t) / 2) (t / 2)) with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]; exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ (1 - t) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ t / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hl := hball (y := 1 - t - δ) (by
    rw [Real.dist_eq]
    have : 1 - t - δ - (1 - t) = -δ := by ring
    rw [this, abs_neg, abs_of_pos hδ0]; linarith)
  have hr := hball (y := 1 - t + δ) (by
    rw [Real.dist_eq]
    have : 1 - t + δ - (1 - t) = δ := by ring
    rw [this, abs_of_pos hδ0]; linarith)
  rw [hx, OMA.W298.L1 t (1 - t - δ) ht0 (by linarith) (by linarith)] at hl
  rw [hx] at hr
  have hr2 := OMA.W298.L2 t (1 - t + δ) ht0 ht1 (by linarith) (by linarith) (by linarith)
  have e1 : 1 - t - δ - (1 - t) = -δ := by ring
  have e2 : 1 - t + δ - (1 - t) = δ := by ring
  rw [e1] at hl
  rw [e2] at hr
  simp only [smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ0, sub_self, zero_sub] at hl hr
  rw [abs_mul, abs_neg, abs_of_pos hδ0] at hl
  have hd' : |d| ≤ 1 / 8 := by
    have : δ * |d| ≤ δ * (1 / 8) := by linarith
    exact le_of_mul_le_mul_left this hδ0
  have hd2 := abs_le.mp hd'
  have hr3 := (abs_le.mp hr).1
  nlinarith [hd2.1, hd2.2]
