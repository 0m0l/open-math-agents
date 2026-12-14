import OMAStatements.S_mo_366521
import Mathlib.Tactic.Abel

open OMA.S_mo_366521

theorem OMA.solution : type_of% @OMA.S_mo_366521.main := by
  intro E _ _ M hM hc
  refine ⟨hM, ?_⟩
  intro x hx y hy a b ha hb hab
  let radius (u : E) := Metric.infDist u Mᶜ
  let center : E := a • x + b • y
  let r : ℝ := a * radius x + b * radius y
  change r ≤ Metric.infDist center Mᶜ
  apply (Metric.le_infDist hc).2
  intro z hz
  by_contra! hdist
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hdist
  let v : E := r⁻¹ • (z - center)
  have hv : ‖v‖ < 1 := by
    have h : ‖z - center‖ < r := by
      rw [← dist_eq_norm, dist_comm]
      exact hdist
    calc
      ‖v‖ = r⁻¹ * ‖z - center‖ := by
        dsimp only [v]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      _ < r⁻¹ * r := mul_lt_mul_of_pos_left h (inv_pos.mpr hr)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have move {u : E} (hu : u ∈ M) : u + radius u • v ∈ M := by
    have hnonneg : 0 ≤ radius u := Metric.infDist_nonneg
    rcases hnonneg.eq_or_lt with heq | hpos
    · simpa [← heq] using hu
    · by_contra h
      have hl : radius u ≤ dist u (u + radius u • v) :=
        Metric.infDist_le_dist_of_mem (s := Mᶜ) h
      have hnorm : dist u (u + radius u • v) = radius u * ‖v‖ := by
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos hpos]
      rw [hnorm] at hl
      exact (not_le_of_gt (mul_lt_mul_of_pos_left hv hpos)) (by simpa using hl)
  have hcomb := hM (move hx) (move hy) ha hb hab
  have heq : a • (x + radius x • v) + b • (y + radius y • v) = z := by
    calc
      _ = center + r • v := by
        simp only [center, r, smul_add, smul_smul, add_smul]
        abel
      _ = z := by
        dsimp only [v]
        rw [smul_inv_smul₀ hr.ne']
        abel
  rw [heq] at hcomb
  exact hz hcomb
