import OMAStatements.S_mo_366521
import Mathlib

-- Problem: mo-366521
-- Upstream: https://mathoverflow.net/questions/366521
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_366521.main := by
  intro E _ _ M hM hc
  refine ⟨hM, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  let r := a * Metric.infDist x Mᶜ + b * Metric.infDist y Mᶜ
  let p := a • x + b • y
  change r ≤ Metric.infDist p Mᶜ
  apply (Metric.le_infDist hc).mpr
  intro z hz
  by_contra! h
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg h
  let v := r⁻¹ • (z - p)
  have hv : ‖v‖ < 1 := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_lt_iff₀ hr, mul_one, ← dist_eq_norm, dist_comm]
    exact h
  have shift (u : E) (hu : u ∈ M) : u + Metric.infDist u Mᶜ • v ∈ M := by
    rcases (Metric.infDist_nonneg (x := u) (s := Mᶜ)).eq_or_lt with he | hp
    · simpa [← he] using hu
    by_contra hn
    have hd := Metric.infDist_le_dist_of_mem (x := u)
      (show u + Metric.infDist u Mᶜ • v ∈ Mᶜ from hn)
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hp] at hd
    exact (not_lt_of_ge hd) (mul_lt_of_lt_one_right hp hv)
  apply hz
  have hm := hM (shift x hx) (shift y hy) (a := a) (b := b) ha
    hb hab
  rw [smul_add, smul_add, smul_smul a, smul_smul b, add_add_add_comm, ← add_smul] at hm
  change p + r • v ∈ M at hm
  unfold v at hm
  rw [smul_inv_smul₀ hr.ne', add_sub_cancel] at hm
  exact hm
