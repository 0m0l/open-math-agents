import OMAStatements.S_mo_344423
import Mathlib

open OMA.S_mo_344423 in
theorem OMA.solution : type_of% @OMA.S_mo_344423.main := by
  intro n hn p γ hp hγ
  constructor
  · rintro ⟨lower, upper, hl, hlu, hb⟩
    by_contra hne
    have he : p - 2 + γ ≠ 0 := by intro h; exact hne (by linarith)
    set e := p - 2 + γ with he_def
    have hp1 : 0 < p - 1 := by linarith
    set c : ℝ := (upper + 1) / (p - 1) with hc
    have hc0 : 0 < c := div_pos (by linarith) hp1
    set t : ℝ := c ^ e⁻¹ with ht
    have ht0 : 0 < t := Real.rpow_pos_of_pos hc0 _
    have hte : t ^ e = c := Real.rpow_inv_rpow hc0.le he
    let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
    have hu : ‖u‖ = 1 := by simp [u]
    let y : EuclideanSpace ℝ (Fin n) := t • u
    have hy : ‖y‖ = t := by simp only [y, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
    have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; linarith
    have hbd := (hb y hy0 y).2
    unfold weightedForm at hbd
    rw [real_inner_self_eq_norm_sq, hy, ← he_def, hte] at hbd
    have ht2 : (t ^ 2 / t) ^ 2 = t ^ 2 := by field_simp
    rw [ht2] at hbd
    have hcm : (p - 1) * c = upper + 1 := by rw [hc]; field_simp
    have : c * (t ^ 2 + (p - 2) * t ^ 2) = (upper + 1) * t ^ 2 := by
      rw [← hcm]; ring
    rw [this] at hbd
    have ht2p : 0 < t ^ 2 := by positivity
    nlinarith
  · intro hγ2
    refine ⟨1, p - 1, one_pos, by linarith, fun y hy z => ?_⟩
    unfold weightedForm
    rw [show p - 2 + γ = 0 by rw [hγ2]; ring, Real.rpow_zero, one_mul]
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hcs : |inner ℝ y z| ≤ ‖y‖ * ‖z‖ := abs_real_inner_le_norm y z
    have hq : (inner ℝ y z / ‖y‖) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have := sq_le_sq' (abs_le.mp hcs).1 (abs_le.mp hcs).2
      nlinarith
    have hq0 : 0 ≤ (inner ℝ y z / ‖y‖) ^ 2 := sq_nonneg _
    constructor
    · nlinarith
    · nlinarith
