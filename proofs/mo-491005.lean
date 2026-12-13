import OMAStatements.S_mo_491005
import Mathlib

open Matrix in
open scoped Matrix.Norms.Operator in
theorem OMA.solution : type_of% @OMA.S_mo_491005.main := by
  intro n A B a b c d h δ hh hδ X L hcond
  set α : ℝ := 1 + c * d with hαdef
  set N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (a * d / h ^ 2) • (X ^ 2) + (b * d / h) • X with hN
  have hL : L = α • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - N := by
    simp only [L, hN]
    abel
  have hNle : ‖N‖ ≤ |a * d / h ^ 2| * ‖X‖ ^ 2 + |b * d / h| * ‖X‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : ‖X ^ 2‖ ≤ ‖X‖ ^ 2 := norm_pow_le _ _
    have h2 := abs_nonneg (a * d / h ^ 2)
    gcongr
  have hgap : δ ≤ |α| - ‖N‖ := by linarith
  have hαpos : 0 < |α| := by linarith [norm_nonneg N]
  have hα0 : α ≠ 0 := abs_pos.1 hαpos
  set t := α⁻¹ • N with ht
  have htn : ‖t‖ = |α|⁻¹ * ‖N‖ := by rw [ht, norm_smul, Real.norm_eq_abs, abs_inv]
  have ht1 : ‖t‖ < 1 := by
    rw [htn, inv_mul_lt_iff₀ hαpos]
    linarith
  have hL2 : L = α • (1 - t) := by
    rw [hL, ht, smul_sub, smul_smul, mul_inv_cancel₀ hα0, one_smul]
  set S := ∑' k : ℕ, t ^ k with hS
  have hS1 : (1 - t) * S = 1 := mul_neg_geom_series t ht1
  have hLM : L * (α⁻¹ • S) = 1 := by
    rw [hL2, smul_mul_smul_comm, mul_inv_cancel₀ hα0, one_smul, hS1]
  have hinv : L⁻¹ = α⁻¹ • S := Matrix.inv_eq_right_inv hLM
  refine ⟨?_, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det L).2 (Matrix.isUnit_det_of_right_inverse hLM)
  · rw [hinv, norm_smul, Real.norm_eq_abs, abs_inv]
    have hSle := tsum_geometric_le_of_norm_lt_one t ht1
    rw [norm_one, sub_self, zero_add] at hSle
    have hpos1 : 0 < 1 - ‖t‖ := by linarith
    calc |α|⁻¹ * ‖S‖ ≤ |α|⁻¹ * (1 - ‖t‖)⁻¹ := by gcongr; exact hSle
      _ = 1 / (|α| - ‖N‖) := by
        rw [htn]
        field_simp
      _ ≤ 1 / δ := one_div_le_one_div_of_le hδ hgap
