import OMAStatements.S_mo_255709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255709.main := by
  intro ι U H _ _ _ _ _ e Q q σ D hQ hq0 hqs
  intro f a
  have ha : ∀ j, a j = q j • D (σ (e j)) (e j) := by
    intro j
    simp only [a, f, map_smul, ContinuousLinearMap.smul_apply, smul_smul]
    rw [Real.mul_self_sqrt (hq0 j)]
  have hn : ∀ j, ‖e j‖ = 1 := fun j => e.orthonormal.1 j
  have hb : ∀ j, ‖D (σ (e j)) (e j)‖ ≤ ‖D‖ * ‖σ‖ := by
    intro j
    calc ‖D (σ (e j)) (e j)‖ ≤ ‖D (σ (e j))‖ * ‖e j‖ := (D (σ (e j))).le_opNorm _
      _ ≤ (‖D‖ * ‖σ (e j)‖) * ‖e j‖ := by gcongr; exact D.le_opNorm _
      _ ≤ (‖D‖ * (‖σ‖ * ‖e j‖)) * ‖e j‖ := by gcongr; exact σ.le_opNorm _
      _ = ‖D‖ * ‖σ‖ := by rw [hn]; ring
  have hab : ∀ j, ‖a j‖ ≤ q j * (‖D‖ * ‖σ‖) := by
    intro j
    rw [ha, norm_smul, Real.norm_of_nonneg (hq0 j)]
    exact mul_le_mul_of_nonneg_left (hb j) (hq0 j)
  have hsn : Summable (fun j => ‖a j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hab (hqs.mul_right _)
  have hsa : Summable a := Summable.of_norm hsn
  refine ⟨hsn, ?_, ?_, fun ℓ => ?_⟩
  · congr 1
    refine tsum_congr fun j => ?_
    rw [ha, hQ, map_smul, map_smul, ContinuousLinearMap.smul_apply]
  · rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_assoc]
    gcongr
    calc ‖∑' j, a j‖ ≤ ∑' j, ‖a j‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' j, q j * (‖D‖ * ‖σ‖) := Summable.tsum_le_tsum hab hsn (hqs.mul_right _)
      _ = (‖D‖ * ‖σ‖) * ∑' j, q j := by rw [tsum_mul_right, mul_comm]
  · rw [map_smul, ContinuousLinearMap.map_tsum ℓ hsa, smul_eq_mul]
    congr 1
    refine tsum_congr fun j => ?_
    rw [ha, map_smul, smul_eq_mul]
