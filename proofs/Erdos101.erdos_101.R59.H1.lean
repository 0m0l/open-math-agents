import OMAReductions.R_Erdos101_erdos_101_R59
import Mathlib

namespace OMA.R59H1Proof

open EuclideanGeometry

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma pt_eq {X Y : EuclideanSpace ℝ (Fin 2)} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

end OMA.R59H1Proof

open OMA.R59H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R59.H1 := by
  refine ⟨?_, ?_⟩
  · intro A B₀ X
    dsimp only
    simp only [lm]
    ring
  · intro S B _ L₁ _ L₂ _ L₃ _ M₁ _ M₂ _ M₃ _ A B₀ C H hB1 hC1 hC2 hA2 hA3 hB3 hA4 hH4 hB5 hH5
      hC6 hH6 e1 e2
    dsimp only
    refine ⟨AffineMap.lineMap_mem _ hB1 hC1, AffineMap.lineMap_mem _ hC2 hA2,
      AffineMap.lineMap_mem _ hA3 hB3, AffineMap.lineMap_mem _ hA4 hH4,
      AffineMap.lineMap_mem _ hB5 hH5, AffineMap.lineMap_mem _ hC6 hH6, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · linear_combination (-1 : ℝ) * e1 - e2
    · linear_combination (2 : ℝ) * e2
    · linear_combination (-2 : ℝ) * e1 - 2 * e2
    · simp only [lm]
      linear_combination (1 / 4 : ℝ) * e2
    · simp only [lm]
      linear_combination (-1 / 4 : ℝ) * e1
    · simp only [lm]
      linear_combination (1 / 4 : ℝ) * e2
    · simp only [lm]
      linear_combination (-1 / 4 : ℝ) * e1
    · simp only [lm]
      ring
