import OMAReductions.R_Erdos101_erdos_101_R60
import Mathlib

namespace OMA.R60H1Proof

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

lemma g2 (A B C : EuclideanSpace ℝ (Fin 2)) :
    AffineMap.lineMap A (AffineMap.lineMap B C (1 / 2 : ℝ)) (2 / 3 : ℝ) =
      AffineMap.lineMap B (AffineMap.lineMap C A (1 / 2 : ℝ)) (2 / 3 : ℝ) :=
  pt_eq (by simp only [lm]; ring) (by simp only [lm]; ring)

lemma g3 (A B C : EuclideanSpace ℝ (Fin 2)) :
    AffineMap.lineMap A (AffineMap.lineMap B C (1 / 2 : ℝ)) (2 / 3 : ℝ) =
      AffineMap.lineMap C (AffineMap.lineMap A B (1 / 2 : ℝ)) (2 / 3 : ℝ) :=
  pt_eq (by simp only [lm]; ring) (by simp only [lm]; ring)

end OMA.R60H1Proof

open OMA.R60H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R60.H1 := by
  intro S B _ L₁ _ L₂ _ L₃ _ A B₀ C
  dsimp only
  intro hA1 hM1 hB2 hM2 hC3 hM3
  have n1 : ‖(2 / 3 : ℝ)‖ = 2 / 3 := by rw [Real.norm_eq_abs]; norm_num
  have n2 : ‖(1 : ℝ) - 2 / 3‖ = 1 / 3 := by rw [Real.norm_eq_abs]; norm_num
  have n3 : ‖(1 : ℝ) - 2‖ = 1 := by rw [Real.norm_eq_abs]; norm_num
  have n4 : ‖(2 : ℝ)‖ = 2 := by rw [Real.norm_eq_abs]; norm_num
  refine ⟨AffineMap.lineMap_mem _ hA1 hM1, ?_, ?_, AffineMap.lineMap_mem _ hA1 hM1,
    AffineMap.lineMap_mem _ hB2 hM2, AffineMap.lineMap_mem _ hC3 hM3, g2 A B₀ C, g3 A B₀ C,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g2]
    exact AffineMap.lineMap_mem _ hB2 hM2
  · rw [g3]
    exact AffineMap.lineMap_mem _ hC3 hM3
  · exact pt_eq (by simp only [lm]; ring) (by simp only [lm]; ring)
  · exact pt_eq (by simp only [lm]; ring) (by simp only [lm]; ring)
  · exact pt_eq (by simp only [lm]; ring) (by simp only [lm]; ring)
  · exact pt_eq (by simp only [lm]; ring) (by simp only [lm]; ring)
  · simp only [lm]
    ring
  · simp only [lm]
    ring
  · rw [dist_left_lineMap, dist_lineMap_right, n1, n2]
    ring
  · rw [dist_left_lineMap, dist_lineMap_right, dist_right_lineMap, dist_left_lineMap, n1, n2, n3,
      n4]
    ring
