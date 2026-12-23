import OMAReductions.R_Erdos101_erdos_101_R55
import Mathlib

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R55.H1 := by
  intro S B hB L₁ hL₁ L₂ hL₂ A B₀ C D hA hC hB₀ hD
  dsimp only
  have m1 : AffineMap.lineMap A C (1 / 2 : ℝ) ∈ L₁ := AffineMap.lineMap_mem _ hA hC
  have m2 : AffineMap.lineMap B₀ D (1 / 2 : ℝ) ∈ L₂ := AffineMap.lineMap_mem _ hB₀ hD
  refine ⟨m1, m2, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · ext i; simp only [lm]; ring
  · ext i; simp only [lm]; ring
  · simp only [lm]; ring
  · simp only [lm]; ring
  · have key : (AffineMap.lineMap A C (1 / 2 : ℝ) 0 - AffineMap.lineMap B₀ D (1 / 2 : ℝ) 0) ^ 2 +
        (AffineMap.lineMap A C (1 / 2 : ℝ) 1 - AffineMap.lineMap B₀ D (1 / 2 : ℝ) 1) ^ 2 = 0 := by
      simp only [lm]; linear_combination (1 / 4 : ℝ) * h
    generalize AffineMap.lineMap A C (1 / 2 : ℝ) = p at key m1 ⊢
    generalize AffineMap.lineMap B₀ D (1 / 2 : ℝ) = q at key m2 ⊢
    have hG : p = q := by
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
    exact ⟨hG, m1, hG ▸ m2⟩
