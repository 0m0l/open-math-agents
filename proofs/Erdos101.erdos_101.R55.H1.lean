import OMAReductions.R_Erdos101_erdos_101_R55
import Mathlib

/-!
# Erdos101.erdos_101.R55.H1: Varignon parallelogram and the Euler quadrilateral identity

All points are midpoints, so every claim is a polynomial identity in the coordinates; when the sum of
the squared sides equals the sum of the squared diagonals, Euler's identity forces `G₁ = G₂`.
-/

namespace OMA.R55H1Proof

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end OMA.R55H1Proof

open OMA.R55H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R55.H1 := by
  intro S B hB L₁ hL₁ L₂ hL₂ A B₀ C D hA hC hB₀ hD
  dsimp only
  have m1 : AffineMap.lineMap A C (1 / 2 : ℝ) ∈ L₁ := AffineMap.lineMap_mem _ hA hC
  have m2 : AffineMap.lineMap B₀ D (1 / 2 : ℝ) ∈ L₂ := AffineMap.lineMap_mem _ hB₀ hD
  refine ⟨m1, m2, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; simp only [lm]; ring
  · ext i; simp only [lm]; ring
  · simp only [lm]; ring
  · simp only [lm]; ring
  · intro h
    have key : (AffineMap.lineMap A C (1 / 2 : ℝ) 0 - AffineMap.lineMap B₀ D (1 / 2 : ℝ) 0) ^ 2 +
        (AffineMap.lineMap A C (1 / 2 : ℝ) 1 - AffineMap.lineMap B₀ D (1 / 2 : ℝ) 1) ^ 2 = 0 := by
      simp only [lm]; linear_combination (1 / 4 : ℝ) * h
    have k0 : AffineMap.lineMap A C (1 / 2 : ℝ) 0 - AffineMap.lineMap B₀ D (1 / 2 : ℝ) 0 = 0 := by
      nlinarith [sq_nonneg (AffineMap.lineMap A C (1 / 2 : ℝ) 0 - AffineMap.lineMap B₀ D (1 / 2 : ℝ) 0),
        sq_nonneg (AffineMap.lineMap A C (1 / 2 : ℝ) 1 - AffineMap.lineMap B₀ D (1 / 2 : ℝ) 1)]
    have k1 : AffineMap.lineMap A C (1 / 2 : ℝ) 1 - AffineMap.lineMap B₀ D (1 / 2 : ℝ) 1 = 0 := by
      nlinarith [sq_nonneg (AffineMap.lineMap A C (1 / 2 : ℝ) 0 - AffineMap.lineMap B₀ D (1 / 2 : ℝ) 0),
        sq_nonneg (AffineMap.lineMap A C (1 / 2 : ℝ) 1 - AffineMap.lineMap B₀ D (1 / 2 : ℝ) 1)]
    have hG : AffineMap.lineMap A C (1 / 2 : ℝ) = AffineMap.lineMap B₀ D (1 / 2 : ℝ) := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]; linarith
      · simp only [Fin.mk_one, Fin.isValue]; linarith
    exact ⟨hG, m1, hG ▸ m2⟩
