import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R2.H2.R1
-- Credit: @rossallandahl
-- H2 := ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),     (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →     (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = 4 * A.card

open EuclideanGeometry

-- Each line of A carries exactly four points of S, by the definition of a four-point line.
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H2_R1.H2 := by
  classical
  intro S A hA
  rw [Nat.mul_comm]
  refine Finset.sum_const_nat fun L hL => ?_
  rw [← (hA L hL).2, ← Set.ncard_coe_finset]
  congr 1
  ext
  simp [and_comm]
