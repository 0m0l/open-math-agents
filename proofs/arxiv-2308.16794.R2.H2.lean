import OMAReductions.R_arxiv_2308_16794_R2
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2308_16794_R2.H2 := by
  intro c E D M N L X cp c1 dp dist cmp nonneg sum1 sum2 up lo strict
  have bound (n : ℕ) :
      L (n+1) * X n ≤ (1-c) * (L (2*(n+1)) * X n) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cmp (n+1) (by omega)).1 (nonneg n)
  have mid : N < M + (1-c) * ∑' n, L (2*(n+1)) * X n := by
    rw [← tsum_mul_left]
    rcases strict with h | ⟨i,hi,pos⟩
    · exact lt_of_lt_of_le h (add_le_add_right
        (sum1.tsum_le_tsum bound (sum2.mul_left (1-c))) M)
    · apply lt_of_le_of_lt lo
      apply add_lt_add_right
      apply sum1.tsum_lt_tsum (i := i) bound _ (sum2.mul_left (1-c))
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right ((cmp (i+1) (by omega)).2 (by omega)) pos
  rw [lt_div_iff₀ dp]
  linarith only [mid, mul_le_mul_of_nonneg_left dist cp.le,
    mul_le_mul_of_nonneg_left up (sub_nonneg.mpr c1.le)]
