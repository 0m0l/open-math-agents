import OMAReductions.R_arxiv_2210_00027_R1_H2_R1
import Mathlib

/-!
An elementary parity comparison reduces sharpness to the ordinary
discrete Hilbert transform. In the equal-parity blocks the kernel
recurs at half scale. The opposite-parity blocks are half shifts.
-/

namespace OMA.R_arxiv_2210_00027_R1_H2_R1_H4_R1
open OMA.S_arxiv_2210_00027 Finset

/-- Restrict the transform estimate to arbitrary finite intervals. -/
def H1 : Prop := ∀ p : ℝ, 2 < p → ∀ C ∈ boundConstants p,
    ∀ m : ℕ, ∀ x : ℕ → ℝ, ∀ b : ℤ,
      (∑ i ∈ range m, |1 / Real.pi * (∑ j ∈ range m,
        x j / (((i:ℝ) + (b:ℝ) - (j:ℝ)) + 1/2))| ^ p) ≤ C ^ p * ∑ j ∈ range m, |x j| ^ p

/-- Parity comparison in all dyadic dimensions, with the convention that
division by zero on the diagonal contributes zero. -/
def H2 : Prop := ∀ p : ℝ, 2 < p → ∀ C : ℝ, 0 ≤ C →
    (∀ m : ℕ, ∀ x : ℕ → ℝ, ∀ b : ℤ,
      (∑ i ∈ range m, |1 / Real.pi * (∑ j ∈ range m,
        x j / (((i:ℝ) + (b:ℝ) - (j:ℝ)) + 1/2))| ^ p) ≤ C ^ p * ∑ j ∈ range m, |x j| ^ p) →
    ∀ r : ℕ, ∀ x : ℕ → ℝ,
      (∑ i ∈ range (2^r), |1 / Real.pi * (∑ j ∈ range (2^r),
        x j / ((i:ℝ) - (j:ℝ)))| ^ p) ≤ C ^ p * ∑ j ∈ range (2^r), |x j| ^ p

/-- Classical sharp lower bound for the unshifted discrete Hilbert transform. -/
def H3 : Prop := ∀ p : ℝ, 2 < p → ∀ C : ℝ, 0 ≤ C →
    (∀ r : ℕ, ∀ x : ℕ → ℝ,
      (∑ i ∈ range (2^r), |1 / Real.pi * (∑ j ∈ range (2^r),
        x j / ((i:ℝ) - (j:ℝ)))| ^ p) ≤ C ^ p * ∑ j ∈ range (2^r), |x j| ^ p) → hilbertNorm p ≤ C

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2210_00027_R1_H2_R1.H4 := by
  intro finite parity sharp p hp C hC
  exact sharp p hp C hC.1 (parity p hp C hC.1 (finite p hp C hC))

end OMA.R_arxiv_2210_00027_R1_H2_R1_H4_R1
