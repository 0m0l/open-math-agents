import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1
import Mathlib

-- Reduction Erdos287.erdos_287.variants.prime_conjecture.R1.H2.R1.H3.R1.H2.R1 of step Erdos287.erdos_287.variants.prime_conjecture.R1.H2.R1.H3.R1.H2
-- Credit: @lee-pedri

open Filter Finset

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1_H2_R1

/-- Prime-power correction bound: the excess of the von Mangoldt correlation sum over
the prime-only double sum is at most `N / 6` for all sufficiently large `N`. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    (∑ q ∈ Finset.Icc ((N + 1) / 2) N,
      ArithmeticFunction.vonMangoldt (2 * q - 1) * ArithmeticFunction.vonMangoldt q) -
    (∑ p ∈ (Finset.Icc N (2 * N)).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
        if p + 1 = 2 * q then Real.log p * Real.log q else 0) ≤ (N : ℝ) / 6

/-- Hardy-Littlewood lower bound for the `2q - 1` von Mangoldt correlation sum. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, (N : ℝ) / 2 ≤
    ∑ q ∈ Finset.Icc ((N + 1) / 2) N,
      ArithmeticFunction.vonMangoldt (2 * q - 1) * ArithmeticFunction.vonMangoldt q

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2
  exact (h1.and h2).mono fun N ⟨hN1, hN2⟩ => by linarith

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R1_H2_R1_H3_R1_H2_R1
