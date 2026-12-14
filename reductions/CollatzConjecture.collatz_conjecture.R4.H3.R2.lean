import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4

-- Reduction CollatzConjecture.collatz_conjecture.R4.H3.R2 of step CollatzConjecture.collatz_conjecture.R4.H3
-- Credit: @aaddbda

/-!
# Odd Dyadic Lower-Density-to-Log-Density Reduction for R4.H3

Reduces the mod-432 predecessor positive lower logarithmic density hypothesis R4.H3 to:
- H1: an unconditional lemma converting positive lower odd dyadic-shell Cesaro density
  into positive lower logarithmic density.
- H2: positive lower odd dyadic-shell Cesaro density of predecessors of every b congruent
  to 5 modulo 432.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2

open CollatzConjecture
open Classical

def H1 : Prop :=
  ∀ (S : ℕ → Prop),
    (∃ c K₀ : ℕ, 0 < c ∧ ∀ K : ℕ, K₀ ≤ K →
      (K : ℚ) ≤ (c : ℚ) * ∑ j ∈ Finset.range K,
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
          (2 ^ j : ℚ)) →
    ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
      ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n ≤
      (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter S, (1 : ℚ) / n

def H2 : Prop :=
  ∀ b : ℕ, b % 432 = 5 → ∃ c K₀ : ℕ, 0 < c ∧ ∀ K : ℕ, K₀ ≤ K →
    (K : ℚ) ≤ (c : ℚ) * ∑ j ∈ Finset.range K,
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
        (fun m => Odd m ∧ ∃ t : ℕ, collatzStep^[t] m = b)).card : ℚ) / (2 ^ j : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4.H3 := by
  intro h1 h2 b hb
  obtain ⟨d, N, hd, hlog⟩ := h1 (fun n => ∃ t : ℕ, collatzStep^[t] n = b) (by convert h2 b hb)
  refine ⟨d, N, hd, fun X hNX => ?_⟩
  convert hlog X hNX

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R2
