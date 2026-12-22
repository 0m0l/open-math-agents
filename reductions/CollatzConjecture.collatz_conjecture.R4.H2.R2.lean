import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4

-- Reduction CollatzConjecture.collatz_conjecture.R4.H2.R2 of step CollatzConjecture.collatz_conjecture.R4.H2
-- Credit: @aaddbda

/-!
# Dyadic-Shell Cauchy-Condensation Reduction for R4.H2

Reduces the post-Tao logarithmic almost-universal target hypothesis R4.H2 to:
- H1: an unconditional dyadic shell-to-harmonic comparison at dyadic scale 2 ^ K.
- H2: a weighted dyadic-shell Cesaro bound for integers whose Collatz orbit drops
  strictly below sqrt n without hitting a.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2

open CollatzConjecture
open Classical

def H1 : Prop :=
  ∀ (S : ℕ → Prop) (d K : ℕ), 0 < d → 1 ≤ K →
    (2 * d : ℚ) * ∑ j ∈ Finset.range K,
      ((@Finset.filter ℕ S (fun _ => Classical.propDecidable _)
        (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ))).card : ℚ) /
        (2 ^ j : ℚ) ≤ (K : ℚ) →
    (d : ℚ) * ∑ n ∈ @Finset.filter ℕ S (fun _ => Classical.propDecidable _)
      (Finset.Ico (1 : ℕ) (2 ^ K : ℕ)), (1 : ℚ) / n <
    ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K : ℕ), (1 : ℚ) / n

def H2 : Prop :=
  ∀ d M : ℕ, 0 < d → ∃ K a : ℕ, M ≤ K ∧ 0 < a ∧
    (d : ℚ) * ∑ j ∈ Finset.range K,
      ((@Finset.filter ℕ (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧
        ¬ ∃ t : ℕ, collatzStep^[t] n = a) (fun _ => Classical.propDecidable _)
        (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ))).card : ℚ) / (2 ^ j : ℚ) ≤ (K : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4.H2 := by
  intro h1 h2 d N hd
  obtain ⟨K, a, hMK, ha, hbound⟩ := h2 (2 * d) (max N 1) (by omega)
  refine ⟨2 ^ K, a, ?_, ha, ?_⟩
  · exact le_trans (le_trans (Nat.le_max_left N 1) hMK) (Nat.lt_two_pow_self.le)
  · have hbound' : (2 * d : ℚ) * ∑ j ∈ Finset.range K,
        ((@Finset.filter ℕ (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧
          ¬ ∃ t : ℕ, collatzStep^[t] n = a) (fun _ => Classical.propDecidable _)
          (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1) : ℕ))).card : ℚ) / (2 ^ j : ℚ) ≤ (K : ℚ) := by
      push_cast at hbound
      exact hbound
    convert h1 (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧
      ¬ ∃ t : ℕ, collatzStep^[t] n = a) d K hd (by omega) hbound' using 1
    simp

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2
