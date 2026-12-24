import OMAReductions.R_mo_508456_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_508456_R1_H2_R1_H1_R1_H1_R1

open MeasureTheory Set

-- Hadamard lacunary sequences (compare Peres and Yang, arXiv 2606.28860, Theorem 1.1).
def H1 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 0 < x i) →
    ∀ q : ℝ, 1 < q → (∀ i, q * (x i : ℝ) ≤ (x (i + 1) : ℝ)) →
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ENNReal.ofReal c ≤ volume {a : ℝ | a ∈ Ioo (0 : ℝ) 1 ∧
      ∃ n : ℕ, k ≤ n ∧ ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
        (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
        2 * (k : ℝ) + 1 < (n : ℝ) * (r - l)}

-- Summable sequences with no uniform Hadamard ratio (for example squares).
def H2 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 0 < x i) →
    Summable (fun i ↦ 1 / (x i : ℝ)) →
    (∀ q : ℝ, 1 < q → ∃ i, (x (i + 1) : ℝ) < q * (x i : ℝ)) →
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ENNReal.ofReal c ≤ volume {a : ℝ | a ∈ Ioo (0 : ℝ) 1 ∧
      ∃ n : ℕ, k ≤ n ∧ ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
        (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
        2 * (k : ℝ) + 1 < (n : ℝ) * (r - l)}

theorem main : H1 → H2 → OMA.R_mo_508456_R1_H2_R1_H1_R1.H1 := by
  intro lacunary sparse x hx hp hs
  by_cases hl : ∃ q : ℝ, 1 < q ∧ ∀ i, q * (x i : ℝ) ≤ (x (i + 1) : ℝ)
  · obtain ⟨q, hq, hlac⟩ := hl
    exact lacunary x hx hp q hq hlac
  · push_neg at hl
    exact sparse x hx hp hs hl

end OMA.R_mo_508456_R1_H2_R1_H1_R1_H1_R1
