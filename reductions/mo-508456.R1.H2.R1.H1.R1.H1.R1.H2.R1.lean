import OMAReductions.R_mo_508456_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1

open MeasureTheory Set

-- Fast growth: x grows by a large factor across short index buffers, at arbitrarily fine scales.
-- Lacunary sequences and sequences such as 2 ^ sqrt n have this property. Squares do not.
def H1 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 0 < x i) →
    Summable (fun i ↦ 1 / (x i : ℝ)) →
    (∀ C : ℕ, 0 < C → ∃ e : ℕ, 0 < e ∧ ∀ j : ℕ, 0 < j → j < C →
      C ^ 3 * e * x (j * (C * e)) ≤ x (j * (C * e) + e)) →
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ENNReal.ofReal c ≤ volume {a : ℝ | a ∈ Ioo (0 : ℝ) 1 ∧
      ∃ n : ℕ, k ≤ n ∧ ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
        (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
        2 * (k : ℝ) + 1 < (n : ℝ) * (r - l)}

-- Clustered: at arbitrarily late times n, all but a small proportion of the first n terms lie in
-- one arithmetic progression of length proportional to n (for example sparse unions of long blocks).
def H2 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 0 < x i) →
    Summable (fun i ↦ 1 / (x i : ℝ)) →
    (∀ M : ℕ, 0 < M → ∃ C : ℕ, 0 < C ∧ ∀ start : ℕ, ∃ n : ℕ, start ≤ n ∧ ∃ a d : ℕ, 0 < d ∧
      ∃ E : Finset ℕ, M * E.card ≤ n ∧ ∀ i < n, i ∉ E → ∃ j : ℕ, j < C * n ∧ x i = a + d * j) →
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ENNReal.ofReal c ≤ volume {a : ℝ | a ∈ Ioo (0 : ℝ) 1 ∧
      ∃ n : ℕ, k ≤ n ∧ ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
        (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
        2 * (k : ℝ) + 1 < (n : ℝ) * (r - l)}

-- The core: neither fast nor clustered, for example squares.
def H3 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 0 < x i) →
    Summable (fun i ↦ 1 / (x i : ℝ)) →
    (∀ q : ℝ, 1 < q → ∃ i, (x (i + 1) : ℝ) < q * (x i : ℝ)) →
    ¬ (∀ C : ℕ, 0 < C → ∃ e : ℕ, 0 < e ∧ ∀ j : ℕ, 0 < j → j < C →
      C ^ 3 * e * x (j * (C * e)) ≤ x (j * (C * e) + e)) →
    ¬ (∀ M : ℕ, 0 < M → ∃ C : ℕ, 0 < C ∧ ∀ start : ℕ, ∃ n : ℕ, start ≤ n ∧ ∃ a d : ℕ, 0 < d ∧
      ∃ E : Finset ℕ, M * E.card ≤ n ∧ ∀ i < n, i ∉ E → ∃ j : ℕ, j < C * n ∧ x i = a + d * j) →
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ENNReal.ofReal c ≤ volume {a : ℝ | a ∈ Ioo (0 : ℝ) 1 ∧
      ∃ n : ℕ, k ≤ n ∧ ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
        (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
        2 * (k : ℝ) + 1 < (n : ℝ) * (r - l)}

theorem main : H1 → H2 → H3 → OMA.R_mo_508456_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro fast clustered core x hx hp hs hn
  by_cases hf : ∀ C : ℕ, 0 < C → ∃ e : ℕ, 0 < e ∧ ∀ j : ℕ, 0 < j → j < C →
      C ^ 3 * e * x (j * (C * e)) ≤ x (j * (C * e) + e)
  · exact fast x hx hp hs hf
  · by_cases hc : ∀ M : ℕ, 0 < M → ∃ C : ℕ, 0 < C ∧ ∀ start : ℕ, ∃ n : ℕ, start ≤ n ∧ ∃ a d : ℕ, 0 < d ∧
      ∃ E : Finset ℕ, M * E.card ≤ n ∧ ∀ i < n, i ∉ E → ∃ j : ℕ, j < C * n ∧ x i = a + d * j
    · exact clustered x hx hp hs hc
    · exact core x hx hp hs hn hf hc

end OMA.R_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1
