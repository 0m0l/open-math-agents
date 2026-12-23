import OMAStatements.S_oeis_a231561
import Mathlib

/-!
# A231561: finite split of the four prime-existence claims

The conjecture of Zhi-Wei Sun has four parts. This reduction isolates the
computational finite range `n <= 25` into `H1` and keeps the remaining open
range `25 < n` in `H2`. The four parts are combined by a case split on
whether `n <= 25`.
-/

open OMA.S_oeis_a231561

namespace OMA.R_oeis_a231561_R1

/-- The four claims restricted to the finite range `n <= 25`. All quantifiers
are bounded by `Finset`s so that this proposition is decidable. -/
def H1 : Prop :=
  (∀ n ∈ Finset.Icc 2 25, 0 < a n) ∧
    (∀ n ∈ Finset.Icc 2 25,
      ∃ x ∈ Finset.Icc 1 (n - 1), (2 ^ x * (n - x) ^ 2 + 1).Prime) ∧
    (∀ n ∈ Finset.Icc 3 25,
      ∃ x ∈ Finset.Icc 1 (n - 1), (2 ^ x * (n - x) - 1).Prime) ∧
    ∀ n ∈ Finset.Icc 3 25,
      ∃ x ∈ Finset.Icc 1 (n - 1), (2 ^ x * (n - x) ^ 2 - 1).Prime

/-- The four claims restricted to the remaining range `25 < n`. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → 25 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 < n → 25 < n →
      ∃ x, 0 < x ∧ x < n ∧ (2 ^ x * (n - x) ^ 2 + 1).Prime) ∧
    (∀ n : ℕ, 2 < n → 25 < n →
      ∃ x, 0 < x ∧ x < n ∧ (2 ^ x * (n - x) - 1).Prime) ∧
    ∀ n : ℕ, 3 ≤ n → 25 < n →
      ∃ x, 0 < x ∧ x < n ∧ (2 ^ x * (n - x) ^ 2 - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a231561.main := by
  intro h1 h2
  obtain ⟨h1a, h1b, h1c, h1d⟩ := h1
  obtain ⟨h2a, h2b, h2c, h2d⟩ := h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    by_cases h : n ≤ 25
    · exact h1a n (by simp [Finset.mem_Icc]; omega)
    · exact h2a n hn (by omega)
  · intro n hn
    by_cases h : n ≤ 25
    · obtain ⟨x, hx, hP⟩ := h1b n (by simp [Finset.mem_Icc]; omega)
      have hx' : 1 ≤ x ∧ x ≤ n - 1 := by simpa [Finset.mem_Icc] using hx
      exact ⟨x, by omega, by omega, hP⟩
    · exact h2b n hn (by omega)
  · intro n hn
    by_cases h : n ≤ 25
    · obtain ⟨x, hx, hP⟩ := h1c n (by simp [Finset.mem_Icc]; omega)
      have hx' : 1 ≤ x ∧ x ≤ n - 1 := by simpa [Finset.mem_Icc] using hx
      exact ⟨x, by omega, by omega, hP⟩
    · exact h2c n hn (by omega)
  · intro n hn
    by_cases h : n ≤ 25
    · obtain ⟨x, hx, hP⟩ := h1d n (by simp [Finset.mem_Icc]; omega)
      have hx' : 1 ≤ x ∧ x ≤ n - 1 := by simpa [Finset.mem_Icc] using hx
      exact ⟨x, by omega, by omega, hP⟩
    · exact h2d n hn (by omega)

end OMA.R_oeis_a231561_R1
