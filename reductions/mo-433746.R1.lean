import OMAStatements.S_mo_433746

/-!
# Reduction of `mo-433746`

Splits the weak/pointwise eigenfunction equivalence from the existence, asymptotics, and completeness of the eigenbasis.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.R_mo_433746_R1

open OMA.S_mo_433746

/-- Equivalence between weak and pointwise eigenfunctions on the form domain. -/
def H1 : Prop :=
  ∀ (h : ℝ → ℝ) (l : ℝ), Continuous h → ContDiffOn ℝ 2 h interval →
    IsFormDomain h →
    (IsWeakEigenfunction h l ↔
      ∀ x ∈ interval, Tendsto (truncatedOperator h x)
        (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (𝓝 (l * h x)))

/-- Existence, asymptotics, orthonormality, and completeness of the eigenbasis. -/
def H2 : Prop :=
  ∃ (eigenvalue : ℕ → ℝ) (eigenfunction : ℕ → ℝ → ℝ) (C : ℝ),
    0 < C ∧ StrictMono eigenvalue ∧ (∀ j, 0 < eigenvalue j) ∧
    (∀ j, |eigenvalue j - (((j : ℝ) + 1) * Real.pi / 2 - Real.pi / 8)| ≤
      C / ((j : ℝ) + 1)) ∧
    (∀ j, Continuous (eigenfunction j) ∧ ContDiffOn ℝ 2 (eigenfunction j) interval ∧
      (∀ x ∉ interval, eigenfunction j x = 0) ∧
      (∀ x, eigenfunction j (-x) =
        if j % 2 = 0 then eigenfunction j x else -eigenfunction j x) ∧
      IsWeakEigenfunction (eigenfunction j) (eigenvalue j) ∧
      ∀ x ∈ interval,
        Tendsto (truncatedOperator (eigenfunction j) x)
          (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (𝓝 (eigenvalue j * eigenfunction j x))) ∧
    (∀ j k, (∫ x in interval, eigenfunction j x * eigenfunction k x) =
      if j = k then 1 else 0) ∧
    (∀ (h : ℝ → ℝ) (l : ℝ), Continuous h → (∀ x, h (-x) = h x) →
      h ≠ 0 → IsWeakEigenfunction h l →
      ∃ (j : ℕ) (c : ℝ), j % 2 = 0 ∧ l = eigenvalue j ∧
        c ≠ 0 ∧ ∀ x, h x = c * eigenfunction j x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_433746.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_433746_R1
