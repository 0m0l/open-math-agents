import Mathlib

namespace OMA.S_mo_461336
noncomputable section
open scoped BigOperators

def row {n : ℕ} (p : Fin n → Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, p i j
def col {n : ℕ} (p : Fin n → Fin n → ℝ) (j : Fin n) : ℝ := ∑ i, p i j
def mutualInfo {n : ℕ} (p : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, p i j * Real.log (p i j / (row p i * col p j))
def probable {n : ℕ} (p : Fin n → Fin n → ℝ) (δ : ℝ) : Set ℝ :=
  {w | ∃ j : Fin n, w = (j.val : ℝ) ∧ 1 - δ ≤ col p j}

/--
Title: Known relations between mutual information and covering number?
Source: https://mathoverflow.net/questions/461336

The data in this statement are laws of a uniformly distributed input and a
constant predictor selected from a finite class.  The diagonal law and the
independent law have the same marginals and the same probable parameter sets,
so they have identical covering numbers at every radius and probability
threshold, while their mutual informations differ.  Thus covering numbers
(and even covering numbers together with the output marginal) do not determine
mutual information.  This is a negative answer to the determination question;
it does not claim that every possible one-sided bound is impossible.
-/
theorem main : ∀ n : ℕ, 2 ≤ n →
  ∃ p q : Fin n → Fin n → ℝ,
    (∀ i j, 0 ≤ p i j ∧ 0 ≤ q i j) ∧
    (∑ i, ∑ j, p i j) = 1 ∧ (∑ i, ∑ j, q i j) = 1 ∧
    (∀ i, row p i = (n : ℝ)⁻¹ ∧ row q i = (n : ℝ)⁻¹) ∧
    (∀ j, col p j = (n : ℝ)⁻¹ ∧ col q j = (n : ℝ)⁻¹) ∧
    (∀ δ, probable p δ = probable q δ) ∧
    (∀ (δ : ℝ) (ε : NNReal),
      Metric.coveringNumber ε (probable p δ) = Metric.coveringNumber ε (probable q δ)) ∧
    mutualInfo p = Real.log n ∧ mutualInfo q = 0 ∧
    mutualInfo p ≠ mutualInfo q := by sorry
end
end OMA.S_mo_461336
