import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H2.R2 (ordinary two-point Chowla)
-- Credit: @FarzanAhmedHossain. Parent reduction R1 by @chris01-dev. (A separate reduction R1.H2.R1 is proposed in #121757.)
-- Splits the target along the proof of OpenAI, "Ordinary two-point correlations of multiplicative
-- functions" (Lean: github.com/openai/math, commit 3344da5, Apache-2.0, lean/OAI/NumberTheory/TwoPoint,
-- conditional theorem liouville_log_saving with its published inputs). The definitions of those inputs
-- are inlined verbatim, so each step is OpenAI's statement.
--   H1  Matomaki-Radziwill-Tao short-interval input for the Liouville function (MRTLiouvilleShortInput).
--   H2  prime number theorem mod 5 with de la Vallee Poussin error (ModFiveThetaInput).
--   H3  the rest of OpenAI's argument: H2 and H1 imply the two-point target.

open Finset Real

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R2

def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X → ∀ α : ℝ,
    (∫ y in (0 : ℝ)..(X : ℝ), ‖∑ n ∈ Icc (⌊y⌋₊ + 1) ⌊y + (H : ℝ)⌋₊,
      ((ArithmeticFunction.liouville n : ℤ) : ℂ) *
        Complex.exp (((2 * π * α * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖) ≤
      C * (H : ℝ) * (X : ℝ) * (log (log (H : ℝ)) / log (H : ℝ) + log (X : ℝ) ^ (-1 / (700 : ℝ)))

def H2 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
    |(∑ p ∈ Icc 0 ⌊x⌋₊, if p.Prime ∧ (if one then p % 5 = 1 else p % 5 ≠ 1) then log p else 0) -
        (if one then 1 / 4 else 3 / 4) * x| ≤ C * x * exp (-c * √(log x))

def H3 : Prop :=
  (∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (one : Bool) (x : ℝ), 2 ≤ x →
    |(∑ p ∈ Icc 0 ⌊x⌋₊, if p.Prime ∧ (if one then p % 5 = 1 else p % 5 ≠ 1) then log p else 0) -
        (if one then 1 / 4 else 3 / 4) * x| ≤ C * x * exp (-c * √(log x))) →
  (∃ C : ℝ, 0 < C ∧ ∀ (X H : ℕ), 10 ≤ H → H ≤ X → ∀ α : ℝ,
    (∫ y in (0 : ℝ)..(X : ℝ), ‖∑ n ∈ Icc (⌊y⌋₊ + 1) ⌊y + (H : ℝ)⌋₊,
      ((ArithmeticFunction.liouville n : ℤ) : ℂ) *
        Complex.exp (((2 * π * α * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖) ≤
      C * (H : ℝ) * (X : ℝ) * (log (log (H : ℝ)) / log (H : ℝ) + log (X : ℝ) ^ (-1 / (700 : ℝ)))) →
  ∀ d : ℕ, 1 ≤ d →
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Icc 1 N,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + d) : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0)

theorem main : H1 → H2 → H3 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1.H2 :=
  fun h1 h2 h3 => h3 h2 h1

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R2
