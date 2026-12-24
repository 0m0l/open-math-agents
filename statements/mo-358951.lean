import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Hilb and Laplace estimates for Jacobi polynomials at negative parameters

Source: https://mathoverflow.net/questions/358951
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The question asks whether the stated Szegő estimates extend to
α, β ≤ −1. The polynomials are specified by their finite binomial
formula, which remains defined when the orthogonality weight is not
integrable. The error constants are uniform in the angle within each
specified window.
-/

namespace OMA.S_mo_358951

open scoped BigOperators

noncomputable section

def realChoose (x : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, (x - (j : ℝ))) / (k.factorial : ℝ)

def jacobi (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    realChoose ((n : ℝ) + α) k * realChoose ((n : ℝ) + β) (n - k) *
      ((x - 1) / 2) ^ (n - k) * ((x + 1) / 2) ^ k

def besselJ (α x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * (x / 2) ^ (2 * (k : ℝ) + α) /
    ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + α + 1))

def waveNumber (α β : ℝ) (n : ℕ) : ℝ := (n : ℝ) + (α + β + 1) / 2

def hilbError (α β : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  let N := waveNumber α β n
  (Real.sin (θ / 2)) ^ α * (Real.cos (θ / 2)) ^ β * jacobi α β n (Real.cos θ) -
    N ^ (-α) * (Real.Gamma ((n : ℝ) + α + 1) / (n.factorial : ℝ)) *
    Real.sqrt (θ / Real.sin θ) * besselJ α (N * θ)

def laplaceAmplitude (α β θ : ℝ) : ℝ :=
  Real.pi ^ (-(1 / 2 : ℝ)) * (Real.sin (θ / 2)) ^ (-α - 1 / 2) *
    (Real.cos (θ / 2)) ^ (-β - 1 / 2)

def laplaceError (α β : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  jacobi α β n (Real.cos θ) -
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * laplaceAmplitude α β θ *
      Real.cos (waveNumber α β n * θ - (α + 1 / 2) * Real.pi / 2)

theorem main :
    ∀ (α β : ℝ), α ≤ -1 → β ≤ -1 →
      (∀ (c ε : ℝ), 0 < c → 0 < ε →
        ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < n₀ ∧
          ∀ n : ℕ, n₀ ≤ n →
            0 < waveNumber α β n ∧
            (∀ θ : ℝ, c / (n : ℝ) ≤ θ → θ ≤ Real.pi - ε →
              |hilbError α β n θ| ≤
                C * θ ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) ∧
            (∀ θ : ℝ, 0 < θ → θ ≤ c / (n : ℝ) →
              |hilbError α β n θ| ≤ C * θ ^ (α + 2) * (n : ℝ) ^ α)) ∧
      (∀ c : ℝ, 0 < c →
        ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < n₀ ∧
          ∀ n : ℕ, n₀ ≤ n → ∀ θ : ℝ,
            c / (n : ℝ) ≤ θ → θ ≤ Real.pi - c / (n : ℝ) →
            |laplaceError α β n θ| ≤
              C * (n : ℝ) ^ (-(1 / 2 : ℝ)) * laplaceAmplitude α β θ /
                ((n : ℝ) * Real.sin θ)) := by
  sorry

end

end OMA.S_mo_358951
