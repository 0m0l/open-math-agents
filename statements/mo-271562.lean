import Mathlib

/-!
# Canonical bundle numerics of elliptic surfaces with prescribed multiple fibres

Source: https://mathoverflow.net/questions/271562
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks whether over any compact Riemann surface with marked points x_i of multiplicities m_i there is an elliptic surface with positive Euler characteristic and multiple fibres of multiplicity m_i (yes: base change of a rational elliptic surface followed by logarithmic transformations, which do not change the Euler number 12 d). Scope: the existence construction is not formalized. main proves the exact numerics of the resulting surfaces through the degree delta = 2g - 2 + d + sum (1 - 1/m_i) of the canonical bundle formula, d being the holomorphic Euler characteristic, d at least 1: delta is positive for genus at least 1 or d at least 3; for genus 0 and d = 2 it vanishes exactly with no multiple fibres (K3); for genus 0 and d = 1 it is negative with at most one multiple fibre, nonnegative with two and zero exactly for multiplicities (2,2) (Enriques), positive with three or more.
-/

namespace OMA.S_mo_271562

/-- Degree of the canonical bundle formula for a relatively minimal elliptic surface over a
curve of genus g with holomorphic Euler characteristic d and multiple fibres of
multiplicities ms. -/
def delta (g d : ℕ) (ms : List ℕ) : ℚ :=
  2 * (g : ℚ) - 2 + d + (ms.map (fun m : ℕ => 1 - 1 / (m : ℚ))).sum

theorem main :
    (∀ (g d : ℕ) (ms : List ℕ), (∀ m ∈ ms, 2 ≤ m) → 1 ≤ g → 1 ≤ d → 0 < delta g d ms) ∧
    (∀ (d : ℕ) (ms : List ℕ), (∀ m ∈ ms, 2 ≤ m) → 3 ≤ d → 0 < delta 0 d ms) ∧
    (∀ (ms : List ℕ), (∀ m ∈ ms, 2 ≤ m) →
      (0 ≤ delta 0 2 ms ∧ (delta 0 2 ms = 0 ↔ ms = []))) ∧
    (∀ m₁ m₂ : ℕ, 2 ≤ m₁ → 2 ≤ m₂ →
      (0 ≤ delta 0 1 [m₁, m₂] ∧ (delta 0 1 [m₁, m₂] = 0 ↔ m₁ = 2 ∧ m₂ = 2))) ∧
    (∀ (ms : List ℕ), (∀ m ∈ ms, 2 ≤ m) → 3 ≤ ms.length → 0 < delta 0 1 ms) ∧
    (∀ (ms : List ℕ), (∀ m ∈ ms, 2 ≤ m) → ms.length ≤ 1 → delta 0 1 ms < 0) := by
  sorry

end OMA.S_mo_271562
