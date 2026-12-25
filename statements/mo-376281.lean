import Mathlib

/-!
Source: https://mathoverflow.net/questions/376281
Credit: @Kay0k1

Positive translation ray at z=i and j=1: absolute values are comparable to the harmonic series; a norm inverse Hecke factor gives summability. Not the full modular sum or continuation.
-/

namespace OMA.S_mo_376281

theorem main :
  ¬ Summable (fun n : ℕ => (Real.sqrt ((n:ℝ)^2 + 1))⁻¹) ∧
    Summable (fun n : ℕ => (Real.sqrt ((n:ℝ)^2 + 1))⁻¹ ^ 2) := by
  sorry

end OMA.S_mo_376281
