import Mathlib

/-!
# Banach-Mazur distance from finite-dimensional subspaces of ℓ_p to Hilbert space

Source: https://mathoverflow.net/questions/237917

For a real Banach space `X` and `n ≥ 1`, `d_n(X) = sup d(E, ℓ_2^n)`, the supremum running over
all `n`-dimensional subspaces `E` of `X`, where `d` is the Banach-Mazur distance
`d(E, F) = inf { ‖T‖ ‖T⁻¹‖ : T : E → F a linear isomorphism }`.
Question 1 asks why `d_n(ℓ_p) = n^{|p-2|}` holds. This file states that claim for every
`1 ≤ p < ∞` and every `n ≥ 1`, with `ℓ_p` the real sequence space `lp (fun _ : ℕ => ℝ) p`
and `ℓ_2^n` the Euclidean space `EuclideanSpace ℝ (Fin n)`.
-/

namespace OMA.S_mo_237917

open scoped ENNReal

/-- Banach-Mazur distance `d(E, F) = inf ‖T‖ ‖T⁻¹‖` over continuous linear isomorphisms. -/
noncomputable def bmDist (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ℝ :=
  sInf {r : ℝ | ∃ T : E ≃L[ℝ] F,
    r = ‖(T : E →L[ℝ] F)‖ * ‖(T.symm : F →L[ℝ] E)‖}

/-- `d_n(X)`: supremum of `d(E, ℓ_2^n)` over all `n`-dimensional subspaces `E` of `X`. -/
noncomputable def dn (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ E : Submodule ℝ X, Module.finrank ℝ E = n ∧
    r = bmDist E (EuclideanSpace ℝ (Fin n))}

/-- The claimed formula `d_n(ℓ_p) = n^{|p-2|}` for all `1 ≤ p < ∞` and `n ≥ 1`. -/
theorem main :
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → ∀ n : ℕ, 1 ≤ n →
      dn (lp (fun _ : ℕ => ℝ) p) n = (n : ℝ) ^ |p.toReal - 2| := by
  sorry

end OMA.S_mo_237917
