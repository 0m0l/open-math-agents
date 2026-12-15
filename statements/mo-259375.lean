import Mathlib

open scoped Matrix BigOperators

namespace OMA.S_mo_259375

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def objective {n : ℕ} (ξ G U : Mat n) : ℝ :=
  (Matrix.trace (ξᴴ *
    (Matrix.trace (Gᴴ * U) • (G * Uᴴ) -
      Matrix.trace (Uᴴ * G) • (U * Gᴴ)))).re

def hermitian {n : ℕ} {ξ : Mat n} (hξ : ξᴴ = -ξ) :
    (Complex.I • ξ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hξ]
  simp

noncomputable def radius (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)

noncomputable def phase (x : ℝ) : ℂ := ⟨1 / radius x, x / radius x⟩

/--
MathOverflow question 259375 by aristian crenz, CC BY-SA 3.0.
This adaptation is licensed CC BY-SA 4.0.
https://mathoverflow.net/questions/259375

The maximum of the given trace on the special unitary group is determined by two scalar
equations in the eigenvalues of the Hermitian matrix `i ξ`. The first equation centers the
phases and the second balances the two trace factors.
-/
theorem main :
    ∀ (n : ℕ) (ξ G : Mat n) (hξ : ξᴴ = -ξ),
      ξ.trace = 0 → ξ ≠ 0 → G ∈ Matrix.specialUnitaryGroup (Fin n) ℂ →
      let t := (hermitian hξ).eigenvalues
      ∃ s c : ℝ, 0 < s ∧
        let q := fun i => s * t i + c
        (∑ i, q i / radius (q i)) = 0 ∧
        (∑ i, ((q i) ^ 2 - 1) / radius (q i)) = 0 ∧
        let value := (∑ i, radius (q i)) ^ 2 / (2 * s)
        let P : Mat n := (hermitian hξ).eigenvectorUnitary
        let U₀ := P * Matrix.diagonal (fun i => phase (q i)) * Pᴴ * G
        (∃ u : ℂ, ‖u‖ = 1 ∧ u • U₀ ∈ Matrix.specialUnitaryGroup (Fin n) ℂ ∧
          objective ξ G (u • U₀) = value) ∧
        ∀ U ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, objective ξ G U ≤ value := by
  sorry

end OMA.S_mo_259375