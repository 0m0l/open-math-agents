import Mathlib

/-!
Source: https://mathoverflow.net/questions/345017

A distribution supported on a real polynomial zero set is locally a
functional on a finite thickening of that zero set. More precisely, on
each compact set it factors through the test functions modulo a power of
the squared modulus of the defining polynomial. The exponent can depend
on the compact set but is uniform over its test functions. The converse
also holds, with no regularity assumption on the zero set.
-/

open Function Set TopologicalSpace
open scoped Distributions ContDiff

namespace OMA.S_mo_345017

/-- The complex polynomial evaluated on a real vector. -/
noncomputable def evaluate {d : ℕ} (p : MvPolynomial (Fin d) ℂ) (x : Fin d → ℝ) : ℂ :=
  MvPolynomial.eval (fun i ↦ (x i : ℂ)) p

/-- The squared modulus of the evaluation, a smooth real defining function. -/
noncomputable def definingFunction {d : ℕ} (p : MvPolynomial (Fin d) ℂ) (x : Fin d → ℝ) : ℝ :=
  (evaluate p x).re ^ 2 + (evaluate p x).im ^ 2

theorem main : ∀ (d : ℕ) (p : MvPolynomial (Fin d) ℂ)
    (T : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℂ)),
    Distribution.IsVanishingOn T {x | evaluate p x ≠ 0} ↔
      ∀ K : Compacts (Fin d → ℝ), ∃ N : ℕ, 0 < N ∧
        ∀ φ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ),
          tsupport φ ⊆ K → (∀ x, ψ x = definingFunction p x ^ N * φ x) → T ψ = 0 := by sorry

end OMA.S_mo_345017
