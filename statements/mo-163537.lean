import Mathlib.Analysis.Matrix.Spectrum

/-!
# Rayleigh quotient eigenvalue bounds for real symmetric matrices

Source: https://mathoverflow.net/questions/163537 (question body).
In the context of approximating the extremal eigenvalues of a real symmetric matrix `A`
(e.g., via the Lanczos method), the Rayleigh quotient `xᵀ A x / (xᵀ x)` is bounded between the
minimum and maximum eigenvalues of `A`.

Conventions:
* `A : Matrix (Fin n) (Fin n) ℝ` is symmetric (`hA : A.IsHermitian`) with `0 < n` (so
  `Finset.univ : Finset (Fin n)` is nonempty).
* `hA.eigenvalues : Fin n → ℝ` are the real eigenvalues of `A` from `Mathlib.Analysis.Matrix.Spectrum`.
* We prove that for every vector `x : Fin n → ℝ`:
  `(Finset.univ.inf' hne hA.eigenvalues) * dotProduct x x ≤ dotProduct x (A.mulVec x)` and
  `dotProduct x (A.mulVec x) ≤ (Finset.univ.sup' hne hA.eigenvalues) * dotProduct x x`.

Credit: @yhay81

Not stated here: Lanczos iterations, Krylov subspaces, thick-restart schemes, or the
question's query on dynamic matrix updates.
-/

namespace OMA.S_mo_163537

theorem main :
    ∀ (n : ℕ) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
      (x : Fin n → ℝ),
      haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      (Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues) * dotProduct x x ≤
        dotProduct x (A.mulVec x) ∧
      dotProduct x (A.mulVec x) ≤
        (Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues) * dotProduct x x := by
  sorry

end OMA.S_mo_163537
