import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.LSeries.DirichletContinuation

namespace OMA.S_mo_211034

/-!
Explicit lower bounds on `‖L(1, χ)‖` and explicit upper bounds on any real
exceptional zero `β ∈ (0, 1)` of `L(s, χ)` for any real non-principal
Dirichlet character `χ` to an arbitrary modulus `N`.
-/
theorem main :
    ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N),
      χ ^ 2 = 1 → χ ≠ 1 →
      (χ.IsPrimitive → (1 : ℝ) / (4 * Real.sqrt N) ≤ ‖χ.LFunction 1‖) ∧
      ((Nat.totient N : ℝ) / (4 * (N : ℝ) * Real.sqrt N) ≤ ‖χ.LFunction 1‖) ∧
      (∀ β : ℝ, 0 < β → β < 1 → χ.LFunction β = 0 →
        β ≤ 1 - 1 / (128 * Real.sqrt N * (Real.log N) ^ 2)) := by
  sorry

end OMA.S_mo_211034
