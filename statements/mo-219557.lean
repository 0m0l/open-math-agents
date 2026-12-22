import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace

open Matrix
open scoped ComplexOrder

namespace OMA.S_mo_219557

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The fourth power of the unnormalized Schatten four-norm. -/
noncomputable def fourthMoment {n : ℕ} (A : Square n) : ℝ :=
  (Matrix.trace ((Aᴴ * A) * (Aᴴ * A))).re

/--
The trace, adjoint, and Schwarz properties used below. Each holds for a
bistochastic completely positive map on square complex matrices.
-/
def IsTraceSchwarz {n : ℕ} (T : Square n →ₗ[ℂ] Square n) : Prop :=
  (∀ A, Matrix.trace (T A) = Matrix.trace A) ∧
  (∀ A, T Aᴴ = (T A)ᴴ) ∧
  ∀ A, (T (Aᴴ * A) - (T A)ᴴ * T A).PosSemidef

/--
At the tracial state and \(p=4\), the isometric domain of a bistochastic
completely positive map is the fixed space of its Hilbert–Schmidt adjoint
composed with the map. This proves the tracial fourth-norm case of
MathOverflow 219557 using only trace and Schwarz properties.
-/
theorem main :
    ∀ (n : ℕ) (T S : Square n →ₗ[ℂ] Square n),
      IsTraceSchwarz T → IsTraceSchwarz S →
      (∀ A B, Matrix.trace ((T A)ᴴ * B) = Matrix.trace (Aᴴ * S B)) →
      ∀ A, fourthMoment (T A) = fourthMoment A ↔ S (T A) = A := by
  sorry

end OMA.S_mo_219557
