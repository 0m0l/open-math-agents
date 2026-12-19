import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# A unitary-preserving bilinear map with mixed transpose blocks

Source: https://mathoverflow.net/questions/267829

The source proposes a decomposition for a complex bilinear map that sends pairs of
unitaries to unitaries, with each input appearing as a tensor factor up to transpose.
This statement gives a counterexample for the first tensor factor. Even with the second
input fixed at the identity, there is no single choice of unitary left and right factors.
The transpose choice itself is allowed to depend on the first input.
-/

namespace OMA.S_mo_267829

open Matrix
open scoped Kronecker

/-- Matrices on one qubit. -/
abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

/-- Matrices on the tensor product of two qubits. -/
abbrev TwoQubits := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- The action of the first input on the first factor alone. -/
def onFirst (A : Qubit) : TwoQubits := A ⊗ₖ (1 : Qubit)

/-- A single left-right unitary pair cannot represent every first-input slice this way. -/
theorem main :
    ∃ Φ : Qubit →ₗ[ℂ] Qubit →ₗ[ℂ] TwoQubits,
      (∀ U V : Qubit, U ∈ unitaryGroup (Fin 2) ℂ → V ∈ unitaryGroup (Fin 2) ℂ →
        Φ U V ∈ unitaryGroup (Fin 2 × Fin 2) ℂ) ∧
      ¬ ∃ L R : TwoQubits,
        L ∈ unitaryGroup (Fin 2 × Fin 2) ℂ ∧ R ∈ unitaryGroup (Fin 2 × Fin 2) ℂ ∧
        ∀ U : Qubit, U ∈ unitaryGroup (Fin 2) ℂ →
          Φ U 1 = L * onFirst U * R ∨ Φ U 1 = L * onFirst Uᵀ * R := by
  sorry

end OMA.S_mo_267829
