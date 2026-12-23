import Mathlib

/-!
# Seven-qubit codes detecting all single-qubit errors

Source: https://openquantumproblems.com/p/A49 (Open Quantum Problems, A49,
"What remains open", accessed 2026-12-23).
Credit: @TheBeems

The source reports a dimension-24 construction and an exclusion of dimension
26 without a purity or additivity assumption. It asks whether dimension 25
is attainable. This is the affirmative proposition of that open question.
See also Xiang's OqpA49.ExistsQuantumCode in quantum-code-7-25-2-lean.

Index the computational basis by seven bits. A one-site operator preserves
the other six bits. Its compression scalar can depend on the site and Pauli.
Linearity and idempotence then cover every one-site operator.
-/

namespace OMA.S_maximum_seven_qubit_distance_two_code

abbrev Bits := Fin 7 → Fin 2
abbrev QubitOp := Matrix (Fin 2) (Fin 2) ℂ
abbrev CodeOp := Matrix Bits Bits ℂ

noncomputable def pauliX : QubitOp := !![0, 1; 1, 0]
noncomputable def pauliY : QubitOp := !![0, -Complex.I; Complex.I, 0]
noncomputable def pauliZ : QubitOp := !![1, 0; 0, -1]

noncomputable def atSite (j : Fin 7) (A : QubitOp) : CodeOp :=
  Matrix.of fun u v =>
    if ∀ k : Fin 7, k ≠ j → u k = v k then A (u j) (v j) else 0

def detects (P : CodeOp) : Prop :=
  ∀ j : Fin 7, ∀ A : QubitOp, (A = pauliX ∨ A = pauliY ∨ A = pauliZ) →
    ∃ c : ℂ, P * atSite j A * P = c • P

theorem main :
    ∃ P : CodeOp, Matrix.conjTranspose P = P ∧ P * P = P ∧
      Matrix.rank P = 25 ∧ detects P := by
  sorry

end OMA.S_maximum_seven_qubit_distance_two_code
