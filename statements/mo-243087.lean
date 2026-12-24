import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic

/-!
# `TSU(n)` completely integrable with 3 `SU(2)` invariant functions?

Source: https://mathoverflow.net/questions/243087, question body: the question works with
`SU(n)` "endowed with the standard bi-invariant metric" and uses this metric to identify the Lie
algebra with its dual.
Credit: @yhay81

This is a background fact beside the question's main point. The question itself (complete
integrability on `T M` via a chain of subgroup-invariant functions) is not stated here.

What is stated is the standard inner product behind that metric, on the Lie algebra
`su(n) = {A : n × n complex matrix | Aᴴ = -A, tr A = 0}`, namely
`B(A, C) = Re (-(tr (A C)))`:

* `B` is real bilinear and symmetric (these two parts are stated for all complex matrices);
* `B` is positive definite on `su(n)`: `B(A, A) ≥ 0`, with equality only for `A = 0`;
* `B` is `Ad`-invariant under the unitary group: `B(U A Uᴴ, U C Uᴴ) = B(A, C)` for every
  `U ∈ U(n)` (Mathlib's `Matrix.unitaryGroup`, which contains `SU(n)`), so the left and right
  translates of `B` give a bi-invariant metric.

Matrices are indexed by `Fin n`, `Aᴴ` is `Matrix.conjTranspose`.
-/

namespace OMA.S_mo_243087

/-- The Lie algebra `su(n)` as a set of complex matrices. -/
def su (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | A.conjTranspose = -A ∧ A.trace = 0}

/-- The form `B(A, C) = Re (-(tr (A C)))`. -/
noncomputable def B {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (-(A * C).trace).re

/-- `B` is a real bilinear, symmetric, positive definite (on `su(n)`) and `Ad(U(n))`-invariant
form. -/
theorem main :
    ∀ n : ℕ,
      (∀ (A A' C : Matrix (Fin n) (Fin n) ℂ) (r : ℝ),
          B (A + A') C = B A C + B A' C ∧ B ((r : ℂ) • A) C = r * B A C) ∧
      (∀ A C : Matrix (Fin n) (Fin n) ℂ, B A C = B C A) ∧
      (∀ A ∈ su n, 0 ≤ B A A ∧ (B A A = 0 ↔ A = 0)) ∧
      (∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ A C : Matrix (Fin n) (Fin n) ℂ,
          B (U * A * U.conjTranspose) (U * C * U.conjTranspose) = B A C) := by
  sorry

end OMA.S_mo_243087
