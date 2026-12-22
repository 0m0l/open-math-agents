import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Idempotents and involutions: `A` is idempotent iff `I - 2A` is an involution (char ≠ 2)

Source: https://mathoverflow.net/questions/202757, comment on the question by Benjamin
Steinberg: "If the characteristic is not 2, then A is an idempotent iff I-2A is an
involution", which turns pairs of idempotent matrices into representations of the infinite
dihedral group. The asker then asks about characteristic 2, in particular `GF(2)`.

Conventions: matrices are `Matrix (Fin n) (Fin n) K` over a field `K`; "characteristic not 2"
is `(2 : K) ≠ 0`; idempotent means `A * A = A` and involution means `B * B = 1`.

Stated here: (1) for every field `K` with `(2 : K) ≠ 0`, every `n` and every `n × n` matrix `A`,
`A * A = A ↔ (1 - 2 • A) * (1 - 2 • A) = 1`; (2) the hypothesis on the characteristic is needed:
over `ZMod 2` there is a `2 × 2` matrix `A` that is not idempotent while `1 - 2 • A` is an
involution.

Credit: @yhay81

Not stated here: the question's main ask, the classification of pairs of idempotent matrices up
to simultaneous conjugation (tameness), in any characteristic.
-/

namespace OMA.S_mo_202757

theorem main :
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
      A * A = A ↔ (1 - (2 : K) • A) * (1 - (2 : K) • A) = 1) ∧
    ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
      A * A ≠ A ∧ (1 - (2 : ZMod 2) • A) * (1 - (2 : ZMod 2) • A) = 1 := by
  sorry

end OMA.S_mo_202757
