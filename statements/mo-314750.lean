import Mathlib

/-!
# Special unitary subgroups with trivial intersection with local gates
Source: https://mathoverflow.net/questions/314750

The question asks when `SU(2^n)` has a subgroup isomorphic to some `SU(k)`,
`k ≥ 2`, with trivial intersection with the tensor-product image of `SU(2)^n`.
The asker also permits scalar matrices in the intersection in a comment.
For every `n ≥ 2` there is a copy of `SU(2)` with intersection exactly the
identity. For fewer than two factors, even the condition allowing scalars is
impossible. The comment discussion suggests approaches without a proof.

An injective group homomorphism describes the isomorphic subgroup by its image.
No continuity is lost: by van der Waerden's automatic continuity theorem every
abstract homomorphism from `SU(k)` to a compact Lie group is continuous, so the
image is a closed Lie subgroup isomorphic to `SU(k)` (the construction used for
`n ≥ 2` is moreover explicitly continuous: a conjugated block embedding).
The computational basis of the ambient special unitary group is indexed by
`Fin n → Fin 2`. `localProduct` gives the entries of the standard tensor product
of the `n` two-dimensional matrices in this basis.
-/

namespace OMA.S_mo_314750

open scoped BigOperators

abbrev Qubits (n : ℕ) := Fin n → Fin 2
abbrev SU (ι : Type) [Fintype ι] [DecidableEq ι] := Matrix.specialUnitaryGroup ι ℂ

def localProduct {n : ℕ} (g : Fin n → SU (Fin 2)) : Matrix (Qubits n) (Qubits n) ℂ :=
  fun i j => ∏ q, (g q).val (i q) (j q)

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∃ f : SU (Fin 2) →* SU (Qubits n),
      Function.Injective f ∧
        ∀ x : SU (Fin 2), ∀ g : Fin n → SU (Fin 2),
          (f x).val = localProduct g → f x = 1) ∧
    (∀ n : ℕ, n < 2 → ¬ ∃ (k : ℕ) (f : SU (Fin k) →* SU (Qubits n)),
      2 ≤ k ∧ Function.Injective f ∧
        ∀ x : SU (Fin k), ∀ g : Fin n → SU (Fin 2),
          (f x).val = localProduct g → ∃ t : ℂ,
            (f x).val = t • (1 : Matrix (Qubits n) (Qubits n) ℂ)) := by
  sorry

end OMA.S_mo_314750
