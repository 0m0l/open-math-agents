import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.Module.Submodule.Defs

/-!
# An elementary linear algebra problem

Source: https://mathoverflow.net/questions/86537, question body, loose remark (0):
the problem of computing `W̄` is only interesting if `0 < n₁ < n₀`.
Credit: @yhay81

Conventions. `K` is a field, `E` the algebra of `n × n` matrices over `K`, and `V₀`, `V₁`
the left `E`-modules of `n × n₀` and `n × n₁` matrices (`Matrix (Fin n) (Fin n₀) K` and
`Matrix (Fin n) (Fin n₁) K`). As remark (1) of the question says, the `E`-module maps
`V₀ → V₁` are exactly the right multiplications `v ↦ v * B` by an `n₀ × n₁` matrix `B`;
`Hom_E(V₀, V₁)` is written that way here. For a `K`-subspace `W ⊆ V₀`,
`W̄ = {v ∈ V₀ | f(v) ∈ f(W) for all f ∈ Hom_E(V₀, V₁)}`.

Stated here: the precise content of remark (0), that outside `0 < n₁ < n₀` the closure is
trivial to compute: (a) if `n₀ ≤ n₁` then `W̄ = W`; (b) if `n₁ = 0` then `W̄ = V₀`.

Not stated: the question's actual request, an algorithm computing a basis of `W̄` when
`0 < n₁ < n₀`, and remarks (1) and (2).
-/

namespace OMA.S_mo_86537

/-- `W̄`: the vectors `v` with `v * B ∈ W * B` for every `n₀ × n₁` matrix `B`. -/
def closure {K : Type*} [Field K] {n n₀ : ℕ} (n₁ : ℕ)
    (W : Submodule K (Matrix (Fin n) (Fin n₀) K)) : Set (Matrix (Fin n) (Fin n₀) K) :=
  {v | ∀ B : Matrix (Fin n₀) (Fin n₁) K, ∃ w ∈ W, v * B = w * B}

/-- Remark (0): if `n₀ ≤ n₁` then `W̄ = W`, and if `n₁ = 0` then `W̄` is all of `V₀`. -/
theorem main :
    ∀ (K : Type*) [Field K] (n n₀ n₁ : ℕ) (W : Submodule K (Matrix (Fin n) (Fin n₀) K)),
      (n₀ ≤ n₁ → closure n₁ W = (W : Set (Matrix (Fin n) (Fin n₀) K))) ∧
      (n₁ = 0 → closure n₁ W = Set.univ) := by
  sorry

end OMA.S_mo_86537
