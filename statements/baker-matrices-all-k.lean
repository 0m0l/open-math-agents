import Mathlib

/-!
# Baker's matrices are strong shift equivalent for every k

Source: https://arxiv.org/abs/2609.03567
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_baker_matrices_all_k

/-- One step `R * S → S * R` between square matrices with entries in `0, 1, 2, …` (of any sizes `n`
and `m`; `R` is `n × m`, `S` is `m × n`). -/
def ElemStep (X Y : Σ n : ℕ, Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∃ (R : Matrix (Fin X.1) (Fin Y.1) ℕ) (S : Matrix (Fin Y.1) (Fin X.1) ℕ), X.2 = R * S ∧ Y.2 = S * R

/-- For every `k ≥ 1`, `[[1, k + 1], [k, 1]]` and `[[1, k(k + 1)], [1, 1]]` are joined by a finite chain of
such steps. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    Relation.ReflTransGen ElemStep ⟨2, !![1, k + 1; k, 1]⟩ ⟨2, !![1, k * (k + 1); 1, 1]⟩ := by
  sorry

end OMA.S_baker_matrices_all_k
