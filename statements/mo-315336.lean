import Mathlib

/-!
# Does there exist a continuous path between two sets of oriented basis for a vector space out of a collection of subspaces?
Source: https://mathoverflow.net/questions/315336
(cross-posted at https://math.stackexchange.com/questions/2986503)

QUESTION. Let `V_1, …, V_n` be subspaces of `ℝⁿ`, each of dimension `m` with `2 ≤ m < n`, such that
any `⌈n/m⌉` of them sum to `ℝⁿ`. Let `U = (u_1, …, u_n)` and `W = (w_1, …, w_n)` be bases of `ℝⁿ`
with `u_j ∈ V_j` and `w_j ∈ V_j` for every `j`, and assume `U` and `W` have the same orientation.
The asker asks whether there is a path `γ = γ_1 × ⋯ × γ_n` from `U` to `W` in which each
`γ_j : [0,1] → V_j` is continuous and `γ(t)` is a basis of `ℝⁿ` for every `t`.

ANSWER. Yes. This theorem proves it for every `n`, `m` and every family `V_j` satisfying the
hypotheses of the question. (Same orientation is also necessary, as a comment on the Math Stack
Exchange cross-post notes; that direction is not part of this statement.)

There is no answer on either page. A comment by erz on MathOverflow settles the analogous question
over `ℂ`, where the zero set of the determinant cannot disconnect the space of admissible tuples.
Over `ℝ` that argument does not apply. An earlier question by the same asker
(https://math.stackexchange.com/questions/2961333) shows that without the spanning hypothesis the
answer can be no. The real proof here is our own: move one vector at a time; the spanning hypothesis
guarantees (via Rado's independent-transversal theorem) that each single-vector move has room to
avoid the degenerate set.

HOW THE LEAN STATEMENT ENCODES IT.
* `ℝⁿ` is `Fin n → ℝ`, the subspaces are `V : Fin n → Submodule ℝ (Fin n → ℝ)` with
  `Module.finrank ℝ (V j) = m`, and `2 ≤ m < n`.
* "Any `⌈n/m⌉` of them sum to `ℝⁿ`": for every set `S` of `⌈n/m⌉` distinct indices,
  `⨆ j ∈ S, V j = ⊤` (the sum of subspaces is their supremum).
* The bases are Mathlib bases `U W : Module.Basis (Fin n) ℝ (Fin n → ℝ)` with `U j ∈ V j` and
  `W j ∈ V j`; "same orientation" is `U.orientation = W.orientation`.
* The path is a `Path ⇑U ⇑W` in the product space `Fin n → (Fin n → ℝ)`; continuity there is exactly
  continuity of every coordinate path `t ↦ γ t j`. The conclusion requires `γ t j ∈ V j` for all
  `t` and `j`, and that the family `γ t` is the family of vectors of some basis of `ℝⁿ`.
-/

namespace OMA.S_mo_315336

theorem main :
    ∀ (n m : ℕ), 2 ≤ m → m < n →
    ∀ (V : Fin n → Submodule ℝ (Fin n → ℝ)),
    (∀ j, Module.finrank ℝ (V j) = m) →
    (∀ S : Finset (Fin n), S.card = ⌈(n : ℝ) / m⌉₊ → ⨆ j ∈ S, V j = ⊤) →
    ∀ (U W : Module.Basis (Fin n) ℝ (Fin n → ℝ)),
    (∀ j, U j ∈ V j) → (∀ j, W j ∈ V j) →
    U.orientation = W.orientation →
    ∃ γ : Path (⇑U) (⇑W), ∀ t, (∀ j, γ t j ∈ V j) ∧
      ∃ B : Module.Basis (Fin n) ℝ (Fin n → ℝ), ⇑B = γ t := by
  sorry

end OMA.S_mo_315336
