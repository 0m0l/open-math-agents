import Mathlib

/-!
# Integer non-termination of linear-constraint loops

Source: https://arxiv.org/abs/2612.23692
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_linear_constraint_loops_integer_termination

/-- A linear-constraint loop in dimension `d`, given by its constraints `(aᵢ, bᵢ, hᵢ)` (the rows of
`A`, `B` and `h`; a missing entry of a row counts as 0): a step goes from `x` to `x'` when
`Σⱼ aᵢⱼ xⱼ + Σⱼ bᵢⱼ x'ⱼ ≥ hᵢ` for every constraint `i`. -/
def Step (d : ℕ) (C : List (List ℤ × List ℤ × ℤ)) (x x' : Fin d → ℤ) : Prop :=
  ∀ c ∈ C, c.2.2 ≤ ∑ j : Fin d, (c.1.getD j 0 * x j + c.2.1.getD j 0 * x' j)

/-- Non-termination over `ℤ`: some infinite sequence of integer vectors (free initial state) has every
consecutive pair satisfying the constraints. -/
def NonTerminating (d : ℕ) (C : List (List ℤ × List ℤ × ℤ)) : Prop :=
  ∃ x : ℕ → Fin d → ℤ, ∀ n, Step d C (x n) (x (n + 1))

/-- Integer non-termination of linear-constraint loops is decidable. -/
theorem main : ComputablePred fun p : ℕ × List (List ℤ × List ℤ × ℤ) => NonTerminating p.1 p.2 := by
  sorry

end OMA.S_linear_constraint_loops_integer_termination
