import Mathlib

/-!
# Decidability of the solvability of quadratic systems

Source: https://mathoverflow.net/questions/424684
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.

The question: given complex unknowns `x_1, …, x_n` and an affine system `A X = B` in the quadratic
monomials `X = [x_i x_j : i ≤ j]`, with entries in a computable subfield of `ℂ`, is there a way of
deciding whether the system has a solution?

Formalization.
* A computable subfield of `ℂ` is a subfield `K : Subfield ℂ` together with a coding of its
  elements by natural numbers (`Primcodable K`, which makes the set of codes and equality
  decidable) for which addition, multiplication, negation and inversion are computable.
* A system is coded by `(n, eqs) : ℕ × List (List (List K) × K)`: there are `n` unknowns
  `x_0, …, x_{n-1}`, and each entry `(a, b)` of `eqs` is one equation (a row of `A` and the
  corresponding entry of `B`): the coefficient of the monomial `x_i x_j` (`i ≤ j < n`) is
  `(a.getD i []).getD j 0` (missing entries are `0`, entries below the diagonal are unused) and
  the right-hand side is `b`. Every system `A X = B` (any `n`, any number of equations) has such a
  code.
* `main` says that solvability over `ℂ` is a computable predicate of the code (Mathlib's
  `ComputablePred`: there is a computable Boolean function equal to it), i.e. there is a single
  algorithm deciding all such systems.
The follow-up about an efficient method avoiding Gröbner bases asks for practical performance
(of software on the asker's own systems) and has no precise mathematical content here.
-/

namespace OMA.S_mo_424684

/-- The coefficient of `x_i x_j` (for `i ≤ j`) in an equation whose row of `A` is coded by `a`. -/
noncomputable def coeffOf {K : Subfield ℂ} (a : List (List K)) (i j : ℕ) : K :=
  (a.getD i []).getD j 0

/-- The system coded by `p = (n, eqs)` has a solution `x ∈ ℂ^n`: for every equation `(a, b)`,
`∑_{i ≤ j} a_{ij} x_i x_j = b`. -/
def HasSolution (K : Subfield ℂ) (p : ℕ × List (List (List K) × K)) : Prop :=
  ∃ x : Fin p.1 → ℂ, ∀ e ∈ p.2,
    (∑ i : Fin p.1, ∑ j : Fin p.1,
      if i ≤ j then ((coeffOf e.1 i j : K) : ℂ) * (x i * x j) else 0) = ((e.2 : K) : ℂ)

theorem main :
    ∀ (K : Subfield ℂ) [Primcodable K],
      Computable₂ (fun a b : K => a + b) →
      Computable₂ (fun a b : K => a * b) →
      Computable (fun a : K => -a) →
      Computable (fun a : K => a⁻¹) →
      ComputablePred (HasSolution K) := by
  sorry

end OMA.S_mo_424684
