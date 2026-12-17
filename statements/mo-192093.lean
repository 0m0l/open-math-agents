import Mathlib

/-!
# Cesàro means of products of converging stochastic matrices

Source: https://mathoverflow.net/questions/192093 (asked by Eilon)
Credit: formalized by @fabiengrilleau

Let `(M_n)` be transition matrices (nonnegative entries, rows summing to `1`) on a finite set of
states, converging entrywise to a transition matrix `M`. The question asks under which conditions
on `(M_n)` the Cesàro mean `lim_N (1/N) ∑_{n=1}^N M_1 M_2 ⋯ M_n` exists. The asker notes that it
exists if `∑ ‖M_n - M‖ < ∞`, or if `M` has only one stable set, and adds:

  I am interested in the case where `M` is general.

When the page was read on 2026-11-30 UTC there was no answer and no comment.

This statement is a partial answer: it shows that convergence of `M_n` alone is not enough, and it
does not formalize any sufficient condition. With two states there are transition matrices `M_n`
converging to the identity matrix (which has two stable sets) such that the Cesàro means of the
products have no limit. The construction is this submission's own; I did not search the
literature on inhomogeneous Markov chains for an earlier example. In this construction
`∑ ‖M_n - I‖ = ∞`, as it must be by the asker's first remark.

Formalization. The states are `Fin 2`, matrices are `Matrix (Fin 2) (Fin 2) ℝ`, and entrywise
convergence is convergence in Mathlib's topology on matrices (the product topology). The question
indexes the matrices from `1`; `M 0` is not used by `prodUpTo` and `cesaro`, but it is also
required to be a transition matrix.
-/

namespace OMA.S_mo_192093

open Filter Topology

/-- A transition matrix: nonnegative entries, and every row sums to `1`. -/
def IsTransition {S : Type} [Fintype S] (A : Matrix S S ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1

/-- The product `M 1 * M 2 * ⋯ * M n` (the identity matrix when `n = 0`). -/
def prodUpTo {S : Type} [Fintype S] [DecidableEq S] (M : ℕ → Matrix S S ℝ) (n : ℕ) :
    Matrix S S ℝ :=
  ((List.range n).map fun i => M (i + 1)).prod

/-- The Cesàro mean `(1 / N) ∑_{n = 1}^{N} M 1 * ⋯ * M n`. -/
noncomputable def cesaro {S : Type} [Fintype S] [DecidableEq S] (M : ℕ → Matrix S S ℝ)
    (N : ℕ) : Matrix S S ℝ :=
  (N : ℝ)⁻¹ • ∑ n ∈ Finset.Icc 1 N, prodUpTo M n

theorem main :
    ∃ M : ℕ → Matrix (Fin 2) (Fin 2) ℝ, (∀ n, IsTransition (M n)) ∧
      Tendsto M atTop (𝓝 1) ∧ ¬ ∃ L, Tendsto (cesaro M) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_192093
