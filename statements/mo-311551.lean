import Mathlib

/-!
# Space of change of basis matrices between two similar matrices
Source: https://mathoverflow.net/questions/311551

The last question asks whether the proposed family of trace invariants is
sufficient to establish graph isomorphism. It is not sufficient. The point
and line graphs of the symplectic generalized quadrangle over the field of
order three are nonisomorphic strongly regular graphs, yet agree on all the
proposed invariants. The ordinary adjacency power traces agree as well.
This addresses the stated family of tests and leaves other possible families
outside the result. The MathOverflow post has no answer. The two graphs are
the standard dual pair of generalized quadrangles of order (3,3).
-/

namespace OMA.S_mo_311551

open Matrix

/-- The ordered five factors in the question, before substituting powers. -/
def pattern {V : Type*} [Fintype V] (X : Fin 5 → Matrix V V ℝ) : Matrix V V ℝ :=
  fun a b => ∑ i, ∑ j, X 0 a i * X 1 a j * X 2 i j * X 3 i b * X 4 j b

/-- The three adjacency classes of a strongly regular graph with parameters (40,12,2,4). -/
def IsAdjacency (A : Matrix (Fin 40) (Fin 40) ℝ) : Prop :=
  Aᵀ = A ∧ (∀ i, A i i = 0) ∧ (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    (∀ i, ∑ j, A i j = 12) ∧
    A * A = (8 : ℝ) • (1 : Matrix (Fin 40) (Fin 40) ℝ) - (2 : ℝ) • A + (4 : ℝ) • of (fun _ _ => 1)

theorem main : ∃ A B : Matrix (Fin 40) (Fin 40) ℝ,
    IsAdjacency A ∧ IsAdjacency B ∧
    (∀ k : ℕ, trace (A ^ k) = trace (B ^ k)) ∧
    (∀ (l : Fin 5 → ℕ) (k : ℕ),
      trace (pattern (fun i => A ^ l i) ^ k) = trace (pattern (fun i => B ^ l i) ^ k)) ∧
    ¬ ∃ σ : Equiv.Perm (Fin 40), ∀ i j, A (σ i) (σ j) = B i j := by
  sorry

end OMA.S_mo_311551
