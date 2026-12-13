import Mathlib

/-!
# Existence of sparse LU decomposition of sparse matrix

Source: https://mathoverflow.net/questions/373167
Credit: @bufoproover

Let `A` be an `N`-by-`N` matrix over a field, with at most `d` nonzero entries
in each row and each column, where the natural-number cap `d` is fixed
independently of `N`. How sparse can the factors in `A = P L U Q` be when
the permutation matrices `P` and `Q` are chosen independently? The source
asks for sparse or even logarithmically sparse factors, but also asks the
weaker question of how many nonzero entries the two factors need in total,
allowing individual rows to be dense.

The statement gives the sharp worst-case order for that total-count
question. For every fixed cap there is a quadratic upper bound, uniform
over fields and input matrices. For some fixed cap and field, in every
sufficiently large dimension there is an input for which every such
factorization has total count at least a positive constant times `N²`.

Rows and columns are indexed by `Fin N` in its usual order, with `N`
positive. The input need not be invertible. The factors are square, `L`
is lower triangular, and `U` is upper triangular, with no diagonal
normalization required. The cost counts actual nonzero entries of `L`
and `U`, including diagonal entries, and does not count entries of `P`
or `Q`. The optimum is taken over all such exact factorizations.
-/

namespace OMA.S_mo_373167

def DegreeLE {K : Type*} [Field K] {N : ℕ} (d : ℕ)
    (A : Matrix (Fin N) (Fin N) K) : Prop :=
  (∀ i : Fin N, (Function.support (A i)).ncard ≤ d) ∧
  (∀ j : Fin N, (Function.support (fun i : Fin N => A i j)).ncard ≤ d)

noncomputable def nnz {K : Type*} [Field K] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) K) : ℕ :=
  (Function.support (fun ij : Fin N × Fin N => A ij.1 ij.2)).ncard

def IsPLUQ {K : Type*} [Field K] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) K) (p q : Equiv.Perm (Fin N))
    (L U : Matrix (Fin N) (Fin N) K) : Prop :=
  L.IsLowerTriangular ∧ U.IsUpperTriangular ∧
    A = Equiv.Perm.permMatrix K p * L * U * Equiv.Perm.permMatrix K q

theorem main :
    (∀ d : ℕ, ∃ C : ℕ, 0 < C ∧
      ∀ (K : Type*) [Field K] (N : ℕ), 0 < N →
        ∀ A : Matrix (Fin N) (Fin N) K, DegreeLE d A →
          ∃ (p q : Equiv.Perm (Fin N)) (L U : Matrix (Fin N) (Fin N) K),
            IsPLUQ A p q L U ∧ nnz L + nnz U ≤ C * N ^ 2) ∧
    (∃ (d D N₀ : ℕ) (K : Type) (hK : Field K),
      letI : Field K := hK
      0 < D ∧ 0 < N₀ ∧
        ∀ N : ℕ, N₀ ≤ N →
          ∃ A : Matrix (Fin N) (Fin N) K, DegreeLE d A ∧
            ∀ (p q : Equiv.Perm (Fin N)) (L U : Matrix (Fin N) (Fin N) K),
              IsPLUQ A p q L U → N ^ 2 ≤ D * (nnz L + nnz U)) := by
  sorry

end OMA.S_mo_373167
