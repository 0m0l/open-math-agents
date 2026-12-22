import Mathlib

/-!
# Subalgebras of $\mathfrak{sp}(2n)$ orthogonal to the centre of $\mathfrak{gl}(n)$

Source: https://mathoverflow.net/questions/337233

Consider the standard Lie algebra inclusion $\mathfrak{gl}(n) \subset \mathfrak{sp}(2n)$
over $\mathbb{C}$, sending $A \mapsto \mathrm{diag}(A, -A^T)$. Its centre $\mathfrak{c}$ is
spanned by $Z = \mathrm{diag}(I_n, -I_n)$. Since the Killing form on $\mathfrak{sp}(2n)$ is a
nonzero scalar multiple of the trace form $(X, Y) \mapsto \mathrm{tr}(XY)$, the orthogonal
complement $\mathfrak{c}^\perp$ consists of those $X \in \mathfrak{sp}(2n)$ with
$\mathrm{tr}(ZX) = 0$.

The source asks whether there exist Lie subalgebras of $\mathfrak{c}^\perp$ for which the
induced $2n$-dimensional representation on $\mathbb{C}^{2n}$ is simple (irreducible). We state
the affirmative answer as `main`.
-/

namespace OMA.S_mo_337233

local instance instMatLieRing (n : ℕ) :
    LieRing (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :=
  LieRing.ofAssociativeRing

/-- The canonical generator `diag(I_n, -I_n)` of the centre of `gl(n)` inside `sp(2n)`. -/
def centerGen (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-1 : Matrix (Fin n) (Fin n) ℂ)

/-- The induced `2n`-dimensional representation of a matrix Lie subalgebra `L` on `ℂ^{2n}`
is irreducible: its only `L`-invariant subspaces are `⊥` and `⊤`. -/
def IsIrreducibleAction {n : ℕ}
    (L : LieSubalgebra ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) : Prop :=
  ∀ W : Submodule ℂ (Fin n ⊕ Fin n → ℂ),
    (∀ X ∈ L, ∀ v ∈ W, Matrix.mulVec X v ∈ W) → W = ⊥ ∨ W = ⊤

/-- There exists `n > 0` and a Lie subalgebra `L ⊆ c^⊥ ⊆ sp(2n, ℂ)` whose induced
`2n`-dimensional representation is simple. -/
theorem main :
    ∃ (n : ℕ) (L : LieSubalgebra ℂ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)),
      0 < n ∧
      L ≤ LieAlgebra.Symplectic.sp (Fin n) ℂ ∧
      (∀ X ∈ L, Matrix.trace (centerGen n * X) = 0) ∧
      IsIrreducibleAction L := by
  sorry

end OMA.S_mo_337233
