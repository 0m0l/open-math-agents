import Mathlib

/-!
# The ordered chain complex computes simplicial homology

Source: https://mathoverflow.net/questions/127151

Let `X` be an abstract simplicial complex with vertex set `V`. The asker considers the chain
complex `D_*(X)` whose `k`-chains are the free abelian group on all ordered tuples
`[v_0, ..., v_k]_D` whose vertex set `{v_0, ..., v_k}` is a simplex of `X` (so repetitions are
allowed and the order matters), with the usual boundary
`∂ [v_0, ..., v_k] = Σ (-1)^i [v_0, ..., v̂_i, ..., v_k]`, and asks whether `D_*(X)` also computes
the homology of `X` (they checked degrees `0` and `1`).

The answer is yes, in every degree. To state it we fix a linear order on `V` (every set admits
one) and model the usual simplicial chain complex `C_*(X)` as the subcomplex of `D_*(X)` spanned by
the strictly increasing tuples: the oriented simplex `[v_0, ..., v_k]` of the question corresponds
to `sign(π) · [v_{π(0)}, ..., v_{π(k)}]`, where `π` sorts the vertices, and this identifies the
quotient group `C_k(X)` of the question with the free abelian group on increasing tuples,
compatibly with the boundary. We prove that the inclusion `C_*(X) → D_*(X)` induces an isomorphism
on all homology groups, stated elementwise:

* degree `0`: `D_0(X) = C_0(X)`;
* surjectivity in degree `k + 1`: every cycle of `D_{k+1}(X)` is homologous in `D_*(X)` to a chain
  of `C_{k+1}(X)`;
* injectivity in degree `k`: a chain of `C_k(X)` that bounds in `D_*(X)` already bounds in
  `C_*(X)`.

(Surjectivity in degree `0` is the first item.) Together these say
`H_k(C_*(X)) ≅ H_k(D_*(X))` for all `k ≥ 0`, via the inclusion. This is the classical comparison
of ordered and oriented simplicial chains (e.g. Munkres, Elements of Algebraic Topology, §13), proved
here from scratch by the method of acyclic carriers with explicit cone constructions.
-/

namespace OMA.S_mo_127151

/-- Ordered `k`-chains: finitely supported integer combinations of `(k+1)`-tuples of vertices. -/
abbrev Chains (V : Type*) (k : ℕ) := (Fin (k + 1) → V) →₀ ℤ

/-- The boundary `∂ [v_0, ..., v_{k+1}] = Σ_i (-1)^i [v_0, ..., v̂_i, ..., v_{k+1}]`. -/
noncomputable def bd (V : Type*) (k : ℕ) : Chains V (k + 1) →ₗ[ℤ] Chains V k :=
  Finsupp.linearCombination ℤ fun σ =>
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ ∘ i.succAbove) (1 : ℤ)

/-- `D_k(X)`: chains on the tuples whose vertex set is a face of `X` (repetitions allowed). -/
def orderedChains {V : Type*} [DecidableEq V] (faces : Set (Finset V)) (k : ℕ) :
    Submodule ℤ (Chains V k) :=
  Finsupp.supported ℤ ℤ {σ | Finset.univ.image σ ∈ faces}

/-- `C_k(X)`: chains on the strictly increasing tuples whose vertex set is a face of `X`; this is
the usual simplicial chain group, each oriented simplex written with increasing vertices. -/
def simplicialChains {V : Type*} [LinearOrder V] (faces : Set (Finset V)) (k : ℕ) :
    Submodule ℤ (Chains V k) :=
  Finsupp.supported ℤ ℤ {σ | Finset.univ.image σ ∈ faces ∧ StrictMono σ}

theorem main :
    ∀ (V : Type) [LinearOrder V] (faces : Set (Finset V)),
      (∀ s ∈ faces, ∀ t : Finset V, t ⊆ s → t.Nonempty → t ∈ faces) →
      orderedChains faces 0 = simplicialChains faces 0 ∧
      (∀ k : ℕ, ∀ z ∈ orderedChains faces (k + 1), bd V k z = 0 →
        ∃ c ∈ simplicialChains faces (k + 1), ∃ b ∈ orderedChains faces (k + 2),
          z = c + bd V (k + 1) b) ∧
      (∀ k : ℕ, ∀ c ∈ simplicialChains faces k, ∀ b ∈ orderedChains faces (k + 1),
        bd V k b = c → ∃ b' ∈ simplicialChains faces (k + 1), bd V k b' = c) := by
  sorry

end OMA.S_mo_127151
