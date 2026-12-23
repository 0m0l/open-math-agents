import Mathlib.Topology.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_mo_180771

/--
In MathOverflow question 180771 ("Nice minimal embeddings of large finite groups into
compact Riemannian manifolds"), the asker seeks minimal orthogonal / isometric embeddings
of large finite groups (especially the symmetric group $S_N$) with free orbits, and asks
in the comments why a finite group acting on a manifold with nowhere-dense fixed-point loci
always admits a free orbit.

We formalize both results:
1. (Existence of a free orbit): For any nonempty topological space $X$ and any finite group
   $G$ acting on $X$ such that for every $g \ne 1$, the fixed-point set $\{x \in X : g \cdot x = x\}$
   is closed with empty interior, there exists $x \in X$ whose $G$-orbit map
   $g \mapsto g \cdot x$ is injective (a free $G$-orbit).
2. (Explicit faithful orthogonal representation of $S_N$ on the $(N-1)$-dimensional
   zero-sum hyperplane $H = \{x \in \mathbb{R}^N : \sum_i x_i = 0\}$ with a free orbit):
   Coordinate permutation $(\sigma \cdot x)_i = x_{\sigma^{-1}(i)}$ preserves both $H$ and
   the Euclidean inner product, and the centered vector $x_0(i) = i - \frac{N-1}{2}$ lies in
   $H$ and has a free $S_N$-orbit.

Credit: @yhay81
-/
theorem main :
    (∀ {X G : Type*} [TopologicalSpace X] [Nonempty X] [Group G] [Fintype G] [MulAction G X],
      (∀ g : G, g ≠ 1 → IsClosed {x : X | g • x = x} ∧ interior {x : X | g • x = x} = ∅) →
      ∃ x : X, Function.Injective (fun g : G => g • x)) ∧
    (∀ N : ℕ,
      (∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ),
        (∑ i : Fin N, x (σ⁻¹ i)) = ∑ i : Fin N, x i) ∧
      (∀ (σ : Equiv.Perm (Fin N)) (x y : Fin N → ℝ),
        (∑ i : Fin N, x (σ⁻¹ i) * y (σ⁻¹ i)) = ∑ i : Fin N, x i * y i) ∧
      (let x₀ : Fin N → ℝ := fun i => (i.1 : ℝ) - ((N : ℝ) - 1) / 2
       (∑ i : Fin N, x₀ i = 0) ∧
       Function.Injective (fun σ : Equiv.Perm (Fin N) => fun i : Fin N => x₀ (σ⁻¹ i)))) := by
  sorry

end OMA.S_mo_180771
