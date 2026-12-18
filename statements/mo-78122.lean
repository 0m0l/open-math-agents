import Mathlib

/-!
Problem: Let $p$ be a prime and $F = \overline{\mathbb{F}_p}$ be an algebraic closure of $\mathbb{F}_p$.
Is it possible to construct a family of finite groups $\{G_i\}_{i=1}^\infty$ and a family of
simple $F[G_i]$-modules $V_i$ of large dimension $\dim V_i \ge |G_i|^{0.01}$ such that
$H^1(G_i, V_i)$ is non-trivial?
Source: https://mathoverflow.net/questions/78122

Answer: Yes. For every prime $p$ and $F = \overline{\mathbb{F}_p}$, there exists a sequence of
finite groups $G_i$ with strictly increasing cardinality and simple $F[G_i]$-modules $V_i$
satisfying $\dim_F V_i \ge |G_i|^{0.01}$ and $H^1(G_i, V_i) \neq 0$.
-/

namespace OMA.S_mo_78122

open scoped MonoidAlgebra

/-- For every prime `p`, over `F = AlgebraicClosure (ZMod p)` there is an infinite family of
finite groups `G i` (of strictly increasing cardinality) and simple `F[G i]`-modules `V i`
with `|G i| ^ 0.01 ≤ dim_F (V i)` and nontrivial first group cohomology `H¹(G i, V i)`. -/
theorem main :
    ∀ {p : ℕ} [Fact p.Prime],
      let F := AlgebraicClosure (ZMod p)
      ∃ (G : ℕ → Type) (_ : ∀ i, Group (G i)) (_ : ∀ i, Fintype (G i))
        (V : ∀ i, Rep F (G i)),
        StrictMono (fun i => Fintype.card (G i)) ∧
        ∀ i,
          IsSimpleModule F[G i] (V i).ρ.asModule ∧
          ((Fintype.card (G i) : ℝ) ^ (0.01 : ℝ) ≤ (Module.finrank F (V i) : ℝ)) ∧
          Nontrivial (groupCohomology.H1 (V i)) := by
  sorry

end OMA.S_mo_78122
