import Mathlib

/-!
# Ramanujan Digraphs? (Alon-Boppana Lower Bound)

Source: https://mathoverflow.net/questions/126440
Credit: @kent234535

For a $d$-regular directed graph $G = (V, E)$ with adjacency matrix $A$, define
$$ \lambda(G) = \max_{x \in \mathbb{R}^V : \langle x, 1 \rangle = 0} \frac{\|Ax\|}{\|x\|}, $$
and let $\mathcal{D}_d^n$ be the class of $d$-regular digraphs with at least $n$ vertices,
and $\Lambda(d) = \lim_{n \to \infty} \inf_{G \in \mathcal{D}_d^n} \lambda(G)$. The post notes
the trivial lower bound $\Lambda(d) \ge \sqrt{d}$ and Ramanujan upper bound
$\Lambda(d) \le 2\sqrt{d-1}$ (for certain $d$), and asks if these bounds can be improved.

Formalization notes:
* We prove that for every $d \ge 2$, the lower bound improves strictly from $\sqrt{d}$
  to the Alon-Boppana bound $\Lambda(d) \ge 2\sqrt{d-1}$, i.e., for every $\varepsilon > 0$
  there exists $N$ such that every finite $d$-regular digraph on $m \ge N$ vertices
  satisfies $\lambda(G) \ge 2\sqrt{d-1} - \varepsilon$.
* A $d$-regular digraph on `Fin m` is given by `E : Fin m → Fin m → Bool` whose row sums
  (outdegrees) and column sums (indegrees) are all equal to `d`.
* The second singular value $\lambda(G)$ is formalized as the supremum `spectralLambda E`
  of $\|Ax\|_2 / \|x\|_2$ over nonzero $x : \mathrm{Fin}\, m \to \mathbb{R}$ orthogonal to $1$.
-/

namespace OMA.S_mo_126440

noncomputable def rayleighQuotient {m : ℕ} (E : Fin m → Fin m → Bool) (x : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2) /
    Real.sqrt (∑ v : Fin m, x v ^ 2)

noncomputable def spectralLambda {m : ℕ} (E : Fin m → Fin m → Bool) : ℝ :=
  sSup { r : ℝ | ∃ x : Fin m → ℝ, (∑ v : Fin m, x v = 0) ∧ x ≠ 0 ∧ r = rayleighQuotient E x }

theorem main :
    ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ (m : ℕ), N ≤ m →
        ∀ (E : Fin m → Fin m → Bool),
          (∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d) →
          (∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d) →
          2 * Real.sqrt ((d : ℝ) - 1) - ε ≤ spectralLambda E := by
  sorry

end OMA.S_mo_126440
