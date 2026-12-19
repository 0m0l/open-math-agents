import Mathlib

/-!
# Image of non-Archimedean affinoid annuli under polynomials

Source: https://mathoverflow.net/questions/270821 (user, 2017-05-27; CC BY-SA).

Let $K$ be an algebraically closed complete non-Archimedean valued field, $a \in K$, $r \ge 0$, and
$\phi \in K[T]$ a polynomial. Choosing suitable finite centers $\{a_i\} \subseteq D(a, r)$, there
exist $b \in K$, $R \ge 0$, and finite centers $\{b_j\} \subseteq D(b, R)$ such that
$$\phi\!\left(D(a, r) \setminus \bigcup_i D(a_i, r)^-\right) = D(b, R) \setminus \bigcup_j D(b_j, R)^-,$$
where $D(x, \rho)$ and $D(x, \rho)^-$ denote the closed and open balls of radius $\rho$ centered
at $x$.

Here we formalize the full Baker-Rumely (Proposition 2.18) polynomial statement: for $b = \phi(a)$
and the Gauss radius $R \ge 0$, $\phi(D(a, r)) = D(b, R)$, and for every finite family
$B \subseteq D(b, R)$ there exists a finite family $A \subseteq D(a, r)$ (nonempty whenever
$\deg \phi > 0$ and $B$ is nonempty) whose preimage relation yields
$\phi(D(a, r) \setminus \bigcup_{a' \in A} D(a', r)^-) = D(b, R) \setminus \bigcup_{b' \in B} D(b', R)^-$.
-/

namespace OMA.S_mo_270821

universe u

theorem main :
    ∀ {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
      [CompleteSpace K] (a : K) {r : ℝ} (_hr : 0 ≤ r) (φ : Polynomial K),
      ∃ (b : K) (R : ℝ), 0 ≤ R ∧
        φ.eval '' Metric.closedBall a r = Metric.closedBall b R ∧
        ∀ (B : Finset K), (↑B : Set K) ⊆ Metric.closedBall b R →
          ∃ (A : Finset K), (↑A : Set K) ⊆ Metric.closedBall a r ∧
            (0 < φ.natDegree → B.Nonempty → A.Nonempty) ∧
            φ.eval '' (Metric.closedBall a r \ ⋃ a' ∈ A, Metric.ball a' r) =
              Metric.closedBall b R \ ⋃ b' ∈ B, Metric.ball b' R := by
  sorry

end OMA.S_mo_270821
