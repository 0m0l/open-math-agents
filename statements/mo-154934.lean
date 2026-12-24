import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Frobenius Rank of the 3-Sphere (MathOverflow 154934)

Formalization of MathOverflow 154934 (*Frobenius rank of a manifold*):
https://mathoverflow.net/questions/154934/frobenius-rank-of-a-manifold

For a smooth $n$-manifold $M$, the *Frobenius rank* of $M$ is the maximum integer $k < n$
such that there exist $k$ globally defined smooth vector fields $X_1, \dots, X_k$ on $M$
that are pointwise linearly independent and form an involutive distribution:
$[X_i, X_j](p) \in \mathrm{Span}_{\mathbb{R}}\{X_1(p), \dots, X_k(p)\}$ for all $p \in M$
and all $i, j \in \{1, \dots, k\}$.

Representing $S^n$ as the unit sphere $\{p \in \mathbb{R}^{n+1} : \sum_r p_r^2 = 1\}$ and
smooth tangent vector fields on $S^n$ by smooth maps $X_i : \mathbb{R}^{n+1} \to \mathbb{R}^{n+1}$
orthogonal to $p$ at every $p \in S^n$, the intrinsic Lie bracket coincides with the ambient
Euclidean bracket $[X_i, X_j](p) = D X_j(p)(X_i(p)) - D X_i(p)(X_j(p))$.
We state that the Frobenius rank of $S^3$ is $2$.
-/

namespace OMA.S_mo_154934

/-- The $n$-sphere $S^n \subset \mathbb{R}^{n+1}$ admits a $k$-dimensional global smooth
involutive frame if there exist $k$ smooth vector fields $X_1, \dots, X_k$ on $\mathbb{R}^{n+1}$
that are tangent to $S^n$, linearly independent at every point of $S^n$, and closed under the
Lie bracket at every point of $S^n$. -/
def HasInvolutiveFrame (n k : ℕ) : Prop :=
  ∃ X : Fin k → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (X i)) ∧
    (∀ i (p : Fin (n + 1) → ℝ), (∑ r : Fin (n + 1), p r ^ 2) = 1 →
      (∑ r : Fin (n + 1), X i p r * p r) = 0) ∧
    (∀ p : Fin (n + 1) → ℝ, (∑ r : Fin (n + 1), p r ^ 2) = 1 →
      LinearIndependent ℝ (fun i : Fin k => X i p)) ∧
    (∀ i j (p : Fin (n + 1) → ℝ), (∑ r : Fin (n + 1), p r ^ 2) = 1 →
      (fderiv ℝ (X j) p (X i p) - fderiv ℝ (X i) p (X j p)) ∈
        Submodule.span ℝ (Set.range fun l : Fin k => X l p))

/-- Main theorem for MathOverflow 154934: the Frobenius rank of $S^3$ is $2$. -/
theorem main :
    IsGreatest {k : ℕ | k < 3 ∧ HasInvolutiveFrame 3 k} 2 := by
  sorry

end OMA.S_mo_154934
