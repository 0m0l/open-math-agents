import Mathlib

/-!
# The Weyl weight as a Vandermonde determinant, and class functions

Source: https://mathoverflow.net/questions/220421
Credit: @vince-gonzalez

The post recalls the Weyl integral formula for $U(n)$: for a class function $f$ on $U(n)$ with $T$
the diagonal torus, $\int_{U(n)} f \, dU = \frac{1}{n!} \int_T f(z_1,\dots,z_n)
\left\lvert \prod_{i<j} (z_i - z_j) \right\rvert^2 dT$, and asks for a proof that avoids the usual
Jacobian computation.

Formalized here are the three algebraic ingredients the formula is built from. First, the weight
$\prod_{i<j} (z_j - z_i)$ appearing in the integrand is exactly the determinant of the Vandermonde
matrix of the eigenvalues. Second, that weight is non-zero precisely on the regular elements, in the
direction the formula uses: distinct eigenvalues give a non-vanishing weight. Third, the defining
property of a class function, invariance under conjugation, is equivalent to the trace-like identity
$f(gh) = f(hg)$, which is what makes the integrand descend to conjugacy classes.

NOT captured: the integral identity itself, the Haar measures on $U(n)$ and on $T$, the factor
$1/n!$, and the question the post actually asks, which is for a calculation-free derivation.
-/

namespace OMA.S_mo_220421

theorem main :
    (∀ (n : ℕ) (z : Fin n → ℂ),
        (Matrix.vandermonde z).det = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i)) ∧
      (∀ (n : ℕ) (z : Fin n → ℂ), Function.Injective z → (Matrix.vandermonde z).det ≠ 0) ∧
      (∀ (G : Type) [Group G] (f : G → ℂ),
        (∀ g h : G, f (g * h * g⁻¹) = f h) → ∀ g h : G, f (g * h) = f (h * g)) := by
  sorry

end OMA.S_mo_220421
