import Mathlib

/-!
# MathOverflow 212678: Theta-difference and eta-product identity for $\mathbb{Z}[\sqrt[3]{2}]$

Source: https://mathoverflow.net/questions/212678
Credit: @yhay81

The answer (score 2) on MathOverflow 212678 writes the coefficients of the Artin $L$-function
$L(s, \rho) = \sum_{n > 0} a_n n^{-s}$ appearing in the Dedekind zeta factorization of
$\mathbb{Q}(\sqrt[3]{2})$ as
$$\sum_{n > 0} a_n q^n = \frac{1}{2}(\Theta_{1,0,27}(q) - \Theta_{4,2,7}(q)),$$
where $\Theta_{a,b,c}(q) = \sum_{(x,y) \in \mathbb{Z}^2} q^{ax^2 + bxy + cy^2}$.
The third comment on that answer states that this series equals the eta product
$$q \prod_{m = 1}^{\infty} (1 - q^{6m})(1 - q^{18m}).$$

Formalization notes:
* We formalize the exact $q$-series identity
  $$\frac{1}{2}(\Theta_{1,0,27}(q) - \Theta_{4,2,7}(q)) = q \prod_{m=1}^{\infty} (1 - q^{6m})(1 - q^{18m})$$
  for every $q \in \mathbb{C}$ with $\|q\| < 1$, using `tsum` over `ℤ × ℤ` and `tprod` over `ℕ`
  indexed by `m + 1`.
* Exponents in the theta sums are integer powers (`zpow`), which are everywhere nonnegative since
  $x^2 + 27y^2 \ge 0$ and $4(4x^2 + 2xy + 7y^2) = (4x + y)^2 + 27y^2 \ge 0$.
* Not formalized: the Dedekind zeta factorization $\zeta_K(s) = \zeta(s) L(s, \rho)$, the
  identification with $\eta(6\tau)\eta(18\tau)$, and the general automorphic/Hecke factorization
  discussion in the question.
-/

namespace OMA.S_mo_212678

theorem main :
    ∀ q : ℂ, ‖q‖ < 1 →
      ((∑' p : ℤ × ℤ, q ^ (p.1 ^ 2 + 27 * p.2 ^ 2)) -
        (∑' p : ℤ × ℤ, q ^ (4 * p.1 ^ 2 + 2 * p.1 * p.2 + 7 * p.2 ^ 2))) / 2 =
      q * ∏' m : ℕ, (1 - q ^ (6 * (m + 1))) * (1 - q ^ (18 * (m + 1))) := by
  sorry

end OMA.S_mo_212678
