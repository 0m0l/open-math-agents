import Mathlib

/-!
# Tangent sections and the real derivative identity in Polygons and gravitons

Source: https://mathoverflow.net/questions/241744

The construction and real-locus constraint are also described on pp. 24–27 of
https://diposit.ub.edu/server/api/core/bitstreams/fc1d2aab-bde1-411c-9cc7-03c6a51fd176/content.

In the polynomial chart of Hitchin's construction, put
`z(u) = a*u² + 2*b*u + c` and `f = x*y - ∏ᵢ (z - pᵢ)`.
Here the fixed `pᵢ` have degree at most two. A section of the hypersurface
has `f = 0`. Use the coordinate chart where `x` and `y` have degree `k`
and are coprime. This includes the case where the quadratics `z - pᵢ`
have simple, pairwise disjoint root sets.

The tangent tuple `(a', b', c', A')` determines a unique kernel section
`(x', y', z')` in the polynomial model of `Hᵏ ⊕ Hᵏ ⊕ H²`.
Its quadratic component is `a'*u² + 2*b'*u + c'`, and the coefficient
of `uᵏ` in `x'` is `A'`, the variation in the leading coefficient of `x`.
The kernel equation is
`y*x' + x*y' = ∑ᵢ z' * ∏ⱼ₍ⱼ≠ᵢ₎ (z - pⱼ)`.
These are the ambient components of a section of the normal bundle along
the smooth section. An identification of that bundle with `H ⊕ H` gives
another representation of the same section when such a splitting is given.

On the real locus, `c = -conj a`, `b` is real, and the fixed centers
have coordinates `(aᵢ, bᵢ, -conj aᵢ)`. On the chart `a ≠ aᵢ`, set
`Δᵢ = √((b-bᵢ)² + |a-aᵢ|²)`, `αᵢ = (Δᵢ - (b-bᵢ))/(a-aᵢ)`,
`γ = ∑ᵢ 1/Δᵢ`, and `δ = ∑ᵢ αᵢ/Δᵢ`.
Along a differentiable real-parameter path with
`|A|² = ∏ᵢ ((b-bᵢ) + Δᵢ)` near the point of differentiation,
`Re(2*A'/A) = ∑ᵢ (b' + Δᵢ')/((b-bᵢ) + Δᵢ) = γ*b' + Re(δ*a')`.
-/

namespace OMA.S_mo_241744

open scoped BigOperators
open Polynomial

noncomputable def quadratic (a b c : ℂ) : Polynomial ℂ :=
  C a * X ^ 2 + C (2 * b) * X + C c

/-- The derivative in the `z` direction of the product in the section equation. -/
noncomputable def productVariation {k : ℕ} (p : Fin k → Polynomial ℂ)
    (z dz : Polynomial ℂ) : Polynomial ℂ :=
  ∑ i : Fin k, ∏ j : Fin k, if j = i then dz else z - p j

noncomputable def delta (a a₀ : ℂ) (b b₀ : ℝ) : ℝ :=
  Real.sqrt ((b - b₀) ^ 2 + Complex.normSq (a - a₀))

noncomputable def gamma {k : ℕ} (a₀ : Fin k → ℂ) (b₀ : Fin k → ℝ)
    (a : ℂ) (b : ℝ) : ℝ :=
  ∑ i : Fin k, 1 / delta a (a₀ i) b (b₀ i)

noncomputable def deltaCoefficient {k : ℕ} (a₀ : Fin k → ℂ) (b₀ : Fin k → ℝ)
    (a : ℂ) (b : ℝ) : ℂ :=
  ∑ i : Fin k, (↑((delta a (a₀ i) b (b₀ i) - (b - b₀ i)) /
    delta a (a₀ i) b (b₀ i)) : ℂ) / (a - a₀ i)

theorem main :
    (∀ (k : ℕ) (hk : 0 < k) (p : Fin k → Polynomial ℂ)
      (a b c : ℂ) (x y : Polynomial ℂ),
      (∀ i, (p i).natDegree ≤ 2) →
      x.natDegree = k → y.natDegree = k → IsCoprime x y →
      x * y = ∏ i : Fin k, (quadratic a b c - p i) →
      ∀ da db dc dA : ℂ,
        ∃! dxy : Polynomial ℂ × Polynomial ℂ,
          dxy.1.natDegree ≤ k ∧ dxy.2.natDegree ≤ k ∧
          dxy.1.coeff k = dA ∧
          y * dxy.1 + x * dxy.2 =
            productVariation p (quadratic a b c) (quadratic da db dc)) ∧
    (∀ (k : ℕ) (a₀ : Fin k → ℂ) (b₀ : Fin k → ℝ)
      (a A : ℝ → ℂ) (b : ℝ → ℝ) (t : ℝ) (da dA : ℂ) (db : ℝ),
      HasDerivAt a da t → HasDerivAt A dA t → HasDerivAt b db t →
      (∀ i, a t ≠ a₀ i) →
      (∀ᶠ s in nhds t, Complex.normSq (A s) =
        ∏ i : Fin k, (b s - b₀ i + delta (a s) (a₀ i) (b s) (b₀ i))) →
      let sum := ∑ i : Fin k,
        (db + deriv (fun s => delta (a s) (a₀ i) (b s) (b₀ i)) t) /
          (b t - b₀ i + delta (a t) (a₀ i) (b t) (b₀ i))
      (2 * dA / A t).re = sum ∧
        sum = gamma a₀ b₀ (a t) (b t) * db + (deltaCoefficient a₀ b₀ (a t) (b t) * da).re) := by
  sorry

end OMA.S_mo_241744
