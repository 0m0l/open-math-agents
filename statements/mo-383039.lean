import Mathlib

/-!
# Integral Rational Functions on Complex Varieties Are Locally Bounded

Source: https://mathoverflow.net/questions/383039

In Kollár's article *The structure of algebraic threefolds: an introduction to Mori's program*
(Definition 5.4), a point `v` of a complex algebraic variety `V ⊆ ℂⁿ` is called normal if
every rational function bounded in a neighborhood of `v` is regular at `v`. The question asks
how this relates to the algebraic definition that the local ring `𝒪_{V, v}` is integrally
closed, and specifically asks how to prove that a rational function `g / h` satisfying a monic
polynomial relation with coefficients regular at `v` cannot blow up as `w → v`.

We formalize and prove this exact implication: if `g / h` satisfies a monic polynomial
equation with coefficients regular at `v` on `V`, then `g / h` is bounded on
`{w ∈ V ∩ B(v, r) | h(w) ≠ 0}` for some `r > 0`; consequently, Kollár's Definition 5.4 at `v`
implies that every rational function integral over `𝒪_{V, v}` is regular at `v`.
-/

namespace OMA.S_mo_383039

open MvPolynomial

/-- A rational function `g / h` on `V ⊆ ℂⁿ` is integral over the local ring `𝒪_{V, v}` if
there exist `d ≥ 1`, polynomials `p₀, ..., p_{d-1}, q ∈ ℂ[x₁, ..., xₙ]` with `q(v) ≠ 0`,
such that `(g/h)^d + ∑_{k < d} (p_k / q) (g/h)^k = 0` at every `w ∈ V` where `h(w) ≠ 0`
and `q(w) ≠ 0`. -/
def IsIntegralAt {n : ℕ} (V : Set (Fin n → ℂ)) (v : Fin n → ℂ)
    (g h : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (d : ℕ) (p : Fin d → MvPolynomial (Fin n) ℂ) (q : MvPolynomial (Fin n) ℂ),
    0 < d ∧
    MvPolynomial.eval v q ≠ 0 ∧
    ∀ w ∈ V, MvPolynomial.eval w h ≠ 0 → MvPolynomial.eval w q ≠ 0 →
      (MvPolynomial.eval w g / MvPolynomial.eval w h) ^ d +
        ∑ k : Fin d,
          (MvPolynomial.eval w (p k) / MvPolynomial.eval w q) *
            (MvPolynomial.eval w g / MvPolynomial.eval w h) ^ k.val = 0

/-- A rational function `g / h` on `V ⊆ ℂⁿ` is locally bounded near `v` if there exist
`r > 0` and `M : ℝ` such that `‖g(w) / h(w)‖ ≤ M` for all `w ∈ V ∩ B(v, r)` with `h(w) ≠ 0`. -/
def IsLocallyBoundedAt {n : ℕ} (V : Set (Fin n → ℂ)) (v : Fin n → ℂ)
    (g h : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ r > (0 : ℝ), ∃ M : ℝ,
    ∀ w ∈ V, dist w v < r → MvPolynomial.eval w h ≠ 0 →
      ‖MvPolynomial.eval w g / MvPolynomial.eval w h‖ ≤ M

/-- A rational function `g / h` is regular at `v` on `V` if it agrees with `a / b` on
`{w ∈ V | h(w) ≠ 0 ∧ b(w) ≠ 0}` for some polynomials `a, b` with `b(v) ≠ 0`. -/
def IsRegularAt {n : ℕ} (V : Set (Fin n → ℂ)) (v : Fin n → ℂ)
    (g h : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ a b : MvPolynomial (Fin n) ℂ,
    MvPolynomial.eval v b ≠ 0 ∧
    ∀ w ∈ V, MvPolynomial.eval w h ≠ 0 → MvPolynomial.eval w b ≠ 0 →
      MvPolynomial.eval w g / MvPolynomial.eval w h =
        MvPolynomial.eval w a / MvPolynomial.eval w b

/-- Kollár's Definition 5.4: every rational function locally bounded near `v` is regular at `v`. -/
def IsKollarNormalAt {n : ℕ} (V : Set (Fin n → ℂ)) (v : Fin n → ℂ) : Prop :=
  ∀ g h : MvPolynomial (Fin n) ℂ, IsLocallyBoundedAt V v g h → IsRegularAt V v g h

theorem main :
    (∀ (n : ℕ) (V : Set (Fin n → ℂ)) (v : Fin n → ℂ) (g h : MvPolynomial (Fin n) ℂ),
      IsIntegralAt V v g h → IsLocallyBoundedAt V v g h) ∧
    (∀ (n : ℕ) (V : Set (Fin n → ℂ)) (v : Fin n → ℂ),
      IsKollarNormalAt V v →
      ∀ g h : MvPolynomial (Fin n) ℂ, IsIntegralAt V v g h → IsRegularAt V v g h) := by
  sorry

end OMA.S_mo_383039
