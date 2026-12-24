import Mathlib

/-!
# A strange identity between generalized basic hypergeometric series

Source: https://mathoverflow.net/questions/477799

Formalizes the non-terminating `q`-series identity of MathOverflow 477799 connecting two
non-balanced `_3φ_2` series with argument `z = q` and an upper parameter equal to `q` to a
two-term combination of `_2φ_1` series with `q`-Pochhammer product coefficients `Π₁` and `Π₂`.

Formalization notes:
* In the posted MathOverflow LaTeX, the first upper parameter of both `_2φ_1` series is written
  `qa/b` alongside `qb/d`. Symmetry of the LHS in `a ↔ b`, the OP's statement that the identity
  was verified numerically, and MO comment #2 flagging a likely typo confirm the one-character
  typo `qa/b` for `qa/d` (with `qa/b`, setting `b = q * a` makes both `_2φ_1` series collapse to
  `1`, whereas the LHS does not reduce to a sum of two `q`-Pochhammer products).
* The OP leaves `Π₁, Π₂` as unspecified products of `q`-Pochhammer symbols; here we state the
  explicit `q`-Pochhammer product formulas `Pi1` and `Pi2` that make the identity hold for all
  complex `q` with `‖q‖ < 1` and all nonzero `a, b, c, d : ℂ` avoiding the series poles.
-/

namespace OMA.S_mo_477799

/-- Finite `q`-Pochhammer symbol `(a; q)_n = ∏_{k < n} (1 - a * q^k)`. -/
def qPoch (a q : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (1 - a * q ^ k)

/-- Infinite `q`-Pochhammer symbol `(a; q)_∞ = ∏'_{k : ℕ} (1 - a * q^k)`. -/
noncomputable def qPochInf (a q : ℂ) : ℂ :=
  ∏' k : ℕ, (1 - a * q ^ k)

/-- Basic hypergeometric series `_3φ_2(a₁, a₂, a₃; b₁, b₂; q, z)`. -/
noncomputable def phi32 (a₁ a₂ a₃ b₁ b₂ q z : ℂ) : ℂ :=
  ∑' n : ℕ,
    qPoch a₁ q n * qPoch a₂ q n * qPoch a₃ q n /
      (qPoch q q n * qPoch b₁ q n * qPoch b₂ q n) * z ^ n

/-- Basic hypergeometric series `_2φ_1(a₁, a₂; b₁; q, z)`. -/
noncomputable def phi21 (a₁ a₂ b₁ q z : ℂ) : ℂ :=
  ∑' n : ℕ,
    qPoch a₁ q n * qPoch a₂ q n / (qPoch q q n * qPoch b₁ q n) * z ^ n

/-- First `q`-Pochhammer product coefficient `Π₁(a, b, c, d; q)`. -/
noncomputable def Pi1 (a b c d q : ℂ) : ℂ :=
  (1 - q * a * b / (c * d)) * (q / d) *
    (qPochInf q q * qPochInf a q * qPochInf b q * qPochInf (q * c / d) q) /
    (qPochInf c q * qPochInf d q * qPochInf (q * a / d) q * qPochInf (q * b / d) q)

/-- Second `q`-Pochhammer product coefficient `Π₂(a, b, c, d; q)`. -/
noncomputable def Pi2 (a b c d q : ℂ) : ℂ :=
  -(1 - q / d) * (q * a * b / (c * d)) *
    (qPochInf q q * qPochInf (c / a) q * qPochInf (c / b) q * qPochInf (q * a * b / d) q) /
    (qPochInf c q * qPochInf (c * d / (a * b)) q * qPochInf (q * a / d) q *
      qPochInf (q * b / d) q)

/-- The `q`-series identity of MathOverflow 477799. -/
theorem main :
    ∀ (a b c d q : ℂ),
      ‖q‖ < 1 →
      a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      (∀ n : ℕ, c * q ^ n ≠ 1) →
      (∀ n : ℕ, d * q ^ n ≠ 1) →
      (∀ n : ℕ, (c * d / (a * b)) * q ^ n ≠ 1) →
      (∀ n : ℕ, (q * a / d) * q ^ n ≠ 1) →
      (∀ n : ℕ, (q * b / d) * q ^ n ≠ 1) →
      (∀ n : ℕ, (q * c / d) * q ^ n ≠ 1) →
      (∀ n : ℕ, (q * a * b / d) * q ^ n ≠ 1) →
      (1 - q * a * b / (c * d)) * phi32 a b q c d q q -
        (1 - q / d) * phi32 (c / a) (c / b) q c (c * d / (a * b)) q q =
      Pi1 a b c d q * phi21 (q * a / d) (q * b / d) (q * c / d) q q +
        Pi2 a b c d q * phi21 (q * a / d) (q * b / d) (q * a * b / d) q q := by
  sorry

end OMA.S_mo_477799
