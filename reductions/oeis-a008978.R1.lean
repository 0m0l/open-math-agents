import OMAStatements.S_oeis_a008978

-- Reduction oeis-a008978.R1 of A008978: a(n) = (5*n)!/(n!)^5.
-- Credit: @king-p3nguin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The target is a conjunction of three statements of different difficulty, and each becomes a step.

* `H1`: the series `E` with `X E' = E · ∑ a(n)/120 xⁿ` has integer coefficients. This follows from
  the Gauss congruences `b(m pᵏ) ≡ b(m pᵏ⁻¹) (mod pᵏ)` for `b(n) = a(n)/120`, which give integer
  exponents in an Euler product `E = ∏ (1 - xᵈ)^(-c_d)`.
* `H2`: the series `F` with `[xⁿ] F^(120 n) = a(n)` has integer coefficients. By Lagrange inversion
  `F(x E(x)^120) = E(x)`, so this follows from `H1` and the integrality of a compositional inverse.
* `H3`: Peter Bala's supercongruences modulo `p^(3k)` for `p ≥ 5`, still a conjecture.

`main` only reassembles the three parts.
-/

namespace OMA.R_oeis_a008978_R1

open PowerSeries OMA.S_oeis_a008978

/-- The coefficients of `E` are integers. -/
def H1 : Prop :=
  ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun n => if n = 0 then 0 else a n / 120) →
    ∀ n : ℕ, ∃ z : ℤ, coeff n E = z

/-- The coefficients of `F` are integers. -/
def H2 : Prop :=
  ∀ F : PowerSeries ℚ, constantCoeff F = 1 → (∀ n : ℕ, coeff n (F ^ (120 * n)) = a n) →
    ∀ n : ℕ, ∃ z : ℤ, coeff n F = z

/-- Bala's supercongruences for `E` and `F` (open). -/
def H3 : Prop :=
  ∀ E F : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun n => if n = 0 then 0 else a n / 120) →
    constantCoeff F = 1 → (∀ n : ℕ, coeff n (F ^ (120 * n)) = a n) →
    ∀ r : ℕ, 0 < r → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m : ℕ, 0 < m → ∀ k : ℕ, 0 < k →
      (∃ z : ℤ, coeff (m * p ^ k) (E ^ (r * (m * p ^ k))) -
        coeff (m * p ^ (k - 1)) (E ^ (r * (m * p ^ (k - 1)))) = (p : ℚ) ^ (3 * k) * z) ∧
      (∃ z : ℤ, coeff (m * p ^ k) (F ^ (r * (m * p ^ k))) -
        coeff (m * p ^ (k - 1)) (F ^ (r * (m * p ^ (k - 1)))) = (p : ℚ) ^ (3 * k) * z)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a008978.main :=
  fun h1 h2 h3 E F hE hE' hF hF' =>
    ⟨h1 E hE hE', h2 F hF hF', h3 E F hE hE' hF hF'⟩

end OMA.R_oeis_a008978_R1
