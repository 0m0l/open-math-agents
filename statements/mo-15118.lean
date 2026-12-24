import Mathlib

/-!
# Hilbert Scheme of Points on a Surface: Non-Linearity of `Σ ↦ [Σ^[n]]` and Nakajima/Göttsche Generating Functions

Source: https://mathoverflow.net/q/15118 (question body asking whether
`[Σ] ↦ [Σ^[n]]` defines a homomorphism `H_2(X) → H_w(X^[n])`; comments `[1]`
proving it is NOT linear because on `P^2`, `2H` maps to a quadric rather than
twice a line; comment `[0]` citing Nakajima's formula
`∑ z^n [S^n Σ] = exp(∑ (-1)^(i-1) z^i P_Σ[i] / i)`).

This statement formalizes four exact algebraic pillars directly from the
question and Nakajima's generating-function comments:

1. Exact Nakajima exponential coefficients (`exp(∑ (-1)^(i-1) a_i z^i / i)`)
   multiplicativity (the Künneth law replacing linearity!):
   - `nak2 (a₁ + b₁) (a₂ + b₂) = nak2 a₁ a₂ + a₁ * b₁ + nak2 b₁ b₂`,
   - `nak3 (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) = nak3 a₁ a₂ a₃ + nak2 a₁ a₂ * b₁ + a₁ * nak2 b₁ b₂ + nak3 b₁ b₂ b₃`.
2. Non-linearity proof (directly answering the question and comment `[1]`):
   - `nak2 (2 a₁) (2 a₂) - 2 * nak2 a₁ a₂ = a₁^2` (nonzero whenever `a₁ ≠ 0`!),
   - smooth-curve witness in `ℙ^2`: by the degree-genus formula
     `e(C_d) = 3d - d^2`, a line (`d = 1`) has `e = 2` and a smooth conic
     (`d = 2`) has `e = 2`, so `e(S^2(C_2)) = 3 ≠ 6 = 2 * e(S^2(C_1))`!
3. Exact `S^n` Euler-characteristic recurrence and Chu-Vandermonde / Künneth
   convolution (`symEuler e n = (e + n - 1 choose n)`):
   - `(n + 1) * symEuler e (n + 1) = (e + n) * symEuler e n`,
   - `∑ k ∈ range (n + 1), symEuler e₁ k * symEuler e₂ (n - k) = symEuler (e₁ + e₂) n`.
4. Exact Göttsche `Hilb^n(S)` generating function `∏_{m≥1} (1 - q^m)^(-e)`
   coefficients up to `q^3` (using `symEuler e k` for the `m = 1` factor):
   - multiplying the truncated `m = 1, 2, 3` factors `(∑_{k=0}^3 symEuler e k q^k) * (1 + e q^2) * (1 + e q^3)`
     matches `1 + e q + (e(e+3)/2) q^2 + (e(e+1)(e+8)/6) q^3` modulo `q^4`
     (exact divisibility by `q^4` in `ℚ[q]`!),
   - verified at `e = 1` (partitions `p(0..3) = 1, 1, 2, 3`) and `e = 24`
     (`K3` / `Δ(q)^(-1)` coefficients `1, 24, 324, 3200`).

What is not formalized: Nakajima's Heisenberg operator construction on the
cohomology of `Hilb^n(S)` or Voisin/Grivaux's Hilbert scheme of an almost
complex 4-manifold.

Credit: @yhay81
-/

namespace OMA.S_mo_15118

/-- Coefficient of `z^2` in Nakajima's exponential `exp(a_1 z - a_2 z^2/2 + ...)`. -/
def nak2 (a₁ a₂ : ℚ) : ℚ := (a₁ ^ 2 - a₂) / 2

/-- Coefficient of `z^3` in Nakajima's exponential `exp(a_1 z - a_2 z^2/2 + a_3 z^3/3 - ...)`. -/
def nak3 (a₁ a₂ a₃ : ℚ) : ℚ := (a₁ ^ 3 - 3 * a₁ * a₂ + 2 * a₃) / 6

/-- Binomial coefficient `C(e + n - 1, n)` giving `e(S^n X)` for `e(X) = e`. -/
def symEuler : ℚ → ℕ → ℚ
  | _, 0 => 1
  | e, n + 1 => symEuler e n * (e + n) / (n + 1)

/-- Truncated degree-3 coefficient polynomial of Göttsche's `∏_{m≥1} (1 - q^m)^(-e)`. -/
noncomputable def gottsche3 (e : ℚ) : Polynomial ℚ :=
  Polynomial.C 1 + Polynomial.C e * Polynomial.X +
    Polynomial.C (e * (e + 3) / 2) * Polynomial.X ^ 2 +
    Polynomial.C (e * (e + 1) * (e + 8) / 6) * Polynomial.X ^ 3

theorem main :
    (∀ (a₁ a₂ a₃ b₁ b₂ b₃ : ℚ),
      nak2 (a₁ + b₁) (a₂ + b₂) = nak2 a₁ a₂ + a₁ * b₁ + nak2 b₁ b₂ ∧
      nak3 (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) =
        nak3 a₁ a₂ a₃ + nak2 a₁ a₂ * b₁ + a₁ * nak2 b₁ b₂ + nak3 b₁ b₂ b₃) ∧
    (∀ (a₁ a₂ : ℚ),
      (a₁ ≠ 0 → nak2 (2 * a₁) (2 * a₂) ≠ 2 * nak2 a₁ a₂) ∧
      nak2 (2 * a₁) (2 * a₂) - 2 * nak2 a₁ a₂ = a₁ ^ 2 ∧
      symEuler (3 * 2 - 2 ^ 2) 2 = 3 ∧
      2 * symEuler (3 * 1 - 1 ^ 2) 2 = 6 ∧
      symEuler (3 * 2 - 2 ^ 2) 2 ≠ 2 * symEuler (3 * 1 - 1 ^ 2) 2) ∧
    (∀ (e₁ e₂ : ℚ) (n : ℕ),
      ((n + 1 : ℚ) * symEuler e₁ (n + 1) = (e₁ + n) * symEuler e₁ n) ∧
      (∑ k ∈ Finset.range (n + 1), symEuler e₁ k * symEuler e₂ (n - k) = symEuler (e₁ + e₂) n)) ∧
    (∀ (e : ℚ),
      let P1 : Polynomial ℚ :=
        ∑ k ∈ Finset.range 4, Polynomial.C (symEuler e k) * Polynomial.X ^ k
      let P2 : Polynomial ℚ := Polynomial.C 1 + Polynomial.C e * Polynomial.X ^ 2
      let P3 : Polynomial ℚ := Polynomial.C 1 + Polynomial.C e * Polynomial.X ^ 3
      (Polynomial.X : Polynomial ℚ) ^ 4 ∣ P1 * P2 * P3 - gottsche3 e ∧
      (gottsche3 1).coeff 0 = 1 ∧ (gottsche3 1).coeff 1 = 1 ∧
      (gottsche3 1).coeff 2 = 2 ∧ (gottsche3 1).coeff 3 = 3 ∧
      (gottsche3 24).coeff 0 = 1 ∧ (gottsche3 24).coeff 1 = 24 ∧
      (gottsche3 24).coeff 2 = 324 ∧ (gottsche3 24).coeff 3 = 3200) := by
  sorry

end OMA.S_mo_15118
