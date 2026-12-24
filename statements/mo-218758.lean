import Mathlib

/-!
# Arithmetic-Geometric Mean Quadratic Convergence, Brouncker's C(1) = 4/pi, and zeta(2n)

Source: https://mathoverflow.net/q/218758 (question body on the Gauss-Legendre
AGM procedure, `2^n`-bit quadratic convergence, Brouncker's continued fraction
`C(x) = x + 1^2/(2x + 3^2/(2x + ...))` with `C(1) = 4/pi`, and `zeta(2n)`).

This statement formalizes the exact proved pillars referenced in the question:

1. Gauss-Legendre AGM iteration `agmA a b n`, `agmB a b n` for `0 < b <= a`:
   - Monotone sandwiching `b <= agmB n <= agmB (n+1) <= agmA (n+1) <= agmA n <= a`.
   - Quadratic error contraction
     `agmA (n+1) - agmB (n+1) <= (agmA n - agmB n)^2 / (8 * b)`,
     yielding the doubly exponential `2^n`-bit bound
     `(agmA n - agmB n) / (8 * b) <= ((a - b) / (8 * b))^(2^n)`.
   - Common limit `agmLim a b` satisfying symmetry, positive homogeneity,
     and the AGM invariance identity `agmLim ((a+b)/2) (sqrt(a*b)) = agmLim a b`.
   - Gauss-Legendre step identity `agmA (n+1)^2 - agmB (n+1)^2 = ((agmA n - agmB n)/2)^2`.
2. Brouncker's continued fraction `C(x) = x + 1^2/(2x + 3^2/(2x + ...))`
   via its convergent sequences `(brounckerP x n, brounckerQ x n)`:
   - Exact Cassini-type determinant `p_{n+1} q_n - p_n q_{n+1} = (-1)^n * prod_{j=0}^n (2j+1)^2`.
   - Exact Euler-Leibniz identity at `x = 1`:
     `brounckerP 1 n / brounckerQ 1 n = (sum_{j=0}^n (-1)^j / (2*j + 1))^(-1)`.
   - Exact convergence `Tendsto (fun n ↦ brounckerP 1 n / brounckerQ 1 n) atTop (𝓝 (4 / pi))`.
3. Rationality of `zeta(2n) / pi^(2n)` for every `n >= 1`:
   `exists q : Q, riemannZeta (2 * n) = q * pi^(2 * n)`.

What is not formalized: the open questions asked in (1)-(4) (whether `C(x)` at
integers `x ≠ 1`, algebraic numbers, or `zeta(2n+1)` admit rapid AGM procedures,
or transcendence criteria from complexity lower bounds).

Credit: @yhay81
-/

namespace OMA.S_mo_218758

/-- AGM arithmetic-mean sequence. -/
noncomputable def agmPair (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 =>
    let p := agmPair a b n
    ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2))

/-- First component `a_n` of the AGM iteration. -/
noncomputable def agmA (a b : ℝ) (n : ℕ) : ℝ := (agmPair a b n).1

/-- Second component `b_n` of the AGM iteration. -/
noncomputable def agmB (a b : ℝ) (n : ℕ) : ℝ := (agmPair a b n).2

/-- Numerator convergent of Brouncker's continued fraction `x + 1^2/(2x + 3^2/(2x + ...))`. -/
def brounckerP (x : ℝ) : ℕ → ℝ
  | 0 => x
  | 1 => 2 * x ^ 2 + 1
  | n + 2 => 2 * x * brounckerP x (n + 1) + ((2 * n + 3 : ℕ) : ℝ) ^ 2 * brounckerP x n

/-- Denominator convergent of Brouncker's continued fraction `x + 1^2/(2x + 3^2/(2x + ...))`. -/
def brounckerQ (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * x
  | n + 2 => 2 * x * brounckerQ x (n + 1) + ((2 * n + 3 : ℕ) : ℝ) ^ 2 * brounckerQ x n

theorem main :
    (∀ (a b : ℝ), 0 < b → b ≤ a →
      (∀ n : ℕ,
        b ≤ agmB a b n ∧ agmB a b n ≤ agmB a b (n + 1) ∧
        agmB a b (n + 1) ≤ agmA a b (n + 1) ∧ agmA a b (n + 1) ≤ agmA a b n ∧
        agmA a b n ≤ a ∧
        agmA a b (n + 1) - agmB a b (n + 1) ≤ (agmA a b n - agmB a b n) ^ 2 / (8 * b) ∧
        (agmA a b n - agmB a b n) / (8 * b) ≤ ((a - b) / (8 * b)) ^ (2 ^ n) ∧
        agmA a b (n + 1) ^ 2 - agmB a b (n + 1) ^ 2 = ((agmA a b n - agmB a b n) / 2) ^ 2) ∧
      ∃ L : ℝ, b ≤ L ∧ L ≤ a ∧
        Filter.Tendsto (agmA a b) Filter.atTop (nhds L) ∧
        Filter.Tendsto (agmB a b) Filter.atTop (nhds L) ∧
        Filter.Tendsto (agmA ((a + b) / 2) (Real.sqrt (a * b))) Filter.atTop (nhds L) ∧
        (∀ c : ℝ, 0 < c → Filter.Tendsto (agmA (c * a) (c * b)) Filter.atTop (nhds (c * L)))) ∧
    (∀ (x : ℝ) (n : ℕ),
      brounckerP x (n + 1) * brounckerQ x n - brounckerP x n * brounckerQ x (n + 1) =
        (-1 : ℝ) ^ n * ∏ j ∈ Finset.range (n + 1), ((2 * j + 1 : ℕ) : ℝ) ^ 2) ∧
    ((∀ n : ℕ,
      brounckerP 1 n / brounckerQ 1 n =
        (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ))⁻¹) ∧
      Filter.Tendsto (fun n : ℕ ↦ brounckerP 1 n / brounckerQ 1 n) Filter.atTop
        (nhds (4 / Real.pi))) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∃ q : ℚ, riemannZeta (2 * (n : ℂ)) = (q : ℂ) * (Real.pi : ℂ) ^ (2 * n)) := by
  sorry

end OMA.S_mo_218758
