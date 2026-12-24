import Mathlib

/-!
# Chern Classes, Selection Rule Vanishing, and Degree-1 Degenerate Coefficients for `M_6^k ⊂ ℂℙ^5`

Source: https://arxiv.org/abs/2509.24357
Claims formalized:
- Total Chern class of a smooth degree-`k` hypersurface `M_N^k ⊂ ℂℙ^{N-1}`:
  the truncated polynomial `chernPoly N k d = ∑_{j=0}^d c_j(N, k) X^j` with
  `c_j(N, k) = ∑_{i=0}^j (-k)^i * C(N, j - i)` uniquely satisfies
  `(1 + k X) * chernPoly N k d ≡ (1 + X)^N (mod X^{d+1})` in `ℤ[X]`.
- Remark following the main conjecture: specializing to `N = 6` (`M_6^k ⊂ ℂℙ^5`),
  `c_0 = 1`, `c_1 = 6 - k`, `c_2 = k^2 - 6k + 15`,
  `c_3 = -k^3 + 6k^2 - 15k + 20`, `c_4 = k^4 - 6k^3 + 15k^2 - 20k + 15`, and
  the `g = 1, d = 0` invariant formula `-(1/24) * k * c_3(6, k)`.
- Section 3, selection rule `(sel)` consequences for `M_6^k` (`N = 6`) with
  positive-degree insertions `(a, b, c) = (m_2, m_3, m_4)`:
  - For `g = 1` and `d ≥ 1`, `∑_{a=0}^4 m_a (a - 1) = d(6 - k)` has no solutions when
    `k > 6`, and uniquely forces `a = b = c = 0` (the invariant `⟨*⟩_{1,d}`) when `k = 6`.
  - For `g = 0` and `d ≥ 1`, `∑_{a=0}^4 m_a (a - 1) = d(6 - k) + 1` uniquely forces
    `(a, b, c) = (1, 0, 0)` (the invariant `⟨O_{h^2}⟩_{0,d}`) when `k = 6`.
- Section 4.1 (`k1d1`, `okd1`) and the main conjecture coefficient at `d = 1`:
  the rational coefficient `-((c_2(6, k) * d - c_1(6, k)) / (24 * d))` at `d = 1`
  equals `-(k^2 - 5k + 9) / 24`, evaluating at `k = 1, 2, 3, 4, 5` to
  `-5/24, -3/24, -3/24, -5/24, -9/24` (and is strictly negative for all `k ∈ ℤ`).

Conventions mapped to Mathlib:
- Truncated cohomology ring identities are stated in `Polynomial ℤ` using divisibility
  by `Polynomial.X ^ (d + 1)`.
- Binomial coefficients are `Nat.choose`.

Not stated:
- The main enumerative conjecture (`E_{d,a,b,c}` counts elliptic curves in `M_6^k`),
  Gromov-Witten axiom constructions, and the `d = 2, 3` / Klemm-Pandharipande tables
  are not stated. (In source equations `k1d1`/`okd1`, the LHS repeats `O_{h^2}` in
  place of `O_{h^3}, O_{h^4}`; our formalization records the rational coefficient
  `-(k^2 - 5k + 9) / 24`.)

Credit: @yhay81
-/

namespace OMA.S_arxiv_2509_24357

def chernCoeff (N : ℕ) (k : ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (j + 1), (-k) ^ i * (Nat.choose N (j - i) : ℤ)

noncomputable def chernPoly (N : ℕ) (k : ℤ) (d : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (chernCoeff N k j) * Polynomial.X ^ j

def deg1Coeff (k d : ℚ) : ℚ :=
  -((k ^ 2 - 6 * k + 15) * d - (6 - k)) / (24 * d)

def MainClaim : Prop :=
  (∀ (N : ℕ) (k : ℤ) (d : ℕ),
    Polynomial.X ^ (d + 1) ∣
      ((1 + Polynomial.C k * Polynomial.X) * chernPoly N k d - (1 + Polynomial.X) ^ N)) ∧
  (∀ (N : ℕ) (k : ℤ) (d : ℕ) (P : Polynomial ℤ),
    P.natDegree ≤ d →
    Polynomial.X ^ (d + 1) ∣
      ((1 + Polynomial.C k * Polynomial.X) * P - (1 + Polynomial.X) ^ N) →
    P = chernPoly N k d) ∧
  (∀ k : ℤ,
    chernCoeff 6 k 0 = 1 ∧
    chernCoeff 6 k 1 = 6 - k ∧
    chernCoeff 6 k 2 = k ^ 2 - 6 * k + 15 ∧
    chernCoeff 6 k 3 = -k ^ 3 + 6 * k ^ 2 - 15 * k + 20 ∧
    chernCoeff 6 k 4 = k ^ 4 - 6 * k ^ 3 + 15 * k ^ 2 - 20 * k + 15 ∧
    -(1 / 24 : ℚ) * (k : ℚ) * (chernCoeff 6 k 3 : ℚ) =
      -((k : ℚ) * (-(k : ℚ) ^ 3 + 6 * (k : ℚ) ^ 2 - 15 * (k : ℚ) + 20)) / 24) ∧
  (∀ (k : ℤ) (d a b c : ℕ), 1 ≤ d →
    ((6 < k → ¬ ((a : ℤ) + 2 * b + 3 * c = (d : ℤ) * (6 - k))) ∧
     (k = 6 → ((a : ℤ) + 2 * b + 3 * c = (d : ℤ) * (6 - k) ↔ a = 0 ∧ b = 0 ∧ c = 0)) ∧
     (k = 6 → ((a : ℤ) + 2 * b + 3 * c = (d : ℤ) * (6 - k) + 1 ↔ a = 1 ∧ b = 0 ∧ c = 0)))) ∧
  (∀ k : ℚ, deg1Coeff k 1 = -(k ^ 2 - 5 * k + 9) / 24 ∧ deg1Coeff k 1 < 0) ∧
  (deg1Coeff 1 1 = -5 / 24 ∧
   deg1Coeff 2 1 = -3 / 24 ∧
   deg1Coeff 3 1 = -3 / 24 ∧
   deg1Coeff 4 1 = -5 / 24 ∧
   deg1Coeff 5 1 = -9 / 24)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2509_24357
