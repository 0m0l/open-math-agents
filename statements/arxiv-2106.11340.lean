import Mathlib

/-!
# Heights on B mu_n over Q and the Ballad of B mu_3

Source: https://arxiv.org/abs/2106.11340
(Heights on stacks and a generalized Batyrev-Manin-Malle conjecture, Section "Heights on B mu_n"):
- For the classifying stack `B mu_n` over `Q` with standard line bundle `L`, a rational point
  corresponds to `q in Q^x / (Q^x)^n`, and the local-global height for `L^k` is
  `h_{L^k}(q) = (k/n) log |q| + sum_p ceil(-k * v_p(q) / n) log p`.
- This formula is invariant under multiplying `q` by any `n`-th power `y^n` (`y in Q^x`),
  and equals `(1/n) sum_p ((k * v_p(q)) mod n) log p`.
- Summing over `k = 0, ..., n - 1` (the regular representation `V = bigoplus_{k=0}^{n-1} L^k`)
  yields the exact tame-discriminant formula `(1/2) sum_p (n - gcd(n, v_p(q))) log p`.
- Specializing to `n = 3` and `q = N * M^2` (with `N, M >= 1` coprime and squarefree) gives
  `h_L(N M^2) = (1/3) log N + (2/3) log M`, `h_{L^2}(N M^2) = (2/3) log N + (1/3) log M`, and
  `h_{O + L + L^2}(N M^2) = log N + log M = (1/2) log (N^2 M^2)` (matching `(1/2) log |Delta|`
  up to the bounded `3`-adic local discrepancy noted in the paper).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2106_11340

/-- Finite set of primes occurring in the factorization of the numerator or denominator of `q`. -/
def primeSupp (q : ℚ) : Finset ℕ :=
  q.num.natAbs.primeFactors ∪ q.den.primeFactors

/-- Height of `q ∈ ℚˣ` on `B μ_n` with respect to the line bundle `L^k`, summing the
archimedean term `(k / n) log |q|` and the finite-place terms `⌈-k v_p(q) / n⌉ log p`. -/
noncomputable def bmuHeight (n k : ℕ) (q : ℚ) : ℝ :=
  ((k : ℝ) / (n : ℝ)) * Real.log |(q : ℝ)| +
    ∑ p ∈ primeSupp q,
      (Int.ceil (-((k : ℚ) * (padicValRat p q : ℚ)) / (n : ℚ)) : ℝ) * Real.log (p : ℝ)

/-- Height on `B μ_n` with respect to the rank-`n` regular representation `⨁_{k=0}^{n-1} L^k`. -/
noncomputable def bmuRegHeight (n : ℕ) (q : ℚ) : ℝ :=
  ∑ k ∈ Finset.range n, bmuHeight n k q

/-- Heights on `B μ_n` over `ℚ` are invariant under `(ℚˣ)^n`, satisfy the exact `n`-th-power-free
residue formula, yield the exact regular-representation formula
`(1/2) ∑_p (n - gcd(n, v_p(q))) log p`, and reproduce the `B μ_3` formulas for `q = N M^2`. -/
theorem main : (∀ (n k : ℕ), 1 ≤ n → ∀ (q y : ℚ), q ≠ 0 → y ≠ 0 → bmuHeight n k (q * y ^ n) = bmuHeight n k q) ∧ (∀ (n k : ℕ), 1 ≤ n → ∀ (q : ℚ), q ≠ 0 → bmuHeight n k q = (1 / (n : ℝ)) * ∑ p ∈ primeSupp q, (((((k : ℤ) * padicValRat p q) % (n : ℤ)) : ℤ) : ℝ) * Real.log (p : ℝ)) ∧ (∀ (n : ℕ), 1 ≤ n → ∀ (q : ℚ), q ≠ 0 → bmuRegHeight n q = (1 / 2 : ℝ) * ∑ p ∈ primeSupp q, (((n : ℤ) - (Int.gcd (n : ℤ) (padicValRat p q) : ℤ)) : ℝ) * Real.log (p : ℝ)) ∧ (∀ (N M : ℕ), 1 ≤ N → 1 ≤ M → Squarefree N → Squarefree M → Nat.Coprime N M → let q : ℚ := (N : ℚ) * (M : ℚ) ^ 2; bmuHeight 3 1 q = (1 / 3 : ℝ) * Real.log (N : ℝ) + (2 / 3 : ℝ) * Real.log (M : ℝ) ∧ bmuHeight 3 2 q = (2 / 3 : ℝ) * Real.log (N : ℝ) + (1 / 3 : ℝ) * Real.log (M : ℝ) ∧ bmuRegHeight 3 q = Real.log (N : ℝ) + Real.log (M : ℝ) ∧ bmuRegHeight 3 q = (1 / 2 : ℝ) * Real.log (((N : ℝ) * (M : ℝ)) ^ 2)) := by
  sorry

end OMA.S_arxiv_2106_11340
