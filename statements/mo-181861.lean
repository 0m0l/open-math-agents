import Mathlib

namespace OMA.S_mo_181861

/-- The `q`-Pochhammer symbol `(q; q)_n = ∏_{k=1}^n (1 - q^k)`. -/
def qPochhammer (q : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (1 - q ^ (k + 1))

/-- The `N`-th partial sum of the first Rogers-Ramanujan function
    `G(q) = ∑_{n=0}^∞ q^(n^2) / (q; q)_n`. -/
noncomputable def rogersRamanujanG (q : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), q ^ (n ^ 2) / qPochhammer q n

/-- The `N`-th partial sum of the second Rogers-Ramanujan function
    `H(q) = ∑_{n=0}^∞ q^(n^2 + n) / (q; q)_n`. -/
noncomputable def rogersRamanujanH (q : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), q ^ (n ^ 2 + n) / qPochhammer q n

/-- For every `q ∈ (0, 1)` and every `N : ℕ`, the Rogers-Ramanujan partial sums
    `G_N(q)` and `H_N(q)` (MathOverflow 181861) satisfy:
    1. `(q; q)_n > 0` for all `n`,
    2. `G_N(q) - H_N(q) = ∑_{n=1}^N q^(n^2) / (q; q)_{n-1}` (since `1 - q^n` cancels
       the last factor of `(q; q)_n`),
    3. `H_N(q) ≤ G_N(q)`, with strict inequality `H_N(q) < G_N(q)` for all `N ≥ 1`. -/
theorem main :
    ∀ (q : ℝ) (_hq0 : 0 < q) (_hq1 : q < 1),
      (∀ n : ℕ, 0 < qPochhammer q n) ∧
      (∀ N : ℕ, rogersRamanujanG q N - rogersRamanujanH q N =
        ∑ n ∈ Finset.range N, q ^ ((n + 1) ^ 2) / qPochhammer q n) ∧
      (∀ N : ℕ, 1 ≤ N → rogersRamanujanH q N < rogersRamanujanG q N) := by
  sorry

end OMA.S_mo_181861
