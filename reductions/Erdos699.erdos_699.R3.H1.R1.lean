import OMAReductions.R_Erdos699_erdos_699_R3

-- Reduction Erdos699.erdos_699.R3.H1.R1 of step Erdos699.erdos_699.R3.H1
-- Credit: @goldjoshua81-dev

/-!
# Erdős 699, band `3 i < j ≤ 4 i`: three pieces

The step asks for a prime `p ≥ i` dividing `gcd(C(n, i), C(n, j))` when `3 i < j ≤ 4 i` and `j ≤ n / 2`.
It is split at `i = 50000` and `n = 12 i`:
* `H1`: `i < 50000` (a prime chain to 26,400,271 plus counting and window lemmas);
* `H2`: a prime in `(N, 12 N / 11]` for every `N ≥ 8000` (Nagura-type window);
* `H3`: `i ≥ 50000` and `n > 12 i` (midpoint inequality and explicit Chebyshev bounds).
For `i ≥ 50000` and `n ≤ 12 i`, `H2` at `N = n - i` gives a prime `q` with `n - i < q ≤ n`
(as `12 (n - i) ≤ 11 n`), and `E699B3.window` (from the parent reduction) turns it into the answer:
`q > j` divides `C(n, i)` and `C(n, j)` by Kummer (no borrow-free digit).
-/

namespace OMA.R_Erdos699_erdos_699_R3_H1_R1

/-- The band for `i < 50000`. -/
def H1 : Prop := ∀ n i j : ℕ, 1 ≤ i → i < 50000 → 3 * i < j → j ≤ 4 * i → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-- A prime in `(N, 12 N / 11]` for every `N ≥ 8000`. -/
def H2 : Prop := ∀ N : ℕ, 8000 ≤ N → ∃ p : ℕ, p.Prime ∧ N < p ∧ 11 * p ≤ 12 * N

/-- The band for `i ≥ 50000` and `n > 12 i`. -/
def H3 : Prop := ∀ n i j : ℕ, 50000 ≤ i → 12 * i < n → 3 * i < j → j ≤ 4 * i → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos699_erdos_699_R3.H1 := by
  intro h1 h2 h3 n i j hi hij hc hjn
  by_cases hi5 : i < 50000
  · exact h1 n i j hi hi5 hij hc hjn
  · push_neg at hi5
    by_cases hn : 12 * i < n
    · exact h3 n i j hi5 hn hij hc hjn
    · push_neg at hn
      have h2j : 2 * j ≤ n := by omega
      obtain ⟨q, hq, hxq, hq12⟩ := h2 (n - i) (by omega)
      exact E699B3.window hi (by omega) hjn hq (by omega) (by omega)

end OMA.R_Erdos699_erdos_699_R3_H1_R1
