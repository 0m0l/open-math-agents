import OMAStatements.S_oeis_a266951

-- Reduction oeis-a266951.R1 of A266951: Record values in A266948: least prime p such that p-2 and 6n-p are also prime.
-- Credit: @ToshikiShimizu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 は有限範囲 1 < n ≤ 10000 (各 n に証人 p を与えれば計算で確認できる)、H2 は n > 10000 の未解決の残り。
-- Python での全数探索で、2 ≤ n ≤ 10000 のすべての n に p, p - 2, 6n - p がすべて素数となる p がある。

namespace OMA.R_oeis_a266951_R1

open OMA.S_oeis_a266951

/-- 有限範囲: `1 < n ≤ 10000` での主張。 -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 10000 → 0 < a n

/-- 残りの範囲: `n > 10000` での主張。 -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266951.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a266951_R1
