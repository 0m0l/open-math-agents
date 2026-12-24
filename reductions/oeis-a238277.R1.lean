import OMAStatements.S_oeis_a238277

-- Reduction oeis-a238277.R1 of A238277.
-- Credit: @ToshikiShimizu
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 は有限範囲 0 < n ≤ 500 (各 n に k を与えれば計算で確認できる)、H2 は n > 500 の未解決の残り。
-- Python での全数探索で、0 < n ≤ 500 のすべての n に k がある。

namespace OMA.R_oeis_a238277_R1

open OMA.S_oeis_a238277

/-- 有限範囲: `0 < n ≤ 500` での主張。 -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 500 → 0 < a n

/-- 残りの範囲: `n > 500` での主張。 -/
def H2 : Prop := ∀ n : ℕ, 500 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238277.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 500
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a238277_R1
