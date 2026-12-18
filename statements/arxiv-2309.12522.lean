import Mathlib

/-!
# The constant `k_n(a, d, μ)` is below 1 for double covers of projective space

Source: https://arxiv.org/abs/2309.12522, Lemma `lemma:Pn-Kn` in the subsection Applications
(Ivan Cheltsov, Tiago Duarte Guerreiro, Kento Fujita, Igor Krylov and Jesus Martinez-Garcia,
"K-stability of Casagrande-Druel varieties").

Theorem `theorem:delta` of the paper defines, for a positive integer `n` and reals `a, d, μ`,
`k_n(a,d,μ) = (a^(n+1) - (a-1)^(n+1)) / ((n+1)(a^n - (a-1)^n)) · d μ^(n-2)
  + (a^(n+1) - (a+n)(a-1)^n) / (2(n+1)(a^n - (a-1)^n))`.
In the subsection Applications the paper takes `V = ℙ^(n-1)` and `L = 𝒪(r)` with
`1 < n/2 < r < n`, so that `μ = 1/r`, `d = r^(n-1)` and `a = n/r`, and the lemma states
`k_n(a, d, μ) < 1` for these values. That inequality is stated here, with `n` and `r` natural
numbers and all quantities real numbers.

Credit: @yhay81

Not stated here: the geometric results of the paper (the K-stability of Casagrande-Druel
varieties and of the double covers of `ℙ^(n-1)`), which use this lemma, and the other two
inequalities that enter the bound of `theorem:delta`.
-/

namespace OMA.S_arxiv_2309_12522

/-- The number `k_n(a, d, μ)` of Theorem `theorem:delta`. -/
noncomputable def k (n : ℕ) (a d μ : ℝ) : ℝ :=
  (a ^ (n + 1) - (a - 1) ^ (n + 1)) / ((n + 1) * (a ^ n - (a - 1) ^ n)) * (d * μ ^ (n - 2)) +
    (a ^ (n + 1) - (a + n) * (a - 1) ^ n) / (2 * (n + 1) * (a ^ n - (a - 1) ^ n))

/-- For `1 < n/2 < r < n`, `μ = 1/r`, `d = r^(n-1)` and `a = n/r`, one has `k_n(a, d, μ) < 1`. -/
theorem main :
    ∀ n r : ℕ, 1 < (n : ℝ) / 2 → (n : ℝ) / 2 < r → (r : ℝ) < n →
      k n ((n : ℝ) / r) ((r : ℝ) ^ (n - 1)) (1 / (r : ℝ)) < 1 := by
  sorry

end OMA.S_arxiv_2309_12522
