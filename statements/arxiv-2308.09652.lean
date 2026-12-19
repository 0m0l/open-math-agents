import Mathlib

/-!
# The expansion of p/(1-p)^2 in z = log p through Bernoulli numbers

Source: https://arxiv.org/abs/2308.09652, Lemma lemma: bernoulli (Georg Oberdieck and Maximilian
Schimpf, "Pandharipande-Thomas theory of elliptic threefolds, quasi-Jacobi forms and holomorphic
anomaly equations").

The lemma: under the variable change p = e^z,
p/(1-p)^2 = 1/z^2 - Σ_{m ≥ 2} (B_m/m) z^{m-2}/(m-2)!,
where the Bernoulli numbers are defined by z/(e^z - 1) = Σ_{m ≥ 0} B_m z^m/m!
(B_0 = 1, B_1 = -1/2, B_2 = 1/6, ...).

Stated here as an identity of formal power series over ℚ in z = `X`, with e^z = `exp ℚ`,
obtained by multiplying both sides by z^2 (1-p)^2: z^2 e^z = (1 - e^z)^2 · S(z), where
S(z) = 1 - Σ_{m ≥ 2} (B_m/m) z^m/(m-2)! is z^2 times the right-hand side. B_m is Mathlib's
`bernoulli m` (the convention with B_1 = -1/2, the one of the source; only m ≥ 2 enters S).

Credit: @yhay81

Not stated: the abstract's conjecture and the other results of the paper.
-/

namespace OMA.S_arxiv_2308_09652

open PowerSeries

/-- z^2 times the right-hand side: 1 - Σ_{m ≥ 2} (B_m/m) z^m/(m-2)!. -/
noncomputable def rhsTimesZsq : PowerSeries ℚ :=
  mk fun k => if k = 0 then 1 else if k = 1 then 0
    else -(bernoulli k / k) / ((k - 2).factorial : ℚ)

theorem main : (X : PowerSeries ℚ) ^ 2 * exp ℚ = (1 - exp ℚ) ^ 2 * rhsTimesZsq := by
  sorry

end OMA.S_arxiv_2308_09652
