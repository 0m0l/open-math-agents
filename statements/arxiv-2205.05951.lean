import Mathlib

/-!
# A geometric realization of the center of the small quantum group

Source: Roman Bezrukavnikov, Pablo Boixeda Alvarez, Peng Shan, Eric Vasserot,
*A geometric realization of the center of the small quantum group*, the Remark labelled
rem:LQ following Theorem prop:formula (Theorem C of the introduction).
https://arxiv.org/abs/2205.05951
Credit: @pankajarm

What is stated: the displayed evaluation in that Remark. For G = PSL_{r+1} (rank r, Weyl
group of order |W| = (r+1)!, exponents e_i = i for i = 1, ..., r, Coxeter number h = r + 1),
the right side of formula (eq:dim),
(1/|W|) ∏_{i=1}^r ((h+1)ℓ - h + e_i), equals (1/(r+1)!) ∏_{i=1}^r ((h+1)ℓ - i), and this
equals (1/((h+1)ℓ)) binom((h+1)ℓ, h), the conjectured dimension of the center from LQ2.
Reading choices: the type A data are substituted (h = r + 1, |W| = (r+1)!, e_i = i); the
identity is stated over ℚ for all natural r and all ℓ ≥ 1 (the paper takes ℓ odd and larger
than h, which is not needed for the identity).
Asks left out: the geometric content of Theorem prop:formula itself.
How it is settled: proved by reindexing the product and the descending factorial formula
for binomial coefficients, in the proof file.
-/

namespace OMA.S_arxiv_2205_05951

theorem main : ∀ r ℓ : ℕ, 0 < ℓ →
    (1 / ((r + 1).factorial : ℚ)) *
        ∏ i ∈ Finset.Icc 1 r, ((((r : ℚ) + 1) + 1) * ℓ - ((r : ℚ) + 1) + (i : ℚ))
      = (1 / ((r + 1).factorial : ℚ)) * ∏ i ∈ Finset.Icc 1 r, ((((r : ℚ) + 1) + 1) * ℓ - (i : ℚ)) ∧
    (1 / ((r + 1).factorial : ℚ)) * ∏ i ∈ Finset.Icc 1 r, ((((r : ℚ) + 1) + 1) * ℓ - (i : ℚ))
      = (1 / ((((r : ℚ) + 1) + 1) * ℓ)) * ((Nat.choose ((r + 1 + 1) * ℓ) (r + 1) : ℕ) : ℚ) := by
  sorry

end OMA.S_arxiv_2205_05951
