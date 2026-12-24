import Mathlib

/-!
# Irrationality exponents in the middle-third Cantor set

Source: https://arxiv.org/abs/2402.18395 (Conjecture 1.6, for K the middle-third Cantor set; this
is the conjecture as Bugeaud and Durand originally made it, Conjecture 1 of
https://arxiv.org/abs/1305.6501, J. Eur. Math. Soc. 18 (2016), 1233-1272)

Let C = {∑_{n ≥ 1} a_n 3^(-n) : a_n ∈ {0, 2}} be the middle-third Cantor set and put
δ = log 2 / log 3, the Hausdorff dimension of C. For an irrational real number x, its
irrationality exponent μ(x) is the supremum of the real numbers s > 0 for which
|x - p/q| < q^(-s) holds for infinitely many coprime pairs (p, q) ∈ ℤ × ℤ_{>0}.
Conjecture (Bugeaud and Durand): for every real t ≥ 2, the set E_t = {x ∈ C \ ℚ : μ(x) ≥ t}
of points of C whose irrationality exponent is at least t has Hausdorff dimension
dim_H E_t = max{δ/t, δ + 2/t - 1}.
In arXiv:2402.18395 this reads dim_H(W_ℝ(α) ∩ K) = max{2/α + κ - 1, κ/α} for α ≥ 2, where
κ = dim_H K and W_ℝ(α) is the set of real x with |x - p/q| < q^(-α) for infinitely many
(p, q) ∈ ℤ × ℕ.

Conventions:
- C is Mathlib's cantorSet (the intersection of the pre-Cantor sets, each step removing open
  middle thirds). Mathlib's theorem cantorSet_eq_zero_two_ofDigits shows that it is exactly the
  set of sums ∑_{i ≥ 0} a_i / 3^(i+1) with all digits a_i ∈ {0, 2}, which is the source's C
  (digit index shifted by one).
- μ is irrationalityExponent, valued in EReal since μ(x) may be +∞ (Liouville numbers): the
  supremum in EReal of the reals s > 0 such that the set of pairs (p, q) : ℤ × ℤ with 0 < q,
  Int.gcd p q = 1 and |x - p / q| < q ^ (-s) (real power of a positive base) is infinite. It is
  only evaluated at irrational x, as in the source.
- x ∈ C \ ℚ is x ∈ cantorSet ∧ Irrational x, and μ(x) ≥ t is (t : EReal) ≤ irrationalityExponent x
  (non-strict: points whose exponent is at least t, as in the problem and in Bugeaud and Durand).
- δ is Real.log 2 / Real.log 3 (natural logarithms of positive numbers, so no junk values).
- dim_H is Mathlib's dimH (valued in ℝ≥0∞) for the usual metric on ℝ. The right side is
  ENNReal.ofReal of the real number max (δ / t) (δ + 2 / t - 1), which is positive for t ≥ 2,
  so ofReal does not truncate it.
- The problem asks to prove or disprove the formula, which both papers state as a conjecture;
  main states the conjectured equality, for every real t ≥ 2.
- Equivalent forms: for irrational x, dropping coprimality or also allowing s ≤ 0 does not change
  μ(x), which is at least 2 by Dirichlet's theorem (Bugeaud and Durand take the supremum over all
  real exponents and all pairs in ℤ × ℕ). For the form with W_ℝ(α): W_ℝ(α) ∩ C lies in E_α up to
  rational points, and E_α lies in W_ℝ(s) ∩ C for every s < α; since the formula is continuous in
  α, the two forms agree as claims for all exponents ≥ 2.

Not stated here: the generalisation in Conjecture 1.6 of arXiv:2402.18395 from the middle-third
Cantor set to arbitrary missing-digit sets K_{b,D}.

Credit: @cenyejinxi
-/

namespace OMA.S_bugeaud_durand_cantor_irrationality_exponents

/-- δ = log 2 / log 3, the Hausdorff dimension of the middle-third Cantor set. -/
noncomputable def δ : ℝ := Real.log 2 / Real.log 3

/-- The irrationality exponent μ(x): the supremum, in `EReal`, of the reals `s > 0` such that
`|x - p / q| < q ^ (-s)` for infinitely many coprime pairs `(p, q) ∈ ℤ × ℤ` with `q > 0`. -/
noncomputable def irrationalityExponent (x : ℝ) : EReal :=
  sSup (((↑) : ℝ → EReal) '' {s : ℝ | 0 < s ∧
    {pq : ℤ × ℤ | 0 < pq.2 ∧ Int.gcd pq.1 pq.2 = 1 ∧
      |x - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-s)}.Infinite})

/-- Bugeaud and Durand: for every real `t ≥ 2`, the set of irrational points of the middle-third
Cantor set with irrationality exponent at least `t` has Hausdorff dimension
`max (δ / t) (δ + 2 / t - 1)`. -/
theorem main : ∀ t : ℝ, 2 ≤ t →
    dimH {x : ℝ | x ∈ cantorSet ∧ Irrational x ∧ (t : EReal) ≤ irrationalityExponent x} =
      ENNReal.ofReal (max (δ / t) (δ + 2 / t - 1)) := by
  sorry

end OMA.S_bugeaud_durand_cantor_irrationality_exponents
