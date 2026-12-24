import Mathlib

/-!
# Asymptotic Euler characteristic of orbifold jet differentials (`prop:chi`)

Source: https://arxiv.org/abs/1803.10716
Proposition `prop:chi` (Section 2, Green-Griffiths asymptotic of `chi_k(pi, Delta)`).

Given a stabilization index `i : Nat` and sequences `S : Nat -> Nat -> A` of Segre-class
coefficients (with `S p 0 = 1` and `S p = sInf` for all `p > i`) in a normed commutative
`R`-algebra `A` (representing the cohomology ring of `X`, where `sInf 1 = -c_1(Omega_{pi, Delta^{(infty)}})`),
define
`chiK S n k = (-1)^n * [t^n] prod_{p=1}^k (sum_{q=0}^n p^{-q} S(p, q) t^q)`.
Then for every `n >= 1`, there exists `C >= 0` such that for all `k >= max i 2`,
`||chiK S n k - ((log k)^n / n!) • (-sInf 1)^n|| <= C * (log k)^(n - 1)`.

Note: this formalizes the algebraic-analytic core of Proposition `prop:chi` over an arbitrary
normed commutative `R`-algebra `A`; it does not formalize orbifold pairs, adapted coverings,
or the Green-Griffiths jet filtration that produce the Segre classes `S p q`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1803_10716

/-- The degree-`n` truncated weighted Segre polynomial `∑_{q=0}^n p^{-q} s(q) X^q`. -/
noncomputable def segreTerm {A : Type*} [CommRing A] [Algebra ℝ A]
    (s : ℕ → A) (n p : ℕ) : Polynomial A :=
  ∑ q ∈ Finset.range (n + 1), Polynomial.C ((p : ℝ)⁻¹ ^ q • s q) * Polynomial.X ^ q

/-- The normalized leading coefficient `χ_k` of the Euler characteristic of jet differentials:
`(-1)^n` times the degree-`n` coefficient of `∏_{p=1}^k segreTerm (S p) n p`. -/
noncomputable def chiK {A : Type*} [CommRing A] [Algebra ℝ A]
    (S : ℕ → ℕ → A) (n k : ℕ) : A :=
  (-1 : A) ^ n * (∏ p ∈ Finset.Icc 1 k, segreTerm (S p) n p).coeff n

/-- Proposition `prop:chi` of arXiv:1803.10716: for `n ≥ 1` and Segre-class sequences
stabilizing to `sInf` for `p > i`, `χ_k = ((log k)^n / n!) • (-sInf 1)^n + O((log k)^(n - 1))`. -/
theorem main :
    ∀ (A : Type*) [NormedCommRing A] [NormedAlgebra ℝ A]
      (n : ℕ), 1 ≤ n →
      ∀ (i : ℕ) (S : ℕ → ℕ → A) (sInf : ℕ → A),
        (∀ p : ℕ, S p 0 = 1) →
        sInf 0 = 1 →
        (∀ p : ℕ, i < p → S p = sInf) →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ k : ℕ, max i 2 ≤ k →
            ‖chiK S n k - ((Real.log (k : ℝ)) ^ n / (Nat.factorial n : ℝ)) • (-sInf 1) ^ n‖ ≤
              C * (Real.log (k : ℝ)) ^ (n - 1) := by
  sorry

end OMA.S_arxiv_1803_10716
