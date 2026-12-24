import Mathlib

/-!
# Relative Zariski Decomposition and Comparison Lemma (arXiv:2101.05338, Section 6)

Source: https://arxiv.org/abs/2101.05338
Paper: Newton-Okounkov bodies and Picard numbers on surfaces
Claims formalized: Section 6 Definition (existence and uniqueness of the relative Zariski
decomposition `D = P_N + N_N` with respect to a negative definite curve configuration
`N = {E_1, ..., E_k}`) and Lemma `\ref{lem:relzariski-vs-zariski-decomp}` (`N_N ≤ N` when
`D = P + N` is a Zariski decomposition of a pseudo-effective divisor `D`).

Conventions mapped to Mathlib:
- The intersection matrix of the distinct reduced irreducible curves `E_1, ..., E_k` is a
  symmetric rational matrix `A : Matrix (Fin k) (Fin k) ℚ` satisfying `hSymm : A.IsSymm`,
  negative definiteness `hNeg : ∀ v : Fin k → ℚ, v ≠ 0 → ∑ i, ∑ j, v i * A i j * v j < 0`
  (equivalent to `(-A).PosDef` over `ℝ` for symmetric rational `A`), and nonnegative
  off-diagonal intersections `hOff : ∀ i j, i ≠ j → 0 ≤ A i j`.
- The vector `d : Fin k → ℚ` records the intersection numbers `d i = D · E_i`.
- A relative Zariski negative part `a : Fin k → ℚ` satisfies `∀ i, 0 ≤ a i`,
  `∀ i, 0 ≤ d i - ∑ j, A i j * a j` (i.e. `(D - N_N) · E_i ≥ 0`), and
  `∀ i, 0 < a i → d i - ∑ j, A i j * a j = 0` (i.e. `(D - N_N) · E_i = 0` whenever `a_i > 0`).
- In the comparison part (Lemma `lem:relzariski-vs-zariski-decomp`), `N = ∑ b_i E_i + N'` where
  `b : Fin k → ℝ` satisfies `∀ i, 0 ≤ b i`, `r : Fin k → ℝ` records the nonnegative
  intersections `r i = N' · E_i ≥ 0` with the part `N'` supported outside `{E_1, ..., E_k}`,
  and `0 ≤ (d i : ℝ) - ∑ j, (A i j : ℝ) * b j - r i` expresses nefness `P · E_i ≥ 0`.
  We conclude `(a i : ℝ) ≤ b i` for all `i`, which holds for both `ℚ`- and `ℝ`-divisors `N`.
- We also record the orthogonality `∑ i, a i * (d i - ∑ j, A i j * a j) = 0`.

Not stated: We do not formalize the algebraic geometry of smooth projective surfaces,
Newton-Okounkov bodies, Zariski's existence theorem for the global decomposition `D = P + N`,
Lemma `lem:relzariski-p-positive-then-big` (which requires Riemann-Roch), or the main
vertex-bound theorems of the paper.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2101_05338

/-- Predicate expressing that `N_N = ∑ a_i E_i` is the negative part of a relative Zariski
decomposition with respect to intersection matrix `A` and intersection vector `d i = D · E_i`. -/
def IsRelZariskiNeg {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) (d a : Fin k → ℚ) : Prop :=
  (∀ i : Fin k, 0 ≤ a i) ∧
  (∀ i : Fin k, 0 ≤ d i - ∑ j : Fin k, A i j * a j) ∧
  (∀ i : Fin k, 0 < a i → d i - ∑ j : Fin k, A i j * a j = 0)

theorem main :
    ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℚ) (d : Fin k → ℚ),
      A.IsSymm →
      (∀ v : Fin k → ℚ, v ≠ 0 → ∑ i : Fin k, ∑ j : Fin k, v i * A i j * v j < 0) →
      (∀ i j : Fin k, i ≠ j → 0 ≤ A i j) →
      (∃! a : Fin k → ℚ, IsRelZariskiNeg A d a) ∧
      (∀ a : Fin k → ℚ, IsRelZariskiNeg A d a →
        (∑ i : Fin k, a i * (d i - ∑ j : Fin k, A i j * a j) = 0) ∧
        (∀ b r : Fin k → ℝ,
          (∀ i : Fin k, 0 ≤ b i) →
          (∀ i : Fin k, 0 ≤ r i) →
          (∀ i : Fin k, 0 ≤ (d i : ℝ) - ∑ j : Fin k, (A i j : ℝ) * b j - r i) →
          ∀ i : Fin k, (a i : ℝ) ≤ b i)) := by
  sorry

end OMA.S_arxiv_2101_05338
