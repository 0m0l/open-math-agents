import OMAReductions.R_wp_grothendieck_katz_p_curvature_conjecture_R1

namespace OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R1

open Filter NumberField OMA.S_wp_grothendieck_katz_p_curvature_conjecture

/-- Rank-two (`2 × 2`) linear ordinary differential systems over number fields with vanishing
`p`-curvature at almost all primes have a full algebraic fundamental matrix. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (D₀ : Derivation K (RatFunc K) (RatFunc K)),
    (∀ f : RatFunc K, D₀ f = rationalDerivative f) →
    ∀ (num : Matrix (Fin 2) (Fin 2) (Polynomial (𝓞 K))) (den : Polynomial (𝓞 K)),
      num ≠ 0 → den ≠ 0 →
      systemMatrix (algebraMap (𝓞 K) K) num den ≠ 0 →
      (∀ᶠ v in cofinite, goodAt num den v) →
      algebraicSolutions (systemMatrix (algebraMap (𝓞 K) K) num den)

/-- Higher-rank (`n ≥ 3`) linear ordinary differential systems over number fields with vanishing
`p`-curvature at almost all primes have a full algebraic fundamental matrix. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (D₀ : Derivation K (RatFunc K) (RatFunc K)),
    (∀ f : RatFunc K, D₀ f = rationalDerivative f) →
    ∀ (n : ℕ), 3 ≤ n →
      ∀ (num : Matrix (Fin n) (Fin n) (Polynomial (𝓞 K))) (den : Polynomial (𝓞 K)),
        num ≠ 0 → den ≠ 0 →
        systemMatrix (algebraMap (𝓞 K) K) num den ≠ 0 →
        (∀ᶠ v in cofinite, goodAt num den v) →
        algebraicSolutions (systemMatrix (algebraMap (𝓞 K) K) num den)

theorem main : H1 → H2 → OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1.H2 := by
  intro hRank2 hHigh K _ _ D₀ hD₀ n hn2 num den hnum hden hsys hgood
  by_cases hn : n = 2
  · subst hn
    exact hRank2 K D₀ hD₀ num den hnum hden hsys hgood
  · exact hHigh K D₀ hD₀ n (by omega) num den hnum hden hsys hgood

end OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1_H2_R1
