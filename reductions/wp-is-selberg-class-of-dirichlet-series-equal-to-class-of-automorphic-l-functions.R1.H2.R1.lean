import OMAReductions.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1

namespace OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H2_R1

open IsDedekindDomain NumberField
open OMA.S_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions

/-- Single automorphic factor (`m = 1`): every unitary cuspidal automorphic `L`-function on
`GL_n(𝔸_ℚ)` belongs to the Selberg class (Generalized Ramanujan / Selberg membership). -/
def H1 : Prop :=
  ∀ (n : Fin 1 → ℕ) (φ : (i : Fin 1) → GLA ℚ (n i) → ℂ)
    (ω : Fin 1 → (Adeles ℚ)ˣ → ℂ), (∀ i, IsAutomorphicFactor (n i) (φ i) (ω i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (c : Fin 1 → HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ),
      (∀ i v, v ∉ S → IsSphericalHeckeEigenformAt (φ i) v (c i v)) →
      ∃ a : ℕ → ℂ, IsSelbergClass a ∧ EulerFactorsAgree a n c S

/-- Multi-factor products (`m ≥ 2`): every product of `m ≥ 2` unitary cuspidal automorphic
`L`-functions belongs to the Selberg class. -/
def H2 : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (n : Fin m → ℕ) (φ : (i : Fin m) → GLA ℚ (n i) → ℂ)
    (ω : Fin m → (Adeles ℚ)ˣ → ℂ), (∀ i, IsAutomorphicFactor (n i) (φ i) (ω i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (c : Fin m → HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ),
      (∀ i v, v ∉ S → IsSphericalHeckeEigenformAt (φ i) v (c i v)) →
      ∃ a : ℕ → ℂ, IsSelbergClass a ∧ EulerFactorsAgree a n c S

theorem main : H1 → H2 →
    OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1.H2 := by
  intro hSingle hProd m hm1 n φ ω hfac S c hsph
  by_cases hm : m = 1
  · subst hm
    exact hSingle n φ ω hfac S c hsph
  · exact hProd m (by omega) n φ ω hfac S c hsph

end OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H2_R1
