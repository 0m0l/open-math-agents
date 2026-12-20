import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1` of the soliton / slow-cascade
exclusion step `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3` for the 3D energy-critical
defocusing NLS (Killip-Visan 2012, Theorem 5.1).
Credit: @ssydyc2

- `H1` (Frequency-localized interaction Morawetz upper bound via long-time Strichartz): for the
  Gaussian high-frequency projection `u_hi(M, t) = F^{-1}((1 - exp(-|xi|^2 / M^2)) F(u t))` at
  scale `M = c_f * N₀`, the scale-invariant spacetime `L^4` integral `N₀^3 * ∫_a^b ∫ |u_hi|^4` is
  bounded by `C_IM + δ * (N₀^3 * ∫_a^b N(t)^{-1})`.
- `H2` (Pointwise high-frequency `L^4` lower bound from simultaneous tightness): for small
  cutoff ratio `c_f <= c_0`, simultaneous tightness and energy `>= (4/5) * E` yield
  `c_lb * ∫_a^b N(t)^{-1} <= ∫_a^b ∫ |u_hi|^4`.
- `main`: combines `H1` with `δ = c_lb / 2` and `H2` to bound `N₀^3 * ∫_a^b N(t)^{-1} <= 2 * C_IM / c_lb`,
  contradicting arbitrarily large `K`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1

open MeasureTheory Set

/-- Frequency-localized interaction Morawetz upper bound via long-time Strichartz. -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let Phi : ℝ → (R3 → ℂ) → R3 → ℂ := fun M g => FourierTransform.fourierInv (fun ξ =>
    ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier g ξ)
  ∀ E : ℝ, 0 < E → ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) →
    ∀ δ > (0 : ℝ), ∀ c_max > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∃ c_f > (0 : ℝ), c_f ≤ c_max ∧ ∃ C_IM > (0 : ℝ),
      ∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
        ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
        ∀ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) → ∀ N₀ > (0 : ℝ), (∀ t ∈ Set.Icc a b, N₀ ≤ N t) →
          (4 / 5) * E ≤ NLSCritical.energy (s.u 0) → NLSCritical.energy (s.u 0) ≤ (6 / 5) * E →
          (∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : R3,
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
          N₀ ^ 3 * ∫ t in Set.Icc a b, ∫ x : R3, ‖Phi (c_f * N₀) (s.u t) x‖ ^ 4 ≤
            C_IM + δ * (N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹)

/-- High-frequency `L^4` lower bound from simultaneous spatial and frequency tightness. -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let Phi : ℝ → (R3 → ℂ) → R3 → ℂ := fun M g => FourierTransform.fourierInv (fun ξ =>
    ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier g ξ)
  ∀ E : ℝ, 0 < E → ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) →
    ∃ η₁ > (0 : ℝ), ∃ c_0 > (0 : ℝ), ∃ c_lb > (0 : ℝ),
      ∀ c_f : ℝ, 0 < c_f → c_f ≤ c_0 →
      ∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
        ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
        ∀ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) → ∀ N₀ > (0 : ℝ), (∀ t ∈ Set.Icc a b, N₀ ≤ N t) →
          (4 / 5) * E ≤ NLSCritical.energy (s.u 0) → NLSCritical.energy (s.u 0) ≤ (6 / 5) * E →
          (∀ η ≥ η₁, ∀ t ∈ Set.Icc a b, ∃ x : R3,
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
          c_lb * (∫ t in Set.Icc a b, (N t)⁻¹) ≤ ∫ t in Set.Icc a b, ∫ x : R3, ‖Phi (c_f * N₀) (s.u t) x‖ ^ 4

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 E hE R hR hfam
  obtain ⟨η₁, hη₁, c_0, hc_0, c_lb, hc_lb, hlb⟩ := h2 E hE R hR
  obtain ⟨η₀, hη₀, c_f, hc_f_pos, hc_f_le, C_IM, hC_IM, him⟩ := h1 E hE R hR (c_lb / 2) (by positivity) c_0 hc_0
  set η_min : ℝ := min η₀ η₁
  have hη_min : 0 < η_min := lt_min hη₀ hη₁
  set K : ℝ := (2 * C_IM + 1) / c_lb
  obtain ⟨l, hl, s, a, b, ha, hab, hb, N, hN_cont, N₀, hN₀, hN_ge, hE_lo, hE_hi, hK, htight⟩ := hfam η_min hη_min K
  have htight0 : ∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
      (∫ y in {y | R η / N t ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η) :=
    fun η hη t ht => htight η (le_trans (min_le_left _ _) hη) t ht
  have htight1 : ∀ η ≥ η₁, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
      (∫ y in {y | R η / N t ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η) :=
    fun η hη t ht => htight η (le_trans (min_le_right _ _) hη) t ht
  have hup := him l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi htight0
  have hlo := hlb c_f hc_f_pos hc_f_le l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi htight1
  have hlo' : c_lb * (N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹) ≤
      N₀ ^ 3 * ∫ t in Set.Icc a b, ∫ x : EuclideanSpace ℝ (Fin 3),
        ‖FourierTransform.fourierInv (fun ξ =>
          ((1 - Real.exp (-(‖ξ‖ ^ 2 / (c_f * N₀) ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (s.u t) ξ) x‖ ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ N₀ ^ 3)
    linarith
  dsimp only at hup
  have hK_mul : (c_lb / 2) * K = C_IM + 1 / 2 := by dsimp only [K]; field_simp [hc_lb.ne']
  have hK_le : (c_lb / 2) * K ≤ (c_lb / 2) * (N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  linarith

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1
