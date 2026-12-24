import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1` of the rapid frequency cascade
exclusion step `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4` for the 3D energy-critical
defocusing NLS (Killip-Visan 2012, Theorem 4.1).
Credit: @ssydyc2

- `H1` (High-frequency mass vanishing for rapid frequency cascades via long-time Strichartz and
  negative regularity): under `N >= N₀`, `N₀^3 * ∫_a^b N^{-1} <= K₁`, and arbitrarily large
  two-sided scale-invariant time `∫ N^2`, the frequency-truncated `L^2` mass
  `N₀^2 * ∫_{|ξ| >= c_cut * N₀} |F(u t₀)(ξ)|^2` is arbitrarily small.
- `H2` (High-frequency mass lower bound at `t₀` where `N t₀ <= e * N₀`): energy conservation,
  Sobolev kinetic lower bound, and frequency tightness at `t₀` imply a positive lower bound
  `c_lb <= N₀^2 * ∫_{|ξ| >= c_cut * N₀} |F(u t₀)(ξ)|^2`.
- `main`: contradicts `H1` with `δ = c_lb / 2` against `H2`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1

open MeasureTheory Set

/-- High-frequency `L^2` mass vanishing at `t₀` for rapid frequency cascades. -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  ∀ E : ℝ, 0 < E → ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) → ∀ K₁ > (0 : ℝ),
    ∀ c_cut > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∃ L₀ > (0 : ℝ),
      ∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
        ∀ a t₀ b : ℝ, -l ≤ a → a < t₀ → t₀ < b → b ≤ l →
        ∀ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) → ∀ N₀ > (0 : ℝ), (∀ t ∈ Set.Icc a b, N₀ ≤ N t) →
          (4 / 5) * E ≤ NLSCritical.energy (s.u 0) → NLSCritical.energy (s.u 0) ≤ (6 / 5) * E →
          N t₀ ≤ Real.exp 1 * N₀ →
          L₀ ≤ ∫ t in Set.Icc a t₀, N t ^ 2 → L₀ ≤ ∫ t in Set.Icc t₀ b, N t ^ 2 →
          N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹ ≤ K₁ →
          (∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : R3,
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
          N₀ ^ 2 * ∫ ξ in {ξ : R3 | c_cut * N₀ ≤ ‖ξ‖}, ‖FourierTransform.fourier (s.u t₀) ξ‖ ^ 2 ≤ δ

/-- Positive high-frequency `L^2` mass lower bound at `t₀` where `N t₀ <= e * N₀`. -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  ∀ E : ℝ, 0 < E → ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) →
    ∃ η₁ > (0 : ℝ), ∃ c_cut > (0 : ℝ), ∃ c_lb > (0 : ℝ),
      ∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
        ∀ t₀ ∈ Set.Icc (-l) l, ∀ N₀ Nt₀ : ℝ, 0 < N₀ → N₀ ≤ Nt₀ → Nt₀ ≤ Real.exp 1 * N₀ →
          (4 / 5) * E ≤ NLSCritical.energy (s.u 0) →
          (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ Nt₀ / R η₁ ∨ R η₁ * Nt₀ ≤ ‖ξ‖},
            ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t₀) ξ‖ ^ 2 ≤ η₁) →
          c_lb ≤ N₀ ^ 2 * ∫ ξ in {ξ : R3 | c_cut * N₀ ≤ ‖ξ‖}, ‖FourierTransform.fourier (s.u t₀) ξ‖ ^ 2

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 E hE R hR K₁ hK₁ hfam
  obtain ⟨η₁, hη₁, c_cut, hc_cut, c_lb, hc_lb, hlb⟩ := h2 E hE R hR
  obtain ⟨η₀, hη₀, L₀, hL₀, hvan⟩ := h1 E hE R hR K₁ hK₁ c_cut hc_cut (c_lb / 2) (by positivity)
  set η_min : ℝ := min η₀ η₁
  have hη_min : 0 < η_min := lt_min hη₀ hη₁
  obtain ⟨l, hl, s, a, t₀, b, ha, hat₀, ht₀b, hb, N, hN_cont, N₀, hN₀, hN_ge, hE_lo, hE_hi,
    hNt₀, hL_left, hL_right, hK_le, htight⟩ := hfam η_min hη_min L₀
  have ht₀_ab : t₀ ∈ Set.Icc a b := ⟨hat₀.le, ht₀b.le⟩
  have ht₀_l : t₀ ∈ Set.Icc (-l) l := ⟨ha.trans hat₀.le, ht₀b.le.trans hb⟩
  have htight0 : ∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
      (∫ y in {y | R η / N t ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η) :=
    fun η hη t ht => htight η (le_trans (min_le_left _ _) hη) t ht
  obtain ⟨_, _, hfreq1⟩ := htight η₁ (min_le_right _ _) t₀ ht₀_ab
  have hup := hvan l hl s a t₀ b ha hat₀ ht₀b hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi hNt₀ hL_left hL_right hK_le htight0
  have hlo := hlb l hl s t₀ ht₀_l N₀ (N t₀) hN₀ (hN_ge t₀ ht₀_ab) hNt₀ hE_lo hfreq1
  linarith

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1
