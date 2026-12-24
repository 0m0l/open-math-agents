import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1` of the frequency-localized
interaction Morawetz upper bound `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1`
(Killip-Visan 2012, Theorem 5.1 / Section 5).
Credit: @ssydyc2

- `H1` (Long-time Strichartz estimate, shared identically with the rapid frequency cascade branch):
  coupled Besov `A(2^n)` and maximal `Atilde_8(2^n)` bounds `<= C_L * (1 + (2^n)^3 * ∫ N^(-1))`.
- `H2` (Double-Duhamel local mass bound on balls, Killip-Visan Prop 3.2 and Cor 5.2): from `A` and
  `Atilde_8`, `∫_a^b sup_x ∫_{|y-x| <= ρ} |P_{>2^n} u|^2 <= C_DD * ρ * ((2^n)^(-3) + K)`.
- `H3` (Frequency-localized interaction Morawetz core, Killip-Visan Section 5): from `A` and the
  local mass bound, derives the `L^4` upper bound for `Phi (c_f * N₀) u`.
- `H4` (Energy conservation for local Schwartz solutions of 3D energy-critical defocusing NLS).
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

open MeasureTheory Set FourierTransform NLSCritical

/-- Long-time Strichartz estimate (Killip-Visan 2012, Theorem 4.1). -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  let φ : R3 → ℝ := fun ξ => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let Pdy : ℤ → (R3 → ℂ) → R3 → ℂ := fun k g => fourierInv (fun ξ =>
    ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∀ E > (0 : ℝ), ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) →
    ∃ η_L > (0 : ℝ), ∃ C_L > (0 : ℝ),
      ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l,
        ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
        ∀ N : ℝ → ℝ, ContinuousOn N (Icc a b) → ∀ N₀ > (0 : ℝ), (∀ t ∈ Icc a b, N₀ ≤ N t) →
          (4 / 5) * E ≤ energy (s.u 0) → energy (s.u 0) ≤ (6 / 5) * E →
          (∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) →
          (∀ η ≥ η_L, ∀ t ∈ Icc a b, ∃ x : R3,
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (e j)‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
          ∀ n : ℤ,
            (∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
              ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b,
                (∫ y : R3, ‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
                C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc a b, (N t)⁻¹)) ∧
            (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ k ∈ S, n ≤ k) →
              ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc a b,
                S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
                  (∫ y : R3, ‖Pdy k (s.u t) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤
                C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc a b, (N t)⁻¹))

/-- Double-Duhamel local mass bound on balls (Killip-Visan 2012, Prop 3.2 and Cor 5.2). -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  let φ : R3 → ℝ := fun ξ => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let Pdy : ℤ → (R3 → ℂ) → R3 → ℂ := fun k g => fourierInv (fun ξ =>
    ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  let Pgt : ℤ → (R3 → ℂ) → R3 → ℂ := fun n g => fourierInv (fun ξ =>
    ((1 - φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∀ E > (0 : ℝ), ∀ C_L > (0 : ℝ), ∃ C_DD > (0 : ℝ),
    ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
    ∀ K ≥ (0 : ℝ), energy (s.u 0) ≤ (6 / 5) * E →
    (∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) →
    ∀ n : ℤ,
      (∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
        ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b,
          (∫ y : R3, ‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
          C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) →
      (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ k ∈ S, n + 1 ≤ k) →
        ((2 : ℝ) ^ (n + 1)) ^ 3 * ∫ t in Icc a b,
          S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
            (∫ y : R3, ‖Pdy k (s.u t) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤
          C_L * (1 + ((2 : ℝ) ^ (n + 1)) ^ 3 * K)) →
      ∀ ρ > (0 : ℝ), ρ ≤ ((2 : ℝ) ^ n)⁻¹ →
        ∫ t in Icc a b, (⨆ x : R3, ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖Pgt n (s.u t) y‖ ^ 2) ≤
          C_DD * ρ * (((2 : ℝ) ^ n) ^ (-3 : ℤ) + K)

/-- Frequency-localized interaction Morawetz upper bound from LTS and local mass (Killip-Visan Sec 5). -/
def H3 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  let Phi : ℝ → (R3 → ℂ) → R3 → ℂ := fun M g => fourierInv (fun ξ =>
    ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * fourier g ξ)
  let φ : R3 → ℝ := fun ξ => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let Pdy : ℤ → (R3 → ℂ) → R3 → ℂ := fun k g => fourierInv (fun ξ =>
    ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  let Pgt : ℤ → (R3 → ℂ) → R3 → ℂ := fun n g => fourierInv (fun ξ =>
    ((1 - φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∀ E > (0 : ℝ), ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) →
    ∀ δ > (0 : ℝ), ∀ c_max > (0 : ℝ), ∀ C_L > (0 : ℝ), ∀ C_DD > (0 : ℝ),
      ∃ η_IM > (0 : ℝ), ∃ c_f > (0 : ℝ), c_f ≤ c_max ∧ ∃ C_IM > (0 : ℝ),
        ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
        ∀ N : ℝ → ℝ, ContinuousOn N (Icc a b) → ∀ N₀ > (0 : ℝ), (∀ t ∈ Icc a b, N₀ ≤ N t) →
          let K := ∫ t in Icc a b, (N t)⁻¹
          (4 / 5) * E ≤ energy (s.u 0) → energy (s.u 0) ≤ (6 / 5) * E →
          (∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) →
          (∀ η ≥ η_IM, ∀ t ∈ Icc a b, ∃ x : R3,
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (e j)‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
          (∀ n : ℤ, ∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
            ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b,
              (∫ y : R3, ‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
              C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) →
          (∀ n : ℤ, ∀ ρ > (0 : ℝ), ρ ≤ ((2 : ℝ) ^ n)⁻¹ →
            ∫ t in Icc a b, (⨆ x : R3, ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖Pgt n (s.u t) y‖ ^ 2) ≤
              C_DD * ρ * (((2 : ℝ) ^ n) ^ (-3 : ℤ) + K)) →
          N₀ ^ 3 * ∫ t in Icc a b, ∫ x : R3, ‖Phi (c_f * N₀) (s.u t) x‖ ^ 4 ≤ C_IM + δ * (N₀ ^ 3 * K)

/-- Energy conservation for local Schwartz solutions of 3D energy-critical defocusing NLS. -/
def H4 : Prop :=
  ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 E hE R hR δ hδ c_max hc_max
  obtain ⟨η_L, hη_L, C_L, hC_L, hlts⟩ := h1 E hE R hR
  obtain ⟨C_DD, hC_DD, hdd⟩ := h2 E hE C_L hC_L
  obtain ⟨η_IM, hη_IM, c_f, hcf_pos, hcf_le, C_IM, hC_IM, him⟩ :=
    h3 E hE R hR δ hδ c_max hc_max C_L hC_L C_DD hC_DD
  refine ⟨min η_L η_IM, lt_min hη_L hη_IM, c_f, hcf_pos, hcf_le, C_IM, hC_IM, ?_⟩
  intro l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi htight
  have hEcon : ∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0) := fun t ht => h4 l hl s t ht
  have htight_L : ∀ η ≥ η_L, ∀ t ∈ Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
      (∫ y in {y | R η / N t ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η) :=
    fun η hη t ht => htight η (le_trans (min_le_left _ _) hη) t ht
  have htight_IM : ∀ η ≥ η_IM, ∀ t ∈ Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
      (∫ y in {y | R η / N t ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η) :=
    fun η hη t ht => htight η (le_trans (min_le_right _ _) hη) t ht
  have hK_nonneg : 0 ≤ ∫ t in Icc a b, (N t)⁻¹ :=
    setIntegral_nonneg measurableSet_Icc (fun t ht => inv_nonneg.mpr (hN₀.le.trans (hN_ge t ht)))
  have hlts_all := hlts l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi hEcon htight_L
  have hdd_all : ∀ n : ℤ, ∀ ρ > (0 : ℝ), ρ ≤ ((2 : ℝ) ^ n)⁻¹ →
      ∫ t in Icc a b, (⨆ x : EuclideanSpace ℝ (Fin 3), ∫ y in {y : EuclideanSpace ℝ (Fin 3) | ‖y - x‖ ≤ ρ},
        ‖fourierInv (fun ξ =>
          ((1 - Real.smoothTransition ((4 - ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
            fourier (s.u t) ξ) y‖ ^ 2) ≤
      C_DD * ρ * (((2 : ℝ) ^ n) ^ (-3 : ℤ) + ∫ t in Icc a b, (N t)⁻¹) := fun n ρ hρ hρ_le =>
    hdd l hl s a b ha hab hb (∫ t in Icc a b, (N t)⁻¹) hK_nonneg hE_hi hEcon n
      (hlts_all n).1 (hlts_all (n + 1)).2 ρ hρ hρ_le
  exact him l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi hEcon htight_IM
    (fun n => (hlts_all n).1) hdd_all

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
