import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2.R1` of the double-Duhamel
local mass bound on balls `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2`
(Killip-Visan 2012, Proposition 3.2 at `q = ∞` and Corollary 5.2 eq. (5.9)).
Credit: @ssydyc2

- `H1` (Double-Duhamel local mass estimate, Killip-Visan Proposition 3.2 at `q = ∞`): given any
  decomposition `P_{>2^n}(|u|^4 u) = F + G`, bounds `∫_a^b sup_x ∫_{|y-x|<=ρ} |P_{>2^n} u|^2`
  by `C_P * (ρ^2 * (||P_{>2^n} u(a)||_{L^2}^2 + ||P_{>2^n} u(b)||_{L^2}^2 + ||G||_{L^2 L^{6/5}}^2) + ρ * ||F||_{L^2 L^1}^2)`.
- `H2` (Corollary 5.2 nonlinear frequency decomposition and high-frequency energy bound): from
  energy conservation and the LTS bounds `A(2^n)` and `Atilde_8(2^{n+1})`, constructs `F` and
  `G = P_{>2^n}(|u|^4 u) - F` satisfying the exact bounds needed by `H1`.
- `main`: combines `H1` and `H2` using `0 < ρ <= (2^n)^(-1)`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1

open MeasureTheory Set FourierTransform NLSCritical

/-- Double-Duhamel local mass estimate on balls (Killip-Visan 2012, Proposition 3.2 at `q = ∞`). -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let φ : R3 → ℝ := fun ξ => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let Pgt : ℤ → (R3 → ℂ) → R3 → ℂ := fun n g => fourierInv (fun ξ =>
    ((1 - φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∃ C_P > (0 : ℝ),
    ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
    ∀ n : ℤ, ∀ F : ℝ → R3 → ℂ,
      (∀ t ∈ Icc a b, ∃ Fs : SchwartzMap R3 ℂ, F t = Fs) →
      ContinuousOn (fun p : ℝ × R3 => F p.1 p.2) (Icc a b ×ˢ univ) →
      IntegrableOn (fun t => (∫ x : R3, ‖F t x‖) ^ 2) (Icc a b) →
      let G : ℝ → R3 → ℂ := fun t x =>
        Pgt n (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x - F t x
      IntegrableOn (fun t => (∫ x : R3, ‖G t x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) (Icc a b) →
      ∀ ρ > (0 : ℝ),
        ∫ t in Icc a b, (⨆ x : R3, ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖Pgt n (s.u t) y‖ ^ 2) ≤
          C_P * (ρ ^ 2 * ((∫ x : R3, ‖Pgt n (s.u a) x‖ ^ 2) + (∫ x : R3, ‖Pgt n (s.u b) x‖ ^ 2) +
            (∫ t in Icc a b, (∫ x : R3, ‖G t x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ))) +
            ρ * (∫ t in Icc a b, (∫ x : R3, ‖F t x‖) ^ 2))

/-- Corollary 5.2 nonlinear split `P_{>2^n}(|u|^4 u) = F + G` and high-frequency `L^2` bound. -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  let φ : R3 → ℝ := fun ξ => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let Pdy : ℤ → (R3 → ℂ) → R3 → ℂ := fun k g => fourierInv (fun ξ =>
    ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  let Pgt : ℤ → (R3 → ℂ) → R3 → ℂ := fun n g => fourierInv (fun ξ =>
    ((1 - φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∀ E > (0 : ℝ), ∀ C_L > (0 : ℝ), ∃ C_S > (0 : ℝ),
  ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
  ∀ K ≥ (0 : ℝ), energy (s.u 0) ≤ (6 / 5) * E →
  (∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) → ∀ n : ℤ,
  (∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) → ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b,
    (∫ y : R3, ‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤ C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) →
  (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ k ∈ S, n + 1 ≤ k) → ((2 : ℝ) ^ (n + 1)) ^ 3 * ∫ t in Icc a b,
    S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖Pdy k (s.u t) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤
    C_L * (1 + ((2 : ℝ) ^ (n + 1)) ^ 3 * K)) →
  ∃ F : ℝ → R3 → ℂ, (∀ t ∈ Icc a b, ∃ Fs : SchwartzMap R3 ℂ, F t = Fs) ∧
    ContinuousOn (fun p : ℝ × R3 => F p.1 p.2) (Icc a b ×ˢ univ) ∧
    IntegrableOn (fun t => (∫ x : R3, ‖F t x‖) ^ 2) (Icc a b) ∧
    let G : ℝ → R3 → ℂ := fun t x => Pgt n (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x - F t x
    IntegrableOn (fun t => (∫ x : R3, ‖G t x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) (Icc a b) ∧
    (∫ x : R3, ‖Pgt n (s.u a) x‖ ^ 2) + (∫ x : R3, ‖Pgt n (s.u b) x‖ ^ 2) ≤ C_S * ((2 : ℝ) ^ n) ^ (-2 : ℤ) ∧
    (∫ t in Icc a b, (∫ x : R3, ‖G t x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ≤ C_S * ((2 : ℝ) ^ n) * (((2 : ℝ) ^ n) ^ (-3 : ℤ) + K) ∧
    (∫ t in Icc a b, (∫ x : R3, ‖F t x‖) ^ 2) ≤ C_S * (((2 : ℝ) ^ n) ^ (-3 : ℤ) + K)

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 E hE C_L hCL
  obtain ⟨C_P, hCP, hprop⟩ := h1
  obtain ⟨C_S, hCS, hsplit⟩ := h2 E hE C_L hCL
  refine ⟨3 * C_P * C_S, by positivity, ?_⟩
  intro l hl s a b ha hab hb K hK hE_hi hEcon n hA hM ρ hρ hρ_le
  obtain ⟨F, hFs, hFc, hFint, hGint, hL2, hGbd, hFbd⟩ :=
    hsplit l hl s a b ha hab hb K hK hE_hi hEcon n hA hM
  have hmain := hprop l hl s a b ha hab hb n F hFs hFc hFint hGint ρ hρ
  set M : ℝ := (2 : ℝ) ^ n
  have hM_pos : 0 < M := by positivity
  have hρM : ρ * M ≤ 1 := by
    have h1' : ρ * M ≤ M⁻¹ * M := mul_le_mul_of_nonneg_right hρ_le hM_pos.le
    rwa [inv_mul_cancel₀ hM_pos.ne'] at h1'
  have hM_m2 : M ^ (-2 : ℤ) = M * M ^ (-3 : ℤ) := by
    rw [← zpow_one_add₀ hM_pos.ne']; congr 1
  have hterm1 : ρ ^ 2 * (C_S * M ^ (-2 : ℤ)) ≤ C_S * ρ * (M ^ (-3 : ℤ) + K) := by
    have h1' : ρ ^ 2 * M ^ (-2 : ℤ) = ρ * (ρ * M) * M ^ (-3 : ℤ) := by rw [hM_m2]; ring
    have h2' : ρ * (ρ * M) * M ^ (-3 : ℤ) ≤ ρ * 1 * M ^ (-3 : ℤ) := by
      have hm3 : 0 ≤ M ^ (-3 : ℤ) := by positivity
      gcongr
    have h3' : ρ * M ^ (-3 : ℤ) ≤ ρ * (M ^ (-3 : ℤ) + K) := by nlinarith [hρ, hK]
    nlinarith [h1', h2', h3', hCS]
  have hterm2 : ρ ^ 2 * (C_S * M * (M ^ (-3 : ℤ) + K)) ≤ C_S * ρ * (M ^ (-3 : ℤ) + K) := by
    have h1' : ρ ^ 2 * (C_S * M * (M ^ (-3 : ℤ) + K)) = C_S * ρ * (ρ * M) * (M ^ (-3 : ℤ) + K) := by ring
    have hK3 : 0 ≤ M ^ (-3 : ℤ) + K := by positivity
    rw [h1']
    calc C_S * ρ * (ρ * M) * (M ^ (-3 : ℤ) + K)
        ≤ C_S * ρ * 1 * (M ^ (-3 : ℤ) + K) := by gcongr
      _ = C_S * ρ * (M ^ (-3 : ℤ) + K) := by ring
  have hterm3 : ρ * (C_S * (M ^ (-3 : ℤ) + K)) = C_S * ρ * (M ^ (-3 : ℤ) + K) := by ring
  have hrhs : C_P * (ρ ^ 2 * ((∫ x, ‖fourierInv (fun ξ =>
        ((1 - Real.smoothTransition ((4 - ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (s.u a) ξ) x‖ ^ 2) +
      (∫ x, ‖fourierInv (fun ξ =>
        ((1 - Real.smoothTransition ((4 - ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (s.u b) ξ) x‖ ^ 2) +
      (∫ t in Icc a b, (∫ x, ‖fourierInv (fun ξ =>
        ((1 - Real.smoothTransition ((4 - ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) ξ) x - F t x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ))) +
      ρ * (∫ t in Icc a b, (∫ x, ‖F t x‖) ^ 2)) ≤
      3 * C_P * C_S * ρ * (M ^ (-3 : ℤ) + K) := by
    have hsq : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    have hsum1 : ρ ^ 2 * ((∫ x, ‖fourierInv (fun ξ =>
        ((1 - Real.smoothTransition ((4 - ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (s.u a) ξ) x‖ ^ 2) +
      (∫ x, ‖fourierInv (fun ξ =>
        ((1 - Real.smoothTransition ((4 - ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (s.u b) ξ) x‖ ^ 2) +
      (∫ t in Icc a b, (∫ x, ‖fourierInv (fun ξ =>
        ((1 - Real.smoothTransition ((4 - ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
          fourier (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) ξ) x - F t x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ))) ≤
      ρ ^ 2 * (C_S * M ^ (-2 : ℤ)) + ρ ^ 2 * (C_S * M * (M ^ (-3 : ℤ) + K)) := by
      nlinarith [hL2, hGbd, hsq]
    have hsum2 : ρ * (∫ t in Icc a b, (∫ x, ‖F t x‖) ^ 2) ≤ C_S * ρ * (M ^ (-3 : ℤ) + K) := by
      nlinarith [hFbd, hρ, hterm3]
    nlinarith [hsum1, hsum2, hterm1, hterm2, hCP]
  exact hmain.trans hrhs

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
