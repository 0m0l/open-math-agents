import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H2.R1` of the rapid frequency
cascade compactness extraction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H2`.
Credit: @ssydyc2

- `H1` (Rescaling and initial-data precompactness in Fourier H^1): rescales the contradiction
  sequence to `N₀ = 1`, `t₀ = 0`, `x(0) = 0`, and extracts a subsequence whose initial data converge
  in Fourier H^1 to `uhat0` with `δ <= ∫_{{|ξ| >= c_cut}} |uhat0|^2`.
- `H2` (Maximal LWP/perturbation diagonal extension): given a rescaled sequence with convergent
  initial data in Fourier H^1, `∫_0^{{b_k}} N_k^2 -> ∞`, and `∫_0^{{b_k}} N_k^(-1) <= K₁`,
  constructs `T : ℕ -> ℝ` (`T 0 = 0`, `StrictMono T`), `uhat`, and a diagonal subsequence with
  `N_k (T m) >= m + 1` and uniform Fourier H^1 convergence on every `[0, T m]`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1

open MeasureTheory Set FourierTransform NLSCritical

/-- Rescaling and initial-data precompactness in Fourier H^1. -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let e := fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
  ∀ E K₁ c_cut δ : ℝ, 0 < E → 0 < K₁ → 0 < c_cut → 0 < δ → ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) →
    let Tight (g : R3 → ℂ) (Nt η : ℝ) := ∃ x : R3,
      (∫ y in {y | R η / Nt ≤ ‖y - x‖}, ((1 / 2) * (∑ j, ‖fderiv ℝ g y (e j)‖ ^ 2) + (1 / 6) * ‖g y‖ ^ 6) ≤ η) ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ Nt / R η ∨ R η * Nt ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier g ξ‖ ^ 2 ≤ η)
    (∀ η₀ L₀ : ℝ, 0 < η₀ → 0 < L₀ →
      ∃ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∃ t₀ b : ℝ, -l ≤ t₀ ∧ t₀ < b ∧ b ≤ l ∧
      ∃ N : ℝ → ℝ, ContinuousOn N (Icc t₀ b) ∧ ∃ N₀ > (0 : ℝ), (∀ t ∈ Icc t₀ b, N₀ ≤ N t) ∧
        (4 / 5) * E ≤ energy (s.u 0) ∧ energy (s.u 0) ≤ (6 / 5) * E ∧
        N t₀ ≤ Real.exp 1 * N₀ ∧ L₀ ≤ ∫ t in Icc t₀ b, N t ^ 2 ∧ N₀ ^ 3 * ∫ t in Icc t₀ b, (N t)⁻¹ ≤ K₁ ∧
        (∀ η ≥ η₀, ∀ t ∈ Icc t₀ b, Tight (s.u t) (N t) η) ∧
        δ < N₀ ^ 2 * ∫ ξ in {ξ : R3 | c_cut * N₀ ≤ ‖ξ‖}, ‖fourier (s.u t₀) ξ‖ ^ 2) →
    ∃ uhat0 : R3 → ℂ, ∃ l τ b : ℕ → ℝ, ∃ s : ∀ k, LocalSchwartzSolution (l k), ∃ N : ℕ → ℝ → ℝ,
      (AEStronglyMeasurable uhat0 volume ∧ Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖uhat0 ξ‖ ^ 2)) ∧
      (∀ k, 0 < l k ∧ -(l k) ≤ τ k ∧ 0 < b k ∧ τ k + b k ≤ l k ∧ ContinuousOn (N k) (Icc 0 (b k)) ∧ (∀ t ∈ Icc 0 (b k), 1 ≤ N k t) ∧
        N k 0 ≤ Real.exp 1 ∧ (4 / 5) * E ≤ energy ((s k).u 0) ∧ energy ((s k).u 0) ≤ (6 / 5) * E ∧
        (k + 1 : ℝ) ≤ ∫ t in Icc 0 (b k), N k t ^ 2 ∧ ∫ t in Icc 0 (b k), (N k t)⁻¹ ≤ K₁ ∧
        (∀ η ≥ ((k + 1 : ℝ))⁻¹, ∀ t ∈ Icc 0 (b k), Tight ((s k).u (τ k + t)) (N k t) η)) ∧
      (∀ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∫ ξ, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k)) ξ - uhat0 ξ‖ ^ 2 ≤ ε) ∧
      δ ≤ ∫ ξ in {ξ : R3 | c_cut ≤ ‖ξ‖}, ‖uhat0 ξ‖ ^ 2

/-- Maximal perturbation-theory diagonal extension from convergent initial data in Fourier H^1. -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let e := fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
  let M (g : R3 → ℂ) := AEStronglyMeasurable g volume ∧ Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2)
  ∀ E K₁ c_cut δ : ℝ, 0 < E → 0 < K₁ → 0 < c_cut → 0 < δ → ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) →
  let Tight (g : R3 → ℂ) (Nt η : ℝ) := ∃ x : R3,
    (∫ y in {y | R η / Nt ≤ ‖y - x‖}, ((1 / 2) * (∑ j, ‖fderiv ℝ g y (e j)‖ ^ 2) + (1 / 6) * ‖g y‖ ^ 6) ≤ η) ∧
    (∫ ξ in {ξ | ‖ξ‖ ≤ Nt / R η ∨ R η * Nt ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier g ξ‖ ^ 2 ≤ η)
  ∀ uhat0 : R3 → ℂ, ∀ l τ b : ℕ → ℝ, ∀ s : ∀ k, LocalSchwartzSolution (l k), ∀ N : ℕ → ℝ → ℝ,
  M uhat0 →
  (∀ k, 0 < l k ∧ -(l k) ≤ τ k ∧ 0 < b k ∧ τ k + b k ≤ l k ∧ ContinuousOn (N k) (Icc 0 (b k)) ∧ (∀ t ∈ Icc 0 (b k), 1 ≤ N k t) ∧
    N k 0 ≤ Real.exp 1 ∧ (4 / 5) * E ≤ energy ((s k).u 0) ∧ energy ((s k).u 0) ≤ (6 / 5) * E ∧
    (k + 1 : ℝ) ≤ ∫ t in Icc 0 (b k), N k t ^ 2 ∧ ∫ t in Icc 0 (b k), (N k t)⁻¹ ≤ K₁ ∧
    (∀ η ≥ ((k + 1 : ℝ))⁻¹, ∀ t ∈ Icc 0 (b k), Tight ((s k).u (τ k + t)) (N k t) η)) →
  (∀ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∫ ξ, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k)) ξ - uhat0 ξ‖ ^ 2 ≤ ε) →
  δ ≤ ∫ ξ in {ξ : R3 | c_cut ≤ ‖ξ‖}, ‖uhat0 ξ‖ ^ 2 →
  ∃ T : ℕ → ℝ, T 0 = 0 ∧ StrictMono T ∧
  ∃ uhat : ℝ → R3 → ℂ, ∃ l' τ' : ℕ → ℝ, ∃ s' : ∀ k, LocalSchwartzSolution (l' k), ∃ N' : ℕ → ℝ → ℝ,
  (∀ t, M (uhat t)) ∧
  (∀ k, 0 < l' k ∧ -(l' k) ≤ τ' k ∧ (4 / 5) * E ≤ energy ((s' k).u 0) ∧ energy ((s' k).u 0) ≤ (6 / 5) * E) ∧
  (∀ m k : ℕ, m ≤ k → τ' k + T m ≤ l' k ∧ ContinuousOn (N' k) (Icc 0 (T m)) ∧
    (∀ t ∈ Icc 0 (T m), 1 ≤ N' k t) ∧ (m + 1 : ℝ) ≤ N' k (T m) ∧ ∫ t in Icc 0 (T m), (N' k t)⁻¹ ≤ K₁ ∧
    (∀ η ≥ ((k + 1 : ℝ))⁻¹, ∀ t ∈ Icc 0 (T m), Tight ((s' k).u (τ' k + t)) (N' k t) η)) ∧
  (∀ m : ℕ, ∀ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ t ∈ Icc 0 (T m), ∫ ξ, ‖ξ‖ ^ 2 * ‖fourier ((s' k).u (τ' k + t)) ξ - uhat t ξ‖ ^ 2 ≤ ε) ∧
  δ ≤ ∫ ξ in {ξ : R3 | c_cut ≤ ‖ξ‖}, ‖uhat 0 ξ‖ ^ 2

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 E hE R hR K₁ hK₁ c_cut hc_cut δ hδ
  dsimp only
  intro hneg
  obtain ⟨uhat0, l, τ, b, s, N, hu0, hk, hconv0, hmass0⟩ :=
    h1 E K₁ c_cut δ hE hK₁ hc_cut hδ R hR (fun η₀ L₀ hη₀ hL₀ => hneg η₀ hη₀ L₀ hL₀)
  exact h2 E K₁ c_cut δ hE hK₁ hc_cut hδ R hR uhat0 l τ b s N hu0 hk hconv0 hmass0

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
