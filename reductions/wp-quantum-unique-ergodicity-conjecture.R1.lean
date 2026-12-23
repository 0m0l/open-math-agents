import OMAStatements.S_wp_quantum_unique_ergodicity_conjecture

-- Reduction wp-quantum-unique-ergodicity-conjecture.R1 of Quantum unique ergodicity conjecture
-- Credit: @anga
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1: the conjecture for smooth observables (the form used in the literature).
-- H2: smooth functions are uniformly dense among continuous functions on a compact embedded manifold.
-- main: epsilon/4 argument, using that (f n)^2 dnu are probability densities.

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R1

open Filter Manifold MeasureTheory OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold

def H1 : Prop :=
    ∀ (d e : ℕ), 2 ≤ d →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ embed : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
      NegativelyCurved (d := d) embed →
    ∀ μ : Measure M,
      IsInducedVolume (d := d) embed μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
    ∀ (f : ℕ → M → ℝ) (energy : ℕ → ℝ),
      (∀ n, IsLaplaceEigenfunction (d := d) embed (f n) (energy n)) →
      Tendsto energy atTop atTop →
      (∀ n, ∫ x, (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ) = 1) →
    ∀ a : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ a →
      Tendsto (fun n => ∫ x, a x * (f n x) ^ 2 ∂((μ Set.univ)⁻¹ • μ))
        atTop (nhds (∫ x, a x ∂((μ Set.univ)⁻¹ • μ)))

def H2 : Prop :=
    ∀ (d e : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
      (embed : M → Ambient e),
      IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    ∀ a : M → ℝ, Continuous a → ∀ ε : ℝ, 0 < ε →
      ∃ b : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ b ∧ ∀ x, |a x - b x| < ε

/-- Weak convergence against a uniformly dense class of observables gives weak convergence against
all continuous observables, when the densities are nonnegative with total mass one. -/
theorem approx_tendsto {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (g : ℕ → X → ℝ) (hg : ∀ n, Continuous (g n)) (hg0 : ∀ n x, 0 ≤ g n x)
    (hnorm : ∀ n, ∫ x, g n x ∂ν = 1) (P : (X → ℝ) → Prop)
    (hP : ∀ b, P b → Continuous b ∧
      Tendsto (fun n => ∫ x, b x * g n x ∂ν) atTop (nhds (∫ x, b x ∂ν)))
    (hdense : ∀ a : X → ℝ, Continuous a → ∀ ε : ℝ, 0 < ε → ∃ b, P b ∧ ∀ x, |a x - b x| < ε)
    (a : X → ℝ) (ha : Continuous a) :
    Tendsto (fun n => ∫ x, a x * g n x ∂ν) atTop (nhds (∫ x, a x ∂ν)) := by
  have hint : ∀ h : X → ℝ, Continuous h → Integrable h ν := fun h hh =>
    hh.integrable_of_hasCompactSupport (isClosed_tsupport h).isCompact
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨b, hb, hab⟩ := hdense a ha (ε / 4) (by positivity)
  obtain ⟨hbc, hbt⟩ := hP b hb
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbt (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : ‖∫ x, (a x - b x) * g n x ∂ν‖ ≤ ε / 4 := by
    calc ‖∫ x, (a x - b x) * g n x ∂ν‖ ≤ ∫ x, ε / 4 * g n x ∂ν := by
          apply norm_integral_le_of_norm_le ((hint _ (hg n)).const_mul _)
          refine Eventually.of_forall fun x => ?_
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 n x)]
          exact mul_le_mul_of_nonneg_right (hab x).le (hg0 n x)
      _ = ε / 4 := by rw [integral_const_mul, hnorm n, mul_one]
  have h3 : ‖∫ x, (a x - b x) ∂ν‖ ≤ ε / 4 := by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => a x - b x) (C := ε / 4)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact (hab x).le)
    simpa using this
  have hgn := hg n
  have i1 : Integrable (fun x => (a x - b x) * g n x) ν := hint _ (by fun_prop)
  have i2 : Integrable (fun x => b x * g n x) ν := hint _ (by fun_prop)
  have i3 : Integrable (fun x => a x - b x) ν := hint _ (by fun_prop)
  have i4 : Integrable (fun x => b x) ν := hint _ hbc
  have e1 : ∫ x, a x * g n x ∂ν = ∫ x, (a x - b x) * g n x ∂ν + ∫ x, b x * g n x ∂ν := by
    rw [← integral_add i1 i2]
    congr 1; ext x; ring
  have e3 : ∫ x, a x ∂ν = ∫ x, (a x - b x) ∂ν + ∫ x, b x ∂ν := by
    rw [← integral_add i3 i4]
    congr 1; ext x; ring
  have h2 := hN n hn
  rw [Real.dist_eq] at h2 ⊢
  rw [e1, e3]
  rw [Real.norm_eq_abs] at h1 h3
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h3a, h3b⟩ := abs_le.mp h3
  obtain ⟨h2a, h2b⟩ := abs_lt.mp h2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem main : H1 → H2 → type_of% @OMA.S_wp_quantum_unique_ergodicity_conjecture.main := by
  intro h1 h2 d e hd M _ _ _ _ _ _ _ _ _ embed hemb hneg μ hvol hpos hfin f energy heig hen hnorm a ha
  have hν : ((μ Set.univ)⁻¹ • μ) Set.univ = 1 := by
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin.ne]
  have : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) := ⟨hν⟩
  exact approx_tendsto ((μ Set.univ)⁻¹ • μ) (fun n x => (f n x) ^ 2)
    (fun n => ((heig n).1.continuous).pow 2) (fun n x => sq_nonneg _) hnorm
    (fun b => ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ b)
    (fun b hb => ⟨hb.continuous,
      h1 d e hd M embed hemb hneg μ hvol hpos hfin f energy heig hen hnorm b hb⟩)
    (fun a' ha' ε hε => h2 d e M embed hemb a' ha' ε hε) a ha

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R1
