import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R3

-- Credit: @StevenPatrickFlynn
-- The signed first energy-gap moment for smooth multipliers was proposed in the
-- 2026-12-10 QUE desk note by @yilinma9680-cmyk. This reduction uses four plane-wave phases.

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H2_R1

open scoped BigOperators ContDiff Manifold
open Filter Manifold MeasureTheory
open OMA.S_wp_quantum_unique_ergodicity_conjecture
  (Coordinates Ambient NegativelyCurved IsInducedVolume IsLaplaceEigenfunction)

noncomputable section

/-- One-sided estimates on individual high-energy eigenstates for four real plane-wave
phases. Each integrand W is the squared gradient of one cosine of an ambient linear
coordinate, equivalently the exact signed first energy-gap moment of its multiplier. -/
def H1 : Prop :=
  ∀ (d e : ℕ), 2 ≤ d →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
  ∀ F : M → Ambient e,
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F →
    NegativelyCurved (d := d) F →
  ∀ μ : Measure M, IsInducedVolume (d := d) F μ →
    0 < μ Set.univ → μ Set.univ < ⊤ →
    let ν := (μ Set.univ)⁻¹ • μ
    let W := fun (v : Ambient e) (q : Fin 4) (x : M) =>
      let c := chartAt (Coordinates d) x
      let T := LinearMap.range (fderiv ℝ (F ∘ c.symm) (c x)).toLinearMap
      ‖T.starProjection v‖ ^ 2 * Real.sin (inner ℝ v (F x) + q.val * Real.pi / 4) ^ 2
    ∀ (v : Ambient e) (q : Fin 4) (ε : ℝ), 0 < ε →
      ∃ K : ℝ, ∀ (u : M → ℝ) (E : ℝ), K ≤ E →
        IsLaplaceEigenfunction (d := d) F u E → (∫ x, (u x)^2 ∂ν) = 1 →
        (∫ x, W v q x * (u x)^2 ∂ν) ≤ (∫ x, W v q x ∂ν) + ε

/-- Pure geometry of a fixed embedded manifold. Either sign of a positive-energy test
admits a pointwise upper approximation by a positive combination of centered probes.
A paper proof extends the signed test off the submanifold with zero normal derivative.
The tangential trace of the ambient Hessian then equals minus its energy times the
test. Fourier inversion and uniform quadrature approximate this trace by real and
imaginary parts of |P v|² exp(i v·F), where P is tangential projection. Sine-square
differences at the four phases with direction v/2 give these Fourier terms.
Centering preserves approximation since a positive-energy eigenfunction has mean
zero. For an orthogonal basis of directions of length |v|, the sum of the projected
squares equals d |v|². Each square is the sum of two quadrature phases, so the
negative of a centered probe is a sum of the other centered probes in that frame.
This argument uses only the geometry of one smooth embedding. -/
def H2 : Prop :=
  ∀ (d e : ℕ), 2 ≤ d →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
  ∀ F : M → Ambient e,
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F →
  ∀ μ : Measure M, IsInducedVolume (d := d) F μ →
    0 < μ Set.univ → μ Set.univ < ⊤ →
    let ν := (μ Set.univ)⁻¹ • μ
    let W := fun (v : Ambient e) (q : Fin 4) (x : M) =>
      let c := chartAt (Coordinates d) x
      let T := LinearMap.range (fderiv ℝ (F ∘ c.symm) (c x)).toLinearMap
      ‖T.starProjection v‖ ^ 2 * Real.sin (inner ℝ v (F x) + q.val * Real.pi / 4) ^ 2
    ∀ (ψ : M → ℝ) (lam0 : ℝ), 0 < lam0 → IsLaplaceEigenfunction (d := d) F ψ lam0 →
      ∀ (s ε : ℝ), |s| = 1 → 0 < ε →
      ∃ (N : ℕ) (a : Fin N → ℝ) (v : Fin N → Ambient e) (q : Fin N → Fin 4),
        (∀ i, 0 ≤ a i ∧ Continuous (W (v i) (q i))) ∧
        ∀ x, s * ψ x ≤ ε + ∑ i, a i * (W (v i) (q i) x - ∫ y, W (v i) (q i) y ∂ν)

lemma integral_le_of_finite_majorant {M : Type} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (m : Measure M) [IsProbabilityMeasure m]
    {N : ℕ} (g : M → ℝ) (hg : Continuous g) (b : Fin N → M → ℝ)
    (hb : ∀ i, Continuous (b i)) (hmean : ∀ i, ∫ x, b i x ∂m ≤ 0)
    (t : ℝ) (h : ∀ x, g x ≤ t + ∑ i, b i x) : ∫ x, g x ∂m ≤ t := by
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin N)), Integrable (b i) m :=
    fun i _ => (hb i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Integrable (fun x => ∑ i, b i x) m := integrable_finsetSum _ hi
  have hle := integral_mono
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_const t).add hs) h
  change (∫ x, g x ∂m) ≤ ∫ x, t + ∑ i, b i x ∂m at hle
  rw [integral_add (integrable_const t) hs, integral_finsetSum _ hi] at hle
  simp only [integral_const, probReal_univ, one_smul] at hle
  have hsum : (∑ i : Fin N, ∫ x, b i x ∂m) ≤ 0 := Finset.sum_nonpos (fun i _ => hmean i)
  linarith

theorem main : H1 → H2 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R3.H2 := by
  intro hs hg d e hd M _ _ _ _ _ _ _ _ _ F hF hneg μ hvol hpos hfin
    f energy heig henergy hnorm m hm φ hφ hlim ψ lam0 hlam hψ
  let _ : IsProbabilityMeasure m := hm
  let ν := (μ Set.univ)⁻¹ • μ
  let W := fun (v : Ambient e) (q : Fin 4) (x : M) =>
    let c := chartAt (Coordinates d) x
    let T := LinearMap.range (fderiv ℝ (F ∘ c.symm) (c x)).toLinearMap
    ‖T.starProjection v‖ ^ 2 * Real.sin (inner ℝ v (F x) + q.val * Real.pi / 4) ^ 2
  have upper (v : Ambient e) (q : Fin 4) (hc : Continuous (W v q)) :
      (∫ x, W v q x ∂m) ≤ ∫ x, W v q x ∂ν := by
    by_contra! hbad
    let ε := ((∫ x, W v q x ∂m) - ∫ x, W v q x ∂ν) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨K,hK⟩ := hs d e hd M F hF hneg μ hvol hpos hfin v q ε hε
    have hev : ∀ᶠ k in atTop, K ≤ energy (φ k) :=
      (henergy.comp hφ.tendsto_atTop) (eventually_ge_atTop K)
    have he : ∀ᶠ k in atTop,
        (∫ x, W v q x * (f (φ k) x)^2 ∂ν) ≤ (∫ x, W v q x ∂ν) + ε :=
      hev.mono fun k hk => hK (f (φ k)) (energy (φ k)) hk (heig (φ k)) (hnorm (φ k))
    have hl : (∫ x, W v q x ∂m) ≤ (∫ x, W v q x ∂ν) + ε :=
      le_of_tendsto (hlim (W v q) hc) he
    dsimp [ε] at hl
    linarith
  have bound (s : ℝ) (hsign : |s| = 1) : s * (∫ x, ψ x ∂m) ≤ 0 := by
    by_contra! hbad
    let ε := s * (∫ x, ψ x ∂m) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N,a,v,q,ha,hdom⟩ := hg d e hd M F hF μ hvol hpos hfin ψ lam0 hlam hψ s ε hsign hε
    let b := fun (i : Fin N) (x : M) =>
      a i * (W (v i) (q i) x - ∫ y, W (v i) (q i) y ∂ν)
    have hbc (i : Fin N) : Continuous (b i) :=
      continuous_const.mul ((ha i).2.sub continuous_const)
    have hb (i : Fin N) : ∫ x, b i x ∂m ≤ 0 := by
      have hint := (ha i).2.integrable_of_hasCompactSupport (μ := m) (HasCompactSupport.of_compactSpace _)
      change (∫ x, a i * (W (v i) (q i) x - ∫ y, W (v i) (q i) y ∂ν) ∂m) ≤ 0
      rw [integral_const_mul, integral_sub hint (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (ha i).1 (sub_nonpos.mpr (upper (v i) (q i) (ha i).2))
    have hle := integral_le_of_finite_majorant m (fun x => s * ψ x)
      (continuous_const.mul hψ.1.continuous) b hbc hb ε hdom
    rw [integral_const_mul] at hle
    dsimp [ε] at hle
    linarith
  have hplus := bound 1 (by norm_num)
  have hminus := bound (-1) (by norm_num)
  linarith

end
end OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H2_R1
