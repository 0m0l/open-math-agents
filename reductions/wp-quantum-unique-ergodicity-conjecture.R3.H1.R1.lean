import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R3

open Manifold MeasureTheory OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold

namespace OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R1

/-- Spectral density in the integral norm for induced volume. -/
def H1 : Prop :=
  ∀ (d e : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (embed : M → Ambient e),
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    ∀ μ : Measure M, IsFiniteMeasure μ → IsInducedVolume (d := d) embed μ →
    ∀ a : M → ℝ, ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ a →
    ∀ η : ℝ, 0 < η →
    ∃ (N : ℕ) (b : ℝ) (c : Fin N → ℝ) (ψ : Fin N → M → ℝ) (lam : Fin N → ℝ),
      (∀ j, 0 < lam j) ∧
      (∀ j, IsLaplaceEigenfunction (d := d) embed (ψ j) (lam j)) ∧
      (∫ y, |a y - (b + ∑ j, c j * ψ j y)| ∂μ) < η

/-- A family of positive normalized kernels, diagonal on the positive spectrum,
with arbitrarily small first moment in the ambient metric. -/
def H2 : Prop :=
  ∀ (d e : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (embed : M → Ambient e),
    IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed →
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ IsInducedVolume (d := d) embed μ ∧
    ∀ δ : ℝ, 0 < δ →
    ∃ (K : M × M → ℝ) (m : ℝ → ℝ), Continuous K ∧ (∀ p, 0 ≤ K p) ∧
      (∀ x, (∫ y, K (x,y) ∂μ) = 1) ∧
      (∀ x, (∫ y, K (x,y) * dist (embed x) (embed y) ∂μ) ≤ δ) ∧
      ∀ (f : M → ℝ) (t : ℝ), 0 < t → IsLaplaceEigenfunction (d := d) embed f t →
        ∀ x, (∫ y, K (x,y) * f y ∂μ) = m t * f x

section Estimates

variable {X E : Type} [TopologicalSpace X] [CompactSpace X] [MetricSpace E]

/-- Compactness gives an affine modulus at each prescribed tolerance.
The denominator stays positive even on the diagonal. -/
lemma affine_modulus {a : X → ℝ} (ha : Continuous a) {u : X → E}
    (hu : Continuous u) (hi : Function.Injective u) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, |a x - a y| ≤ η + C * dist (u x) (u y) := by
  let A := fun p : X × X => |a p.1 - a p.2|
  let D := fun p : X × X => dist (u p.1) (u p.2)
  have hA : Continuous A := ((ha.comp continuous_fst).sub (ha.comp continuous_snd)).abs
  have hD : Continuous D := (hu.comp continuous_fst).dist (hu.comp continuous_snd)
  have hp (p : X × X) : 0 < max (D p) (η - A p) := by
    rcases p with ⟨x,y⟩
    by_cases h : x = y
    · subst y
      exact lt_of_lt_of_le (by simpa [A] using hη) (le_max_right _ _)
    exact lt_of_lt_of_le (dist_pos.mpr (hi.ne h)) (le_max_left _ _)
  have hc : Continuous (fun p => A p / max (D p) (η - A p)) :=
    hA.div (hD.max (continuous_const.sub hA)) (fun p => (hp p).ne')
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x y
  change A (x,y) ≤ η + max B 1 * D (x,y)
  by_cases h : A (x,y) ≤ η
  · exact h.trans (le_add_of_nonneg_right
      (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) dist_nonneg))
  have hb := hB (x,y) (Set.mem_univ _)
  rw [Real.norm_eq_abs] at hb
  have ht := (div_le_iff₀ (hp (x,y))).mp
    (((le_abs_self _).trans hb).trans (le_max_left B 1))
  rw [max_eq_left ((sub_nonpos.mpr (le_of_not_ge h)).trans
    (show 0 ≤ D (x,y) from dist_nonneg))] at ht
  exact ht.trans (le_add_of_nonneg_left hη.le)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

lemma int_cont {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A first moment controls the bias, and the kernel bound converts the
integrated approximation error into a pointwise error. -/
lemma smooth_error {a p k r : X → ℝ} (ha : Continuous a) (hp : Continuous p)
    (hk : Continuous k) (hr : Continuous r) (hk₀ : ∀ y, 0 ≤ k y)
    (hunit : (∫ y, k y ∂μ) = 1) {v η C B : ℝ}
    (hb : ∀ y, k y ≤ B) (hmod : ∀ y, |v - a y| ≤ η + C * r y) :
    |v - ∫ y, k y * p y ∂μ| ≤
      η + C * (∫ y, k y * r y ∂μ) + B * (∫ y, |a y - p y| ∂μ) := by
  have hsub : v - (∫ y, k y * p y ∂μ) = ∫ y, k y * (v - p y) ∂μ := by
    simp only [mul_sub]
    erw [integral_sub (int_cont (hk.mul continuous_const)) (int_cont (hk.mul hp)),
      integral_mul_const, hunit, one_mul]
    rfl
  rw [hsub]
  calc
    _ ≤ ∫ y, |k y * (v - p y)| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) (fun y => k y * (v - p y)))
    _ ≤ ∫ y, (η * k y + C * (k y * r y)) + B * |a y - p y| ∂μ := by
      refine integral_mono (int_cont (hk.mul (continuous_const.sub hp)).abs)
        (int_cont ((continuous_const.mul hk).add
          (continuous_const.mul (hk.mul hr)) |>.add
          (continuous_const.mul (ha.sub hp).abs))) ?_
      intro y
      simp only [abs_mul, abs_of_nonneg (hk₀ y)]
      have ht : |v - p y| ≤ (η + C * r y) + |a y - p y| := by
        calc
          _ = |v - a y + (a y - p y)| := by rw [sub_add_sub_cancel]
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hmod y) le_rfl)
      calc
        _ ≤ k y * ((η + C * r y) + |a y - p y|) :=
          mul_le_mul_of_nonneg_left ht (hk₀ y)
        _ = η * k y + C * (k y * r y) + k y * |a y - p y| := by ring
        _ ≤ _ := by gcongr; exact hb y
    _ = _ := by
      erw [integral_add (int_cont ((continuous_const.mul hk).add
            (continuous_const.mul (hk.mul hr))))
          (int_cont (continuous_const.mul (ha.sub hp).abs)),
        integral_add (int_cont (continuous_const.mul hk))
          (int_cont (continuous_const.mul (hk.mul hr))),
        integral_const_mul, integral_const_mul, integral_const_mul, hunit, mul_one]
      rfl

lemma smooth_sum {k : X → ℝ} (hk : Continuous k) (hunit : (∫ y, k y ∂μ) = 1)
    {N : ℕ} (b : ℝ) (c : Fin N → ℝ) (ψ : Fin N → X → ℝ)
    (hψ : ∀ j, Continuous (ψ j)) (z : Fin N → ℝ)
    (hz : ∀ j, (∫ y, k y * ψ j y ∂μ) = z j) :
    (∫ y, k y * (b + ∑ j, c j * ψ j y) ∂μ) = b + ∑ j, c j * z j := by
  have hi : ∀ j ∈ Finset.univ, Integrable (fun y => c j * (k y * ψ j y)) μ :=
    fun j _ => int_cont (continuous_const.mul (hk.mul (hψ j)))
  simp only [mul_add, Finset.mul_sum, mul_left_comm (k _) (c _)]
  erw [integral_add (int_cont (hk.mul continuous_const)) (integrable_finsetSum _ hi),
    integral_mul_const, hunit, one_mul, integral_finsetSum _ hi]
  simp only [integral_const_mul, hz]

end Estimates

theorem main : H1 → H2 → OMA.R_wp_quantum_unique_ergodicity_conjecture_R3.H1 := by
  intro density kernels d e M _ _ _ _ _ _ _ embed he a ha ε hε
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ,hμ,hvol,build⟩ := kernels d e M embed he
  let : IsFiniteMeasure μ := hμ
  have hη : 0 < ε / 3 := by positivity
  obtain ⟨C,hC,hmod⟩ := affine_modulus ha.continuous he.contMDiff.continuous
    he.isEmbedding.injective hη
  obtain ⟨K,m,hK,hpos,hmass,hmoment,hdiag⟩ := build (ε / 3 / C) (by positivity)
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  let B := max L 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N,b,c,ψ,lam,hlam,hψ,herr⟩ :=
    density d e M embed he μ hμ hvol a ha (ε / 3 / B) (by positivity)
  refine ⟨N,b,fun j => c j * m (lam j),ψ,lam,hlam,hψ,?_⟩
  intro x
  let p := fun y => b + ∑ j, c j * ψ j y
  have hc (j) := (hψ j).1.continuous
  have hp : Continuous p :=
    continuous_const.add (continuous_finsetSum _ fun j _ => continuous_const.mul (hc j))
  have hk : Continuous (fun y => K (x,y)) := hK.comp (continuous_const.prodMk continuous_id)
  have hbound (y : M) : K (x,y) ≤ B := by
    have h := hL (x,y) (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h
    exact ((le_abs_self _).trans h).trans (le_max_left _ _)
  have hr : Continuous (fun y => dist (embed x) (embed y)) :=
    continuous_const.dist he.contMDiff.continuous
  have hs := smooth_error ha.continuous hp hk hr (fun y => hpos (x,y)) (hmass x)
    hbound (hmod x)
  have heq : (∫ y, K (x,y) * p y ∂μ) =
      b + ∑ j, c j * m (lam j) * ψ j x := by
    simp only [mul_assoc]
    exact smooth_sum hk (hmass x) b c ψ hc (fun j => m (lam j) * ψ j x)
      (fun j => hdiag (ψ j) (lam j) (hlam j) (hψ j) x)
  rw [heq] at hs
  have hfirst := (le_div_iff₀' hC).mp (hmoment x)
  have hlast : B * (∫ y, |a y - p y| ∂μ) < ε / 3 := (lt_div_iff₀' hB).mp herr
  exact hs.trans_lt (by linarith only [hfirst, hlast])

end OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R1
