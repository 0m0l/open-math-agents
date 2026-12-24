import OMAStatements.S_arxiv_2112_08335
import Mathlib

/-!
Disproof of the literal statement of Lemma `lem:covering_lemma` in arxiv:2112.08335.

For any `c₀ > 0`, choose `ε = 1`, `δ = min (1 / 4) (c₀ / 4) ∈ (0, 1 / 2)`, and the non-degenerate
compact connected segment `K = ((↑· : ℝ → ℂ) '' Set.Icc 0 δ) ⊆ ℂ` (of diameter `δ > 0`).
Then `Metric.ball 0 1 ⊆ Metric.thickening 1 K`, so `volume (Metric.thickening 1 K) ≥ π`, while
`Metric.thickening δ K ⊆ Metric.ball (δ / 2 : ℂ) (3 * δ / 2)`, so
`volume (Metric.thickening δ K) ≤ π * (3 * δ / 2)^2 = (9 / 4) * δ^2 * π`.
Comparing with `c₀ * δ * π` yields `c₀ ≤ (9 / 4) * δ ≤ (9 / 16) * c₀`, contradicting `c₀ > 0`.
-/

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2112_08335.main) := by
  rintro ⟨c₀, hc₀, hmain⟩
  let δ : ℝ := min (1 / 4) (c₀ / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_c : δ ≤ c₀ / 4 := min_le_right _ _
  have hδ_lt_half : δ < 1 / 2 := by linarith
  let K : Set ℂ := Complex.ofReal '' Set.Icc 0 δ
  have hK_conn : IsConnected K :=
    (isConnected_Icc hδ_pos.le).image Complex.ofReal Complex.continuous_ofReal.continuousOn
  have hK_comp : IsCompact K :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hineq := hmain 1 zero_lt_one δ hδ_pos hδ_lt_half K hK_conn hK_comp
  rw [mul_one] at hineq
  have h0K : (0 : ℂ) ∈ K := ⟨0, ⟨le_rfl, hδ_pos.le⟩, Complex.ofReal_zero⟩
  have hlow_sub : Metric.ball (0 : ℂ) 1 ⊆ Metric.thickening 1 K := by
    intro z hz
    exact Metric.mem_thickening_iff.mpr ⟨0, h0K, by simpa [Metric.mem_ball] using hz⟩
  have hup_sub : Metric.thickening δ K ⊆ Metric.ball ((δ / 2 : ℝ) : ℂ) (3 * δ / 2) := by
    intro z hz
    rcases Metric.mem_thickening_iff.mp hz with ⟨w, ⟨t, ⟨ht0, htδ⟩, rfl⟩, hzw⟩
    rw [Metric.mem_ball]
    have hwd : dist ((t : ℝ) : ℂ) ((δ / 2 : ℝ) : ℂ) ≤ δ / 2 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    linarith [dist_triangle z ((t : ℝ) : ℂ) ((δ / 2 : ℝ) : ℂ)]
  have hlow : volume (Metric.ball (0 : ℂ) 1) ≤ volume (Metric.thickening 1 K) :=
    measure_mono hlow_sub
  have hup : volume (Metric.thickening δ K) ≤ volume (Metric.ball ((δ / 2 : ℝ) : ℂ) (3 * δ / 2)) :=
    measure_mono hup_sub
  have hchain : ENNReal.ofReal (c₀ * δ) * volume (Metric.ball (0 : ℂ) 1) ≤
      volume (Metric.ball ((δ / 2 : ℝ) : ℂ) (3 * δ / 2)) :=
    le_trans (by gcongr) (le_trans hineq hup)
  rw [Complex.volume_ball, Complex.volume_ball] at hchain
  have hpi_pos : (0 : ENNReal) < ↑NNReal.pi := by
    exact_mod_cast Real.pi_pos
  have hpi_ne_top : (↑NNReal.pi : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  rw [← mul_assoc] at hchain
  have hchain2 : ENNReal.ofReal (c₀ * δ) * ENNReal.ofReal 1 ^ 2 ≤
      ENNReal.ofReal (3 * δ / 2) ^ 2 := by
    exact (ENNReal.mul_le_mul_iff_left hpi_pos.ne' hpi_ne_top).mp hchain
  rw [ENNReal.ofReal_one, one_pow, mul_one, ← ENNReal.ofReal_pow (by linarith : 0 ≤ 3 * δ / 2)] at hchain2
  have hreal : c₀ * δ ≤ (3 * δ / 2) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hchain2
  nlinarith
