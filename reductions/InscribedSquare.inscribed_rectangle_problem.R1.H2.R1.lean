import OMAReductions.R_InscribedSquare_inscribed_rectangle_problem_R1

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)
import Mathlib

-- Reduction InscribedSquare.inscribed_rectangle_problem.R1.H2.R1 of step InscribedSquare.inscribed_rectangle_problem.R1.H2

/-!
# Positive-area traces and the null-area core of the inscribed rectangle problem

Works on the normalized leaf `R1.H2` (Jordan curves with `γ 1 = 0`,
`dist (γ 1) (γ (-1)) = 1`, aspect ratio `1 ≤ r`).

* If the trace `Set.range γ` has positive Lebesgue measure, then for every
  aspect ratio `r > 0` the curve inscribes an axis-parallel `r`-rectangle.
  Proof: for small translations `v`, the part of the compact trace `K` leaving `K`
  under `a ↦ a + v` has small measure (continuity of translation in `L¹`), so the
  three translates `K - u`, `K - w`, `K - (u + w)` cannot jointly cover away all of `K`
  when `u = h • (r, 0)`, `w = h • (0, 1)` and `h > 0` is small.
* Hence only null-area Jordan curves remain. These are split into the square case
  `r = 1` (H1, the null-area Toeplitz problem) and the genuinely rectangular case
  `r > 1` (H2).

Both hypotheses are specializations of `R1.H2` (see `converse`).
-/

open Filter MeasureTheory Set Topology InscribedSquare
open scoped ENNReal EuclideanGeometry Pointwise

namespace OMA.R_InscribedSquare_inscribed_rectangle_problem_R1_H2_R1

/-- Null-area normalized Jordan curves inscribe a square. -/
def H1 : Prop :=
  ∀ (γ : Circle → ℝ²), IsEmbedding γ → volume (Set.range γ) = 0 →
    γ 1 = 0 → dist (γ 1) (γ (-1)) = 1 →
      ∃ t₁ t₂ t₃ t₄ : Circle, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) 1

/-- Null-area normalized Jordan curves inscribe rectangles of every aspect ratio `r > 1`. -/
def H2 : Prop :=
  ∀ (γ : Circle → ℝ²), IsEmbedding γ → volume (Set.range γ) = 0 →
    γ 1 = 0 → dist (γ 1) (γ (-1)) = 1 →
    ∀ r : ℝ, 1 < r →
      ∃ t₁ t₂ t₃ t₄ : Circle, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r

/-- The part of a compact set that a small translation sends outside the set
has arbitrarily small measure. -/
theorem small_translation_loss (K : Set ℝ²) (hK : IsCompact K) {e : ℝ≥0∞} (he : e ≠ 0) :
    ∀ᶠ v : ℝ² in 𝓝 0, volume {a | a ∈ K ∧ a + v ∉ K} < e := by
  filter_upwards [eventually_nhds_zero_measure_vadd_sdiff_lt hK hK.isClosed he (μ := volume)]
    with v hv
  calc
    volume {a | a ∈ K ∧ a + v ∉ K}
        ≤ volume ((fun a : ℝ² => a + v) ⁻¹' ((v +ᵥ K) \ K)) := by
          apply measure_mono
          intro a ha
          exact ⟨⟨a, ha.1, add_comm v a⟩, ha.2⟩
    _ = volume ((v +ᵥ K) \ K) := measure_preimage_add_right volume v _
    _ < e := hv

/-- For a compact set of positive measure and any two vectors `x y`, every sufficiently
small scaling of the parallelogram pattern `0, h x, h x + h y, h y` has a translate with all
four vertices in the set. -/
theorem positive_area_overlap (K : Set ℝ²) (hK : IsCompact K) (hm : 0 < volume K)
    (x y : ℝ²) :
    ∀ᶠ h : ℝ in 𝓝 0, ∃ a : ℝ², a ∈ K ∧ a + h • x ∈ K ∧
      a + (h • x + h • y) ∈ K ∧ a + h • y ∈ K := by
  let M := (volume K).toReal
  have hfin : volume K ≠ ∞ := hK.measure_lt_top.ne
  have hM : 0 < M := ENNReal.toReal_pos hm.ne' hfin
  let e := ENNReal.ofReal (M / 4)
  have he : 0 < e := ENNReal.ofReal_pos.mpr (by linarith)
  have three : e + e + e < volume K := by
    calc
      e + e + e = ENNReal.ofReal (M / 4 + M / 4 + M / 4) := by
        simp only [e, ENNReal.ofReal_add (by linarith : 0 ≤ M / 4) (by linarith : 0 ≤ M / 4),
          ENNReal.ofReal_add (by linarith : 0 ≤ M / 4 + M / 4) (by linarith : 0 ≤ M / 4)]
      _ < ENNReal.ofReal M := (ENNReal.ofReal_lt_ofReal_iff hM).mpr (by linarith)
      _ = volume K := ENNReal.ofReal_toReal hfin
  let bad (v : ℝ²) : Set ℝ² := {a | a ∈ K ∧ a + v ∉ K}
  have loss : ∀ᶠ v : ℝ² in 𝓝 0, volume (bad v) < e :=
    small_translation_loss K hK he.ne'
  have axis (w : ℝ²) : Tendsto (fun h : ℝ => h • w) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => h • w) := by fun_prop
    simpa only [zero_smul] using hc.tendsto (0 : ℝ)
  have hx := axis x
  have hy := axis y
  have hxy : Tendsto (fun h : ℝ => h • x + h • y) (𝓝 0) (𝓝 0) := by
    simpa using hx.add hy
  filter_upwards [hx.eventually loss, hy.eventually loss, hxy.eventually loss] with h bx by' bxy
  have not_cover : ¬ K ⊆ (bad (h • x) ∪ bad (h • y)) ∪ bad (h • x + h • y) := by
    intro cover
    apply (not_lt_of_ge (measure_mono (μ := volume) cover))
    calc
      volume ((bad (h • x) ∪ bad (h • y)) ∪ bad (h • x + h • y))
          ≤ volume (bad (h • x) ∪ bad (h • y)) + volume (bad (h • x + h • y)) :=
            measure_union_le _ _
      _ ≤ (volume (bad (h • x)) + volume (bad (h • y))) + volume (bad (h • x + h • y)) :=
            add_le_add (measure_union_le _ _) le_rfl
      _ ≤ e + e + e := add_le_add (add_le_add bx.le by'.le) bxy.le
      _ < volume K := three
  obtain ⟨a, ha, good⟩ := Set.not_subset.mp not_cover
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · by_contra hbad
    exact good (.inl (.inl ⟨ha, hbad⟩))
  · by_contra hbad
    exact good (.inr ⟨ha, hbad⟩)
  · by_contra hbad
    exact good (.inl (.inr ⟨ha, hbad⟩))

/-- An explicit axis-parallel rectangle of aspect ratio `r`. -/
theorem isRectangle_axis (a : ℝ²) {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    IsRectangle a (a + h • !₂[r, 0]) (a + (h • !₂[r, 0] + h • !₂[0, 1]))
      (a + h • !₂[0, 1]) r := by
  have d1 : dist a (a + h • !₂[r, 0]) = h * r := by
    rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply]
    rw [Real.sqrt_sq (by positivity), abs_of_pos hh, abs_of_pos hr]
  have d2 : dist (a + h • !₂[r, 0]) (a + (h • !₂[r, 0] + h • !₂[0, 1])) = h := by
    rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply]
    rw [Real.sqrt_sq hh.le]
  refine ⟨by abel, ?_, ?_, ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    simp [Fin.sum_univ_two, Real.dist_eq, PiLp.add_apply, PiLp.smul_apply, sq_abs]
  · intro e
    have := congrArg (dist a) e
    rw [dist_self, d1] at this
    exact (mul_pos hh hr).ne' this.symm
  · intro e
    have := congrArg (dist (a + h • !₂[r, 0])) e
    rw [dist_self, d2] at this
    exact hh.ne' this.symm
  · rw [d1, d2]
    field_simp

/-- Unconditional: a Jordan curve (indeed any continuous map from the circle) whose trace has
positive area inscribes rectangles of every aspect ratio. -/
theorem rectangle_of_positive_trace (γ : Circle → ℝ²) (hc : Continuous γ)
    (hm : 0 < volume (Set.range γ)) (r : ℝ) (hr : 0 < r) :
    ∃ t₁ t₂ t₃ t₄ : Circle, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r := by
  have hK := isCompact_range hc
  obtain ⟨δ, hδ, inside⟩ := Metric.eventually_nhds_iff.mp
    (positive_area_overlap (Set.range γ) hK hm !₂[r, 0] !₂[0, 1])
  have hh : 0 < δ / 2 := half_pos hδ
  obtain ⟨a, ⟨p, hp⟩, ⟨q, hq⟩, ⟨u, hu⟩, ⟨s, hs⟩⟩ :=
    inside (y := δ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh]
      exact half_lt_self hδ)
  refine ⟨p, q, u, s, ?_⟩
  rw [hp, hq, hu, hs]
  exact isRectangle_axis a hh hr

theorem main : H1 → H2 → OMA.R_InscribedSquare_inscribed_rectangle_problem_R1.H2 := by
  intro h1 h2 γ hγ h0 hd r hr
  by_cases hnull : volume (Set.range γ) = 0
  · rcases hr.lt_or_eq with hlt | heq
    · exact h2 γ hγ hnull h0 hd r hlt
    · subst heq
      exact h1 γ hγ hnull h0 hd
  · exact rectangle_of_positive_trace γ hγ.continuous (pos_iff_ne_zero.mpr hnull) r
      (by linarith)

/-- Both hypotheses are implied by the reduced statement. -/
theorem converse : OMA.R_InscribedSquare_inscribed_rectangle_problem_R1.H2 → H1 ∧ H2 :=
  fun h => ⟨fun γ hγ _ h0 hd => h γ hγ h0 hd 1 le_rfl,
    fun γ hγ _ h0 hd r hr => h γ hγ h0 hd r hr.le⟩

end OMA.R_InscribedSquare_inscribed_rectangle_problem_R1_H2_R1

