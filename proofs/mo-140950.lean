import OMAStatements.S_mo_140950
import Mathlib

open MeasureTheory TopologicalSpace

namespace Fab3

theorem core {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (R : ℝ → (V →L[ℝ] ℝ))
    (H : ∀ v : ℝ → V, MemLp v 2 μ → ∀ᵐ t ∂μ, R t (v t) = 0)
    {ι : Type} [Countable ι] (v : ι → V)
    (hfam : ∀ᵐ t ∂μ, (∀ i, R t (v i) = 0) → R t = 0) :
    ∃ N : Set ℝ, MeasurableSet N ∧ μ N = 0 ∧ ∀ t ∉ N, ∀ w : V, R t w = 0 := by
  have h1 : ∀ i, ∀ᵐ t ∂μ, R t (v i) = 0 := fun i => H (fun _ => v i) (memLp_const _)
  have h2 : ∀ᵐ t ∂μ, ∀ i, R t (v i) = 0 := ae_all_iff.mpr h1
  have h3 : ∀ᵐ t ∂μ, R t = 0 := by
    filter_upwards [h2, hfam] with t ht hf using hf ht
  refine ⟨toMeasurable μ {t | ¬ R t = 0}, measurableSet_toMeasurable _ _, ?_, ?_⟩
  · rw [measure_toMeasurable]; exact ae_iff.mp h3
  · intro t ht w
    have : R t = 0 := by
      by_contra hne
      exact ht (subset_toMeasurable _ _ hne)
    rw [this]; rfl

end Fab3

theorem OMA.solution : type_of% @OMA.S_mo_140950.main := by
  intro V _ _ T R μ hcase
  constructor
  · intro H
    rcases hcase with hsep | hmeas
    · haveI := hsep
      refine Fab3.core μ R H (denseSeq V) (Filter.Eventually.of_forall fun t hall => ?_)
      have h : (R t : V → ℝ) = ((0 : V →L[ℝ] ℝ) : V → ℝ) :=
        (denseRange_denseSeq V).equalizer (R t).continuous (0 : V →L[ℝ] ℝ).continuous
          (funext fun k => by simpa using hall k)
      exact DFunLike.coe_injective h
    · obtain ⟨S, ⟨c, hc, hSc⟩, hae⟩ := hmeas.isSeparable_ae_range
      have hx : ∀ φ : V →L[ℝ] ℝ, ∃ x : V, φ ≠ 0 → ‖φ‖ / 2 * ‖x‖ < ‖φ x‖ := by
        intro φ
        by_cases h : φ = 0
        · exact ⟨0, fun h' => absurd h h'⟩
        · have hpos := norm_pos_iff.mpr h
          obtain ⟨x, hx⟩ := φ.exists_mul_lt_of_lt_opNorm (by linarith : (0 : ℝ) ≤ ‖φ‖ / 2)
            (by linarith : ‖φ‖ / 2 < ‖φ‖)
          exact ⟨x, fun _ => hx⟩
      choose xf hxf using hx
      haveI : Countable c := hc.to_subtype
      refine Fab3.core μ R H (fun i : c => xf i.1) ?_
      filter_upwards [hae] with t ht hall
      by_contra hne
      have hpos : 0 < ‖R t‖ := norm_pos_iff.mpr hne
      obtain ⟨φ, hφc, hφ⟩ := Metric.mem_closure_iff.mp (hSc ht) (‖R t‖ / 4) (by linarith)
      rw [dist_eq_norm] at hφ
      have hn : ‖R t‖ ≤ ‖R t - φ‖ + ‖φ‖ := by
        have := norm_add_le (R t - φ) φ
        simpa using this
      have hφ0 : φ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hn; rw [h0] at hφ; simp at hφ; linarith
      have h1 := hxf φ hφ0
      have h2 : R t (xf φ) = 0 := hall ⟨φ, hφc⟩
      have h3 : ‖φ (xf φ)‖ ≤ ‖R t - φ‖ * ‖xf φ‖ := by
        have := (R t - φ).le_opNorm (xf φ)
        rw [sub_apply, h2, zero_sub, norm_neg] at this
        exact this
      have hx0 := norm_nonneg (xf φ)
      have hφn := norm_nonneg φ
      nlinarith
  · rintro ⟨N, hN, hN0, hNz⟩ v _
    have : ∀ᵐ t ∂μ, t ∉ N := (measure_eq_zero_iff_ae_notMem).mp hN0
    filter_upwards [this] with t ht using hNz t ht (v t)
