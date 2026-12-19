import OMAStatements.S_mo_140950
import Mathlib

namespace OMA.S_mo_140950_Proof

open MeasureTheory TopologicalSpace

lemma main_proof :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (T : ℝ) (R : ℝ → (V →L[ℝ] ℝ)),
      let μ := volume.restrict (Set.Icc 0 T)
      (SeparableSpace V ∨ AEStronglyMeasurable R μ) →
      ((∀ v : ℝ → V, MemLp v 2 μ → ∀ᵐ t ∂μ, R t (v t) = 0) ↔
        ∃ N : Set ℝ, MeasurableSet N ∧ μ N = 0 ∧ ∀ t ∉ N, ∀ v : V, R t v = 0) := by
  intro V _ _ T R μ hsep
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  constructor
  · intro hweak
    have hconst : ∀ v₀ : V, ∀ᵐ t ∂μ, R t v₀ = 0 := fun v₀ =>
      hweak (fun _ => v₀) (memLp_const v₀)
    rcases hsep with hV | hR
    · obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense V
      have hae : ∀ᵐ t ∂μ, ∀ d ∈ D, R t d = 0 :=
        (ae_ball_iff hDc).mpr (fun d _ => hconst d)
      obtain ⟨N, hN_sub, hN_meas, hN_null⟩ :=
        exists_measurable_superset_of_null (ae_iff.mp hae)
      refine ⟨N, hN_meas, hN_null, fun t htN v => ?_⟩
      have ht_D : ∀ d ∈ D, R t d = 0 := by
        by_contra h
        exact htN (hN_sub h)
      have heq : (R t : V → ℝ) = fun _ => (0 : ℝ) :=
        Continuous.ext_on hDd (R t).continuous continuous_const (fun d hd => ht_D d hd)
      exact congrFun heq v
    · obtain ⟨R', hR'_sm, hR_ae⟩ := hR
      have : SeparableSpace (Set.range R') := hR'_sm.isSeparable_range.separableSpace
      obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.range R')
      have hex_wit : ∀ f : Set.range R', f.1 ≠ 0 →
          ∃ v : V, (2 / 3 : ℝ) * ‖f.1‖ * ‖v‖ < ‖f.1 v‖ := by
        intro f hf0
        have hf_pos : 0 < ‖f.1‖ := norm_pos_iff.mpr hf0
        by_contra hno
        push Not at hno
        have hle : ‖f.1‖ ≤ (2 / 3 : ℝ) * ‖f.1‖ :=
          ContinuousLinearMap.opNorm_le_bound f.1 (by positivity) hno
        linarith
      let v_of : Set.range R' → V := fun f =>
        by classical exact if h : f.1 ≠ 0 then Classical.choose (hex_wit f h) else 0
      have hv_spec : ∀ f : Set.range R', f.1 ≠ 0 →
          (2 / 3 : ℝ) * ‖f.1‖ * ‖v_of f‖ < ‖f.1 (v_of f)‖ := by
        intro f hf0
        classical
        simp only [v_of, dif_pos hf0]
        exact Classical.choose_spec (hex_wit f hf0)
      have hae_D : ∀ᵐ t ∂μ, ∀ f ∈ D, R t (v_of f) = 0 :=
        (ae_ball_iff hDc).mpr (fun f _ => hconst (v_of f))
      have hae : ∀ᵐ t ∂μ, R t = R' t ∧ ∀ f ∈ D, R t (v_of f) = 0 :=
        hR_ae.and hae_D
      obtain ⟨N, hN_sub, hN_meas, hN_null⟩ :=
        exists_measurable_superset_of_null (ae_iff.mp hae)
      refine ⟨N, hN_meas, hN_null, fun t htN v => ?_⟩
      have ht_ok : R t = R' t ∧ ∀ f ∈ D, R t (v_of f) = 0 := by
        by_contra h
        exact htN (hN_sub h)
      suffices hzero : R t = 0 by
        rw [hzero]
        simp
      by_contra hRt0
      have hRt_pos : 0 < ‖R t‖ := norm_pos_iff.mpr hRt0
      obtain ⟨f, hdist, hfD⟩ :=
        Metric.dense_iff.mp hDd ⟨R' t, t, rfl⟩ (‖R t‖ / 4) (by positivity)
      have hdist'' : ‖f.1 - R' t‖ < ‖R t‖ / 4 := by
        simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hdist
      have hdist' : ‖f.1 - R t‖ < ‖R t‖ / 4 := by
        rw [← ht_ok.1] at hdist''
        exact hdist''
      have hf_norm : (3 / 4 : ℝ) * ‖R t‖ < ‖f.1‖ := by
        have htri := norm_add_le (R t - f.1) f.1
        have hsub : ‖R t - f.1‖ = ‖f.1 - R t‖ := norm_sub_rev (R t) f.1
        rw [sub_add_cancel, hsub] at htri
        linarith
      have hf0 : f.1 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hwit := hv_spec f hf0
      have hRtv : R t (v_of f) = 0 := ht_ok.2 f hfD
      have hfv_eq : f.1 (v_of f) = (f.1 - R t) (v_of f) := by
        simp [hRtv]
      have hfv_le : ‖f.1 (v_of f)‖ ≤ ‖f.1 - R t‖ * ‖v_of f‖ := by
        rw [hfv_eq]
        exact (f.1 - R t).le_opNorm (v_of f)
      have hv_pos : 0 < ‖v_of f‖ := by
        by_contra hv0
        have hv0' : ‖v_of f‖ = 0 := le_antisymm (not_lt.mp hv0) (norm_nonneg _)
        rw [hv0', norm_eq_zero.mp hv0', map_zero, norm_zero, mul_zero] at hwit
        exact lt_irrefl 0 hwit
      have hpos : 0 < ‖R t‖ * ‖v_of f‖ := mul_pos hRt_pos hv_pos
      have h1 : (1 / 2 : ℝ) * ‖R t‖ * ‖v_of f‖ < (2 / 3 : ℝ) * ‖f.1‖ * ‖v_of f‖ := by
        nlinarith
      have h2 : ‖f.1 - R t‖ * ‖v_of f‖ < (1 / 4 : ℝ) * ‖R t‖ * ‖v_of f‖ := by
        nlinarith
      nlinarith
  · rintro ⟨N, _, hN_null, hN_van⟩ v _
    rw [ae_iff]
    refine measure_mono_null (fun t ht => ?_) hN_null
    by_contra htN
    exact ht (hN_van t htN (v t))

end OMA.S_mo_140950_Proof

theorem OMA.solution : type_of% @OMA.S_mo_140950.main :=
  OMA.S_mo_140950_Proof.main_proof
