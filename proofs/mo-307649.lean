import OMAStatements.S_mo_307649

open OMA.S_mo_307649
open TopologicalSpace

namespace OMA.P_mo_307649

theorem compact_metrizable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] [TopologicalSpace X] [CompactSpace X]
    (f : X → WeakSpace ℝ E) (hf : Continuous f) (hi : Function.Injective f) :
    MetrizableSpace X := by
  classical
  choose g hg hg' using fun i : ℕ => exists_dual_vector'' ℝ (denseSeq E i)
  let h : ℕ → X → ℝ := fun i x => g i ((toWeakSpace ℝ E).symm (f x))
  apply Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating h
  · intro i
    exact (WeakBilin.eval_continuous (topDualPairing ℝ E).flip (g i)).comp hf
  · intro x y hxy
    by_contra! hh
    let a : E := (toWeakSpace ℝ E).symm (f x)
    let b : E := (toWeakSpace ℝ E).symm (f y)
    let z := a - b
    have hz : z ≠ 0 := sub_ne_zero.mpr (fun hab => hxy (hi ((toWeakSpace ℝ E).symm.injective hab)))
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    obtain ⟨i, hd⟩ := (denseRange_denseSeq E).exists_dist_lt z (show 0 < ‖z‖ / 2 by positivity)
    have he : g i a = g i b := hh i
    have hzero : g i z = 0 := by simp [z, map_sub, he]
    have hb := (g i).le_opNorm (z - denseSeq E i)
    rw [map_sub, hzero, hg' i, zero_sub, norm_neg, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hb
    rw [dist_eq_norm] at hd
    have hle : ‖denseSeq E i‖ ≤ ‖z - denseSeq E i‖ :=
      hb.trans (by simpa using (mul_le_mul_of_nonneg_right (hg i) (norm_nonneg (z - denseSeq E i))))
    have ht : ‖z‖ ≤ ‖z - denseSeq E i‖ + ‖denseSeq E i‖ := by
      simpa using norm_add_le (z - denseSeq E i) (denseSeq E i)
    linarith

end OMA.P_mo_307649

theorem OMA.solution : type_of% @OMA.S_mo_307649.main := by
  intro n Ω hΩ S hS
  haveI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  haveI : SecondCountableTopology (L1 Ω) := inferInstance
  haveI : SeparableSpace (GraphData Ω) := inferInstance
  haveI : CompactSpace (closure S : Set (WeakSobolev Ω)) := isCompact_iff_compactSpace.mp hS
  haveI : MetrizableSpace (closure S : Set (WeakSobolev Ω)) :=
    OMA.P_mo_307649.compact_metrizable
      (fun x => x.val.val)
      (continuous_subtype_val.comp continuous_subtype_val)
      (Subtype.val_injective.comp Subtype.val_injective)
  exact (Topology.IsEmbedding.inclusion (subset_closure : S ⊆ closure S)).metrizableSpace
