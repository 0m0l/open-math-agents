import OMAStatements.S_arxiv_1905_09516
import Mathlib

open Filter MeasureTheory
open scoped Topology

open OMA.S_arxiv_1905_09516 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516.main := by
  intro G _ _ _ _ _ _ _ μ _ φ hφ
  have hsub : ∀ (U : Set G) (n : ℕ), cotrajectory φ U n ⊆ U := by
    intro U n x hx
    have := Set.mem_iInter₂.mp hx 0 (Finset.mem_range.mpr (Nat.succ_pos n))
    exact this
  have hfin : ∀ (U : CompactNeighborhoods G) (n : ℕ), μ (cotrajectory φ U.val n) ≠ ⊤ := by
    intro U n
    exact ((measure_mono (hsub U.val n)).trans_lt U.2.1.measure_lt_top).ne
  have hpos : ∀ (U : CompactNeighborhoods G) (n : ℕ), 0 < μ.real (cotrajectory φ U.val n) := by
    intro U n
    have hnhds : cotrajectory φ U.val n ∈ 𝓝 (1 : G) := by
      unfold cotrajectory
      refine (Filter.biInter_finset_mem (Finset.range (n + 1))).2 fun i _ => ?_
      have hc : Continuous ((φ : G → G)^[i]) := hφ.iterate i
      have h1 : ((φ : G → G)^[i]) 1 = 1 := Function.iterate_fixed (map_one φ) i
      apply hc.continuousAt.preimage_mem_nhds
      rw [h1]
      exact U.2.2
    have hμ : 0 < μ (cotrajectory φ U.val n) := by
      have h1 : 0 < μ (interior (cotrajectory φ U.val n)) :=
        isOpen_interior.measure_pos μ ⟨1, mem_interior_iff_mem_nhds.2 hnhds⟩
      exact h1.trans_le (measure_mono interior_subset)
    exact ENNReal.toReal_pos hμ.ne' (hfin U n)
  have hmono : ∀ U V : CompactNeighborhoods G, U.val ⊆ V.val →
      localEntropy μ φ V.val ≤ localEntropy μ φ U.val := by
    intro U V hUV
    unfold localEntropy
    refine Filter.limsup_le_limsup ?_
    · refine Filter.Eventually.of_forall fun n => ?_
      have hsubset : cotrajectory φ U.val n ⊆ cotrajectory φ V.val n := by
        unfold cotrajectory
        exact Set.iInter₂_mono fun i _ => Set.preimage_mono hUV
      have hle : μ.real (cotrajectory φ U.val n) ≤ μ.real (cotrajectory φ V.val n) :=
        measureReal_mono hsubset (hfin V n)
      have hlog := Real.log_le_log (hpos U n) hle
      apply EReal.div_le_div_right_of_nonneg
      · exact_mod_cast (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
      · rw [EReal.neg_le_neg_iff]
        exact_mod_cast hlog
  refine ⟨hmono, ?_⟩
  intro B hB
  apply le_antisymm
  · refine iSup_le fun U => ?_
    obtain ⟨V, hV, hVU⟩ := hB U
    exact (hmono V U hVU).trans (le_iSup (fun V : B => localEntropy μ φ V.val.val) ⟨V, hV⟩)
  · refine iSup_le fun V => ?_
    exact le_iSup (fun U : CompactNeighborhoods G => localEntropy μ φ U.val) V.val
