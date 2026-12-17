import OMAStatements.S_arxiv_1905_09516
import Mathlib

namespace OMA.X190509516
open OMA.S_arxiv_1905_09516 Filter MeasureTheory
open scoped Topology

theorem cotMono {G : Type*} (φ : G → G) (U V : Set G) (h : U ⊆ V) (n : ℕ) :
    cotrajectory φ U n ⊆ cotrajectory φ V n := by
  intro x hx
  simp only [cotrajectory, Set.mem_iInter, Set.mem_preimage] at hx ⊢
  exact fun i hi => h (hx i hi)

theorem cotSub {G : Type*} (φ : G → G) (U : Set G) (n : ℕ) : cotrajectory φ U n ⊆ U := by
  intro x hx
  simp only [cotrajectory, Set.mem_iInter, Set.mem_preimage] at hx
  simpa using hx 0 (by simp)

theorem cotNhds {G : Type*} [Group G] [TopologicalSpace G] (φ : G →* G) (hφ : Continuous φ)
    (U : Set G) (hU : U ∈ 𝓝 (1 : G)) (n : ℕ) : cotrajectory φ U n ∈ 𝓝 (1 : G) := by
  unfold cotrajectory
  rw [Filter.biInter_finset_mem]
  intro i _
  apply (hφ.iterate i).continuousAt.preimage_mem_nhds
  rw [Function.iterate_fixed (map_one φ) i]
  exact hU

theorem anti {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (φ : G →* G) (hφ : Continuous φ)
    (U V : Set G) (hU : U ∈ 𝓝 (1 : G)) (hV : IsCompact V) (hUV : U ⊆ V) :
    localEntropy μ φ V ≤ localEntropy μ φ U := by
  unfold localEntropy
  apply limsup_le_limsup (Eventually.of_forall _)
  intro n
  have hfin : μ (cotrajectory φ V n) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (cotSub φ V n)) hV.measure_lt_top)
  have hpos : 0 < μ (cotrajectory φ U n) := μ.measure_pos_of_mem_nhds (cotNhds φ hφ U hU n)
  have hle : μ.real (cotrajectory φ U n) ≤ μ.real (cotrajectory φ V n) :=
    measureReal_mono (cotMono φ U V hUV n) hfin
  have hpos' : 0 < μ.real (cotrajectory φ U n) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (ne_of_gt hpos)
      (ne_of_lt (lt_of_le_of_lt (measure_mono (cotMono φ U V hUV n)) (lt_top_iff_ne_top.2 hfin)))
  have key : (-Real.log (μ.real (cotrajectory φ V n))) / ((n : ℝ) + 1) ≤
      (-Real.log (μ.real (cotrajectory φ U n))) / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hpos' hle)) (by positivity)
  exact EReal.coe_le_coe_iff.2 key

end OMA.X190509516

open OMA.S_arxiv_1905_09516 OMA.X190509516 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516.main := by
  intro G _ _ _ _ _ _ _ μ _ φ hφ
  have p1 : ∀ U V : CompactNeighborhoods G, U.val ⊆ V.val →
      localEntropy μ φ V.val ≤ localEntropy μ φ U.val :=
    fun U V h => anti μ φ hφ U.val V.val U.2.2 V.2.1 h
  refine ⟨p1, ?_⟩
  intro B hB
  apply le_antisymm
  · apply iSup_le
    intro U
    obtain ⟨V, hVB, hVU⟩ := hB U
    exact le_trans (p1 V U hVU) (le_iSup (fun W : B => localEntropy μ φ W.val.val) ⟨V, hVB⟩)
  · apply iSup_le
    intro V
    exact le_iSup (fun U : CompactNeighborhoods G => localEntropy μ φ U.val) V.val
