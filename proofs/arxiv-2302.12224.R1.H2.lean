import OMAReductions.R_arxiv_2302_12224_R1
import Mathlib
open MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_arxiv_2302_12224_R1.H2 := by
  classical
  intro Ω _ ν _ A f ht
  let B (n : ℕ) := {ω | ∀ j, ∃ i ≤ n, f ω i = f ω j}
  have avoid : ∀ᵐ ω ∂ν, ∀ n, ω ∉ B n := by
    refine ae_all_iff.mpr fun n => ?_
    have lim : Tendsto (fun j => ∑ i ∈ Finset.range (n+1),
        ν.real {ω | f ω i = f ω j}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (n+1)) (fun i _ => ht i)
    have h : ν.real (B n) ≤ 0 := by
      apply ge_of_tendsto lim
      filter_upwards with j
      refine le_trans (measureReal_mono ?_ (measure_ne_top ν _)) (measureReal_biUnion_finset_le
        (Finset.range (n+1)) (fun i => {ω | f ω i = f ω j}))
      intro ω hw
      obtain ⟨i,hi,e⟩ := hw j
      exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),e⟩
    have hz : ν (B n) = 0 := (measureReal_eq_zero_iff (measure_ne_top ν _)).mp (le_antisymm h measureReal_nonneg)
    simpa [ae_iff] using hz
  filter_upwards [avoid] with ω hw
  intro fin
  obtain ⟨n,hn⟩ := (fin.image (Function.invFun (f ω))).bddAbove
  apply hw n
  intro j
  exact ⟨_,hn (Set.mem_image_of_mem _ (Set.mem_range_self j)),Function.invFun_eq ⟨j,rfl⟩⟩
