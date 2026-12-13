import OMAStatements.S_arxiv_2012_02751
import Mathlib

open Filter Topology

namespace OMA.P201202751

theorem key {X : Type*} [TopologicalSpace X] [T1Space X] {ι : Type*} [LinearOrder ι]
    [Nonempty ι] (f : ι → X) (x : X) (hc : (Set.range f).Countable)
    (hf : Tendsto f atTop (𝓝 x)) :
    x ∈ Set.range f ∨ ∃ u : ℕ → X, (∀ n, u n ∈ Set.range f) ∧ Tendsto u atTop (𝓝 x) := by
  by_cases hA : ∃ d ∈ Set.range f, ∀ i, ∃ j, i ≤ j ∧ f j = d
  · left
    obtain ⟨d, hd, hcof⟩ := hA
    by_contra hx
    have hne : x ≠ d := fun h => hx (h ▸ hd)
    have hev : ∀ᶠ j in atTop, f j ≠ d := hf (isOpen_ne.mem_nhds hne)
    obtain ⟨i, hi⟩ := eventually_atTop.mp hev
    obtain ⟨j, hij, hj⟩ := hcof i
    exact hi j hij hj
  · right
    push Not at hA
    choose! b hb using hA
    obtain ⟨e, he⟩ := hc.exists_eq_range (Set.range_nonempty f)
    let s : ℕ → ι := fun n =>
      (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun k => b (e k))
    have hs : Tendsto s atTop atTop := by
      rw [tendsto_atTop]
      intro i
      have hmem : f i ∈ Set.range e := he ▸ ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := hmem
      have hlt : i < b (f i) := by
        by_contra hle
        push Not at hle
        exact hb (f i) ⟨i, rfl⟩ i hle rfl
      rw [eventually_atTop]
      refine ⟨k, fun n hn => ?_⟩
      have h1 : b (e k) ≤ s n :=
        Finset.le_sup' (fun k => b (e k)) (Finset.mem_range.mpr (by omega))
      rw [hk] at h1
      exact (hlt.trans_le h1).le
    exact ⟨f ∘ s, fun n => ⟨s n, rfl⟩, hf.comp hs⟩

end OMA.P201202751

open OMA.P201202751 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02751.main := by
  intro X _ _ hP A hA z hz
  by_contra hzB
  obtain ⟨t, htz, htc, htB⟩ :=
    exists_mem_nhds_isClosed_subset (isClosed_closure.isOpen_compl.mem_nhds hzB)
  have hD : IsClosed (A ∩ t) := by
    apply hP
    intro κ _ _ f x hf hfx
    have hxt : x ∈ t := htc.mem_of_tendsto hfx (Eventually.of_forall fun i => (hf i).2)
    by_contra hxD
    have hxA : x ∉ A := fun h => hxD ⟨h, hxt⟩
    have hcnt : (Set.range f).Countable :=
      (hA.mono Set.inter_subset_left).mono (by rintro _ ⟨i, rfl⟩; exact hf i)
    rcases key f x hcnt hfx with h | ⟨u, hu, hut⟩
    · obtain ⟨i, rfl⟩ := h
      exact hxD (hf i)
    · apply htB hxt
      apply subset_closure
      refine ⟨⟨u, fun n => ?_, hut⟩, hxA⟩
      obtain ⟨i, hi⟩ := hu n
      rw [← hi]
      exact (hf i).1
  have hzD : z ∈ closure (A ∩ t) := by
    rw [mem_closure_iff_nhds]
    intro N hN
    obtain ⟨w, hw⟩ := (mem_closure_iff_nhds.mp hz.1) (N ∩ t) (Filter.inter_mem hN htz)
    exact ⟨w, hw.1.1, hw.2, hw.1.2⟩
  rw [hD.closure_eq] at hzD
  exact hz.2 hzD.1
