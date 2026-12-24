import OMAStatements.S_mo_148994
import Mathlib

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_148994.main := by
  intro X I _ K hcl hco
  have key : OMA.S_mo_148994.QuasiNet K → ∀ C : Set X, IsCompact C → ∃ s : Set I, s.Finite ∧ C ⊆ ⋃ i ∈ s, K i := by
    intro h C hC
    choose s hs hx hn using h
    obtain ⟨t, _, ht⟩ := hC.elim_nhds_subcover (fun x => ⋃ i ∈ s x, K i) (fun x _ => hn x)
    refine ⟨⋃ x ∈ t, s x, t.finite_toSet.biUnion (fun x _ => hs x), ?_⟩
    intro y hy
    have := ht hy
    simp only [mem_iUnion] at this ⊢
    obtain ⟨x, hxt, i, hi, hyi⟩ := this
    exact ⟨i, ⟨x, hxt, hi⟩, hyi⟩
  refine ⟨⟨fun h => ⟨fun x => ?_, key h⟩, ?_⟩, ?_⟩
  · obtain ⟨s, hs, _, hn⟩ := h x
    exact ⟨_, hn, hs.isCompact_biUnion (fun i _ => hco i)⟩
  · rintro ⟨h1, h2⟩ x
    obtain ⟨C, hC, hCc⟩ := h1 x
    obtain ⟨s, hs, hsub⟩ := h2 C hCc
    refine ⟨{i | i ∈ s ∧ x ∈ K i}, hs.subset (fun i hi => hi.1), fun i hi => hi.2, ?_⟩
    have hF : IsClosed (⋃ i ∈ {i | i ∈ s ∧ x ∉ K i}, K i) :=
      (hs.subset (fun i hi => hi.1)).isClosed_biUnion (fun i _ => hcl i)
    have hxF : x ∉ ⋃ i ∈ {i | i ∈ s ∧ x ∉ K i}, K i := by
      simp only [mem_iUnion, not_exists]
      intro i hi h
      exact hi.2 h
    refine Filter.mem_of_superset (Filter.inter_mem hC (hF.isOpen_compl.mem_nhds hxF)) ?_
    rintro y ⟨hyC, hyF⟩
    have := hsub hyC
    simp only [mem_iUnion] at this ⊢
    obtain ⟨i, hi, hyi⟩ := this
    by_cases hxi : x ∈ K i
    · exact ⟨i, ⟨hi, hxi⟩, hyi⟩
    · exact absurd (mem_biUnion (show i ∈ {i | i ∈ s ∧ x ∉ K i} from ⟨hi, hxi⟩) hyi) hyF
  · intro h F
    refine ⟨fun hF i => hF.inter (hcl i), fun hF => ?_⟩
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨s, hs, _, hn⟩ := h x
    have hG : IsClosed (⋃ i ∈ s, F ∩ K i) := hs.isClosed_biUnion (fun i _ => hF i)
    have hxG : x ∉ ⋃ i ∈ s, F ∩ K i := by
      simp only [mem_iUnion, not_exists]
      intro i _ h
      exact hx h.1
    refine Filter.mem_of_superset (Filter.inter_mem hn (hG.isOpen_compl.mem_nhds hxG)) ?_
    rintro y ⟨hy, hyG⟩ hyF
    simp only [mem_iUnion] at hy
    obtain ⟨i, hi, hyi⟩ := hy
    exact hyG (mem_biUnion hi ⟨hyF, hyi⟩)
