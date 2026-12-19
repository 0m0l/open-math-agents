import OMAReductions.R_mo_440308_R1
import Mathlib

open Filter Set Topology

/-- In any T1 topological space, if a real-valued function has only finitely many
local maxima, then every local maximum is strict. -/
theorem OMA.solution : OMA.R_mo_440308_R1.H2 := by
  intro X _ _ f hfin y hy
  rcases mem_nhds_iff.mp hy with ⟨U, hUsub, hUopen, hyU⟩
  have hFclosed : IsClosed ({z | IsLocalMax f z} \ {y}) :=
    (hfin.subset Set.sdiff_subset).isClosed
  have hmem : U ∩ ({z | IsLocalMax f z} \ {y})ᶜ ∈ 𝓝 y :=
    (hUopen.inter hFclosed.isOpen_compl).mem_nhds ⟨hyU, fun h => h.2 rfl⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hmem,
    eventually_mem_nhdsWithin] with z hz hzne
  have hf_le : f z ≤ f y := hUsub hz.1
  have hf_ne : f z ≠ f y := by
    intro hfeq
    apply hz.2
    refine ⟨?_, hzne⟩
    have hUz : U ∈ 𝓝 z := hUopen.mem_nhds hz.1
    filter_upwards [hUz] with w hw
    simpa [hfeq] using hUsub hw
  exact lt_of_le_of_ne hf_le hf_ne
