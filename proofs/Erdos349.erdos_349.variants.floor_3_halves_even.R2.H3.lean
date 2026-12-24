import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2
import Mathlib

open Filter

theorem OMA_iter_infinite {α : Type*} [LinearOrder α] (S : Set α) (h0 : ∃ n, n ∈ S)
    (hs : ∀ n, n ∈ S → ∃ n', n' ∈ S ∧ n < n') : S.Infinite := by
  intro hfin
  obtain ⟨n0, hn0⟩ := h0
  have hne : hfin.toFinset.Nonempty := ⟨n0, hfin.mem_toFinset.mpr hn0⟩
  have hm : hfin.toFinset.max' hne ∈ S := hfin.mem_toFinset.mp (Finset.max'_mem _ hne)
  obtain ⟨n', hn', hlt⟩ := hs _ hm
  have hle : n' ≤ hfin.toFinset.max' hne := Finset.le_max' _ _ (hfin.mem_toFinset.mpr hn')
  exact absurd hlt (not_lt.mpr hle)

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2.H3 := by
  unfold OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2.H3
  intro h0 hs
  exact OMA_iter_infinite _ h0 hs
