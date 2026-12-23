import OMAReductions.R_Erdos876_erdos_876_parts_i_R1
import Mathlib

open Filter in
theorem OMA.solution : OMA.R_Erdos876_erdos_876_parts_i_R1.H1 := by
  rintro ⟨a, N, ha0, ha, hfree, hgap⟩
  have hA : (Set.range a).Infinite := Set.infinite_range_of_injective ha.injective
  have hn : Nat.nth (· ∈ Set.range a) = a := ((Nat.nth_strictMono hA).range_inj ha).1 (Nat.range_nth_of_infinite hA)
  refine ⟨_, hA, ?_, eventually_atTop.2 ⟨N + 1, fun n h => ?_⟩⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨lt_of_lt_of_le ha0 (ha.monotone k.zero_le), fun ⟨B, hB, hs⟩ => ?_⟩
    obtain ⟨s, h, rfl⟩ := Finset.subset_set_image_iff.1 (show ↑B ⊆ a '' ↑(Finset.range k) from fun x hx => by
      obtain ⟨⟨j, rfl⟩, h⟩ := hB hx
      exact ⟨j, by simpa using ha.lt_iff_lt.1 h, rfl⟩)
    exact hfree k s h (by rw [hs, Finset.sum_image ha.injective.injOn])
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show Nat.nth _ (m + 1) - Nat.nth _ (m + 1 - 1) < m + 1
  rw [hn, Nat.add_sub_cancel]
  have := hgap m (by omega)
  omega
