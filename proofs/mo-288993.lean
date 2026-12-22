import OMAStatements.S_mo_288993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_288993.main := by
  intro V _ _ G _ s t
  unfold OMA.S_mo_288993.enumerate
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ,
    true_and, Finset.mem_image, Prod.mk.injEq, Finset.subset_iff, Finset.disjoint_left]
  constructor
  · rintro ⟨s', ⟨_, hs'_ne, hs'_cl⟩, t', ⟨ht'_sub, ht'_ne, ht'_cl⟩, rfl, rfl⟩
    refine ⟨hs'_ne, ht'_ne, hs'_cl, ht'_cl, ?_, ?_⟩
    · intro v hvs hvt
      exact (ht'_sub hvt v hvs).1 rfl
    · intro v hvs w hwt
      exact (ht'_sub hwt v hvs).2
  · rintro ⟨hs_ne, ht_ne, hs_cl, ht_cl, hdisj, hno⟩
    refine ⟨s, ⟨fun _ _ => trivial, hs_ne, hs_cl⟩, t, ⟨?_, ht_ne, ht_cl⟩, rfl, rfl⟩
    intro w hwt v hvs
    exact ⟨fun h => hdisj hvs (h ▸ hwt), hno v hvs w hwt⟩
