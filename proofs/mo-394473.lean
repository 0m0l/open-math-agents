import OMAStatements.S_mo_394473
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_394473.main := by
  intro X A _ _ hX f
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h x y hxy => ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro x
    exact ⟨{y | Joined x y}, hX x, Joined.refl x, fun y hy => (h x y hy).symm⟩
  · obtain ⟨p⟩ := hxy
    have h2 := (h.comp_continuous p.continuous).apply_eq_of_isPreconnected
      isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ 1)
    simpa using h2
