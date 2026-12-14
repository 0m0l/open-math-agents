import OMAStatements.S_mo_487326
import Mathlib
open Set
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487326.main) := by
  intro h
  obtain ⟨U, hU, h0, hs⟩ := (h ℚ 0 2 6).2 ⟨univ, isOpen_univ, trivial, fun _ p => by
    rw [show p.map continuous_subtype_val = Path.refl (0 : ℚ) from Path.ext (funext fun t => (isPreconnected_range (p.map continuous_subtype_val).continuous).subsingleton ⟨t, rfl⟩ ⟨0, (p.map _).source⟩)]⟩
  exact not_isOpen_singleton (0 : ℚ) (by rwa [((isPreconnected_iff_preconnectedSpace.2 inferInstance : IsPreconnected U).subsingleton).eq_singleton_of_mem h0] at hU)
