import OMAStatements.S_mo_158132
import Mathlib.Topology.Maps.Proper.Basic

theorem OMA.solution : type_of% @OMA.S_mo_158132.main := by
  constructor
  · intro X _ _ Φ hΦ a b S
    have hS : IsClosed S := by
      let F : Set (Set.Icc a b × X) := {p | Φ (p.1.val, p.2) = p.2}
      have hF : IsClosed F :=
        isClosed_eq (hΦ.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_snd)) continuous_snd
      have heq : S = Prod.snd '' F := by
        ext x
        constructor
        · rintro ⟨t, ht, hx⟩
          exact ⟨(⟨t, ht⟩, x), hx, rfl⟩
        · rintro ⟨⟨t, y⟩, hy, rfl⟩
          exact ⟨t.val, t.property, hy⟩
      rw [heq]
      exact isClosedMap_snd_of_compactSpace F hF
    refine ⟨hS, fun hd x => ?_⟩
    simpa only [hS.closure_eq] using hd x
  · exact ⟨Rat.denseRange_cast, (Set.countable_range _).measure_zero _⟩
