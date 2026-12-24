import OMAStatements.S_mo_158132
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_158132.main := by
  refine ⟨?_, Rat.denseRange_cast, (Set.countable_range _).measure_zero _⟩
  intro X _ _ Φ hΦ a b
  intro S
  have hK : IsClosed {p : Set.Icc a b × X | Φ ((p.1 : ℝ), p.2) = p.2} :=
    isClosed_eq (hΦ.comp (by fun_prop)) continuous_snd
  have hSeq : S = Prod.snd '' {p : Set.Icc a b × X | Φ ((p.1 : ℝ), p.2) = p.2} := by
    ext x
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨(⟨t, ht⟩, x), h, rfl⟩
    · rintro ⟨⟨t, y⟩, h, rfl⟩
      exact ⟨t, t.2, h⟩
  have hS : IsClosed S := by
    rw [hSeq]
    exact isClosedMap_snd_of_compactSpace _ hK
  refine ⟨hS, fun hd x => ?_⟩
  have : closure S = Set.univ := hd.closure_eq
  rw [hS.closure_eq] at this
  rw [this]
  trivial
