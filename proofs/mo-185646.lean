import OMAStatements.S_mo_185646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_185646.main := by
  intro K _ d n f s t
  constructor
  · rintro ⟨hst, h⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hst
    have : s i - t i ≠ 0 := sub_ne_zero.mpr hi
    refine ⟨Pi.single i (s i - t i)⁻¹, h, ?_⟩
    rw [Finset.sum_eq_single i]
    · simp [this]
    · intro b _ hb; simp [hb]
    · simp
  · rintro ⟨u, h, hu⟩
    refine ⟨?_, h⟩
    rintro rfl
    simp at hu
