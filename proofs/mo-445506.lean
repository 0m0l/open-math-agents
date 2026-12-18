import OMAStatements.S_mo_445506
import Mathlib

open Set Real

theorem OMA.solution : type_of% @OMA.S_mo_445506.main := by
  rintro p (rfl | rfl)
  · refine infinite_of_injOn_mapsTo (f := fun t : ℚ => (t, 1 - t))
      (fun _ _ _ _ => congrArg Prod.fst) ?_ (Ioo_infinite (zero_lt_one' ℚ))
    rintro t ⟨h0, h1⟩
    simp only [rpow_one]
    exact ⟨h0, h1, by linarith, by linarith, by push_cast; ring⟩
  · refine infinite_of_injOn_mapsTo (f := fun t : ℚ => (2 * t / (1 + t ^ 2), (1 - t ^ 2) / (1 + t ^ 2)))
      (Function.LeftInverse.injective (g := fun q => q.1 / (1 + q.2)) fun t => ?_).injOn
      ?_ (Ioo_infinite (zero_lt_one' ℚ))
    · have : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp; ring
    · rintro t ⟨h0, h1⟩
      have hD : 0 < 1 + t ^ 2 := by positivity
      simp only [rpow_two]
      refine ⟨by positivity, (div_lt_one hD).2 (by nlinarith), div_pos (by nlinarith) hD,
        (div_lt_one hD).2 (by nlinarith), ?_⟩
      push_cast; field_simp; ring
