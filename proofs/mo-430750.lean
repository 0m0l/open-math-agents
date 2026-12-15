import OMAStatements.S_mo_430750
import Mathlib

open OMA.S_mo_430750 in
theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  refine ⟨?_, ?_⟩
  · intro W X Y _ _ f g h hh hc
    obtain ⟨_, A, B, hA, hB, hAB⟩ := hh
    obtain ⟨C, hC⟩ := hc
    refine ⟨A * C + B, fun w => ?_⟩
    have h1 := hAB (f w) (g w)
    have h2 := hC w
    simp only [Function.comp] at h2
    nlinarith
  · refine ⟨id, fun _ => 0, fun _ => 0, ⟨1, 0, le_refl _, le_refl _, fun x y => by simp⟩,
      ⟨1, 0, le_refl _, le_refl _, fun x y => by simp⟩,
      ⟨1, 0, le_refl _, le_refl _, fun x y => by simp⟩, ⟨0, fun x => by simp⟩, ?_⟩
    rintro ⟨C, hC⟩
    have := hC (|C| + 1)
    simp [Real.dist_eq] at this
    have : |(|C| + 1)| = |C| + 1 := abs_of_pos (by positivity)
    linarith [le_abs_self C]
