import OMAStatements.S_mo_512356
import Mathlib

open OMA.S_mo_512356 in
theorem OMA.solution : type_of% @OMA.S_mo_512356.main := by
  refine ⟨?_, ?_⟩
  · intro A z mul p q
    constructor
    · rintro ⟨_, _, h1, h2, h3, h4⟩
      have hm := h4 0
      simp only [if_true] at hm
      have hy : ∀ j, p.y j = z := fun j => by
        have := h4 (j+1); simpa using this
      refine ⟨q.x 0, ?_, ?_, ?_⟩
      · rw [h1 0] at hm; simpa using hm
      · cases p with
        | mk px py =>
          simp only [constantChart, Chart.mk.injEq]
          exact ⟨funext h1, funext hy⟩
      · cases q with
        | mk qx qy =>
          simp only [constantChart, Chart.mk.injEq]
          refine ⟨funext fun i => ?_, funext h3⟩
          cases i with
          | zero => simp
          | succ i => simpa using h2 i
    · rintro ⟨a, ha, rfl, rfl⟩
      refine ⟨⟨1, fun i hi => ?_⟩, ⟨1, fun i hi => ?_⟩, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · simp [constantChart]; omega
      · simp [constantChart]; omega
      · simp [constantChart]
      · simp [constantChart]
      · simp [constantChart]
      · by_cases h : i = 0 <;> simp [constantChart, h, ha]
  · intro A z u add mul hu h1 h2 h3 h4
    refine ⟨constantChart (z,z) (z,u), ⟨⟨1, fun i hi => ?_⟩, ⟨1, fun i hi => ?_⟩, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩, ?_⟩
    · simp [constantChart]; omega
    · simp [constantChart]; omega
    · simp [constantChart]
    · simp [constantChart]
    · simp [constantChart]
    · by_cases h : i = 0 <;> simp [constantChart, h, dualMul, h1, h2, h3, h4]
    · simp [constantChart, hu]
