import OMAStatements.S_mo_297232
import Mathlib.Tactic.Ring

open OMA.S_mo_297232

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_297232.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    cases x
    simp only [ChowGr24.add, ChowGr24.mul, schub1, ChowGr24.mk.injEq]
    repeat' apply And.intro
    all_goals ring
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro c h
    cases c
    simp only [PluckerVec.mk.injEq]
    exact ⟨by simpa [linearForm] using h ⟨1, 0, 0, 0, 0, 0⟩ rfl,
           by simpa [linearForm] using h ⟨0, 1, 0, 0, 0, 0⟩ rfl,
           by simpa [linearForm] using h ⟨0, 0, 1, 0, 0, 0⟩ rfl,
           by simpa [linearForm] using h ⟨0, 0, 0, 1, 0, 0⟩ rfl,
           by simpa [linearForm] using h ⟨0, 0, 0, 0, 1, 0⟩ rfl,
           by simpa [linearForm] using h ⟨0, 0, 0, 0, 0, 1⟩ rfl⟩
  · refine ⟨⟨1, 1, 0, 0, 1, 1⟩, ⟨1, -1, 0, 0, -1, 1⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro a b ha _ he
      simp only [PluckerVec.mk.injEq, mul_one, mul_neg_one] at he
      have h₁ := he.1
      have h₂ := he.2.1
      omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p h i j
      simp [pluckerQuadric, h, i, j]
    · intro p h i j
      simp [pluckerQuadric, h, i, j]
    · rintro ⟨a, b, c, d, e, f⟩
      simp only [PluckerVec.mk.injEq]
      exact fun hd he hf ha hb hc => ⟨ha, hb, hc, hd, he, hf⟩
    · intro h
      exact absurd (congrArg ChowGr24.c2 h) (show (1 : Int) ≠ 0 by decide)
    · intro h
      exact absurd (congrArg ChowGr24.c11 h) (show (1 : Int) ≠ 0 by decide)
