import OMAStatements.S_mo_162901
import Mathlib

open OMA.S_mo_162901

theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by
  intro X d d₀ α β ⟨hd0, hdsym, hdtri⟩ ⟨hd₀0, hd₀sym, hd₀tri⟩ ⟨hα, hαβ, hrel⟩
  constructor
  · intro x y
    have h := hrel x y x
    simp only [defect, hdsym y x, hd₀sym y x, (hd0 x x).mpr rfl, (hd₀0 x x).mpr rfl, sub_zero] at h
    constructor <;> linarith
  · intro x y z
    have h := hrel x y z
    have hd_nn : 0 ≤ defect d x y z := by
      unfold defect
      linarith [hdtri x y z]
    have hd₀_nn : 0 ≤ defect d₀ x y z := by
      unfold defect
      linarith [hd₀tri x y z]
    constructor
    · intro h0
      rw [h0] at h
      nlinarith
    · intro h0
      rw [h0, mul_zero, mul_zero] at h
      linarith
