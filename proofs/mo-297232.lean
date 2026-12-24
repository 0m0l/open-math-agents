import OMAStatements.S_mo_297232
import Mathlib

open OMA.S_mo_297232 in
theorem OMA.solution : type_of% @OMA.S_mo_297232.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨x0, x1, x2, x11, x21, x22⟩ := x
    obtain ⟨y0, y1, y2, y11, y21, y22⟩ := y
    obtain ⟨z0, z1, z2, z11, z21, z22⟩ := z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [ChowGr24.add, ChowGr24.mul, schub1, ChowGr24.mk.injEq] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro c hc
    obtain ⟨c12, c13, c14, c23, c24, c34⟩ := c
    have h1 := hc ⟨1, 0, 0, 0, 0, 0⟩ (by simp [pluckerQuadric])
    have h2 := hc ⟨0, 1, 0, 0, 0, 0⟩ (by simp [pluckerQuadric])
    have h3 := hc ⟨0, 0, 1, 0, 0, 0⟩ (by simp [pluckerQuadric])
    have h4 := hc ⟨0, 0, 0, 1, 0, 0⟩ (by simp [pluckerQuadric])
    have h5 := hc ⟨0, 0, 0, 0, 1, 0⟩ (by simp [pluckerQuadric])
    have h6 := hc ⟨0, 0, 0, 0, 0, 1⟩ (by simp [pluckerQuadric])
    simp only [linearForm] at h1 h2 h3 h4 h5 h6
    simp only [PluckerVec.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨⟨1, 1, 0, 0, 1, 1⟩, ⟨1, -1, 0, 0, -1, 1⟩, by simp [pluckerQuadric],
      by simp [pluckerQuadric], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp, ?_⟩
    intro a b ha hb h
    simp only [PluckerVec.mk.injEq] at h
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p h1 h2 h3; simp [pluckerQuadric, h1, h2, h3]
    · intro p h1 h2 h3; simp [pluckerQuadric, h1, h2, h3]
    · intro p h1 h2 h3 h4 h5 h6
      obtain ⟨a, b, c, d, e, f⟩ := p
      simp only at h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4 h5 h6
      rfl
    · intro h
      have h' := congrArg ChowGr24.c2 h
      revert h'
      decide
    · intro h
      have h' := congrArg ChowGr24.c11 h
      revert h'
      decide
