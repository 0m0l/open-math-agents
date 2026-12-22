import OMAReductions.R_mo_443850_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_443850_R1_H2_R1.H1 := by
  intro p hp h524 h550
  have hmem : p ∈ (Finset.Icc 524 550).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h524, h550⟩, hp⟩
  have hpr : (Finset.Icc 524 550).filter Nat.Prime = {541, 547} := by decide +kernel
  rw [hpr] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl <;> decide +kernel
