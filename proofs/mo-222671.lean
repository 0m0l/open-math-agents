import OMAStatements.S_mo_222671
import Mathlib

-- Credit: @pankajarm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222671.main) := by
  intro h
  letI i1 : LieRing ℂ := LieRing.ofAssociativeRing
  letI i2 : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
  have hv : OMA.S_mo_222671.secondCohomologyVanishes ℂ ℂ := by
    intro b hb _
    refine ⟨0, fun x y => ?_⟩
    have : b x y = x * y * b 1 1 := by
      have h1 : x = x • (1:ℂ) := by simp
      have h2 : y = y • (1:ℂ) := by simp
      rw [h1, h2, map_smul, map_smul]; simp [smul_eq_mul]; ring
    simp [this, hb]
  have hs := h ℂ ℂ hv
  have : IsLieAbelian ℂ := ⟨fun x y => by simp [Ring.lie_def, mul_comm]⟩
  have := LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian (R := ℂ) (L := ℂ)
  exact absurd (Subsingleton.elim (0:ℂ) 1) zero_ne_one
