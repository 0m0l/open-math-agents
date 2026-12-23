import OMAReductions.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_244490
open Matrix

namespace OMA.P_mo_244490_cube

/-- The thirteen rotation matrices of the unique pinned assembly, found by an
exact-cover search. Entry order matches `pieces`. -/
def mats : Fin 13 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![ !![1,0,0; 0,0,1; 0,-1,0],
     !![1,0,0; 0,1,0; 0,0,1],
     !![-1,0,0; 0,-1,0; 0,0,1],
     !![0,0,-1; 0,1,0; 1,0,0],
     !![1,0,0; 0,1,0; 0,0,1],
     !![-1,0,0; 0,0,1; 0,1,0],
     !![0,0,-1; 1,0,0; 0,-1,0],
     !![0,1,0; -1,0,0; 0,0,1],
     !![0,0,1; -1,0,0; 0,-1,0],
     !![1,0,0; 0,0,1; 0,-1,0],
     !![0,-1,0; -1,0,0; 0,0,-1],
     !![0,0,1; -1,0,0; 0,-1,0],
     !![0,0,1; 0,1,0; -1,0,0] ]

/-- The thirteen translation vectors of the unique pinned assembly. -/
def tvec : Fin 13 → Cell :=
  ![ ![1,0,2], ![0,0,3], ![3,3,3], ![3,0,0], ![0,0,0], ![2,3,0],
     ![3,2,2], ![0,3,2], ![0,1,3], ![0,0,2], ![3,3,1], ![2,1,3], ![0,2,1] ]

theorem hunit (i : Fin 13) : mats i ∈ Matrix.unitaryGroup (Fin 3) ℤ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  fin_cases i <;> decide

theorem hdet (i : Fin 13) : (mats i).det = 1 := by
  fin_cases i <;> (rw [Matrix.det_fin_three]; decide)

theorem hmats (i : Fin 13) : mats i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℤ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hunit i, hdet i⟩

/-- Each matrix as an element of the rotation group. -/
def rot (i : Fin 13) : Rotation := ⟨mats i, hmats i⟩

/-- The explicit assembly: place each piece by its rotation and translation. -/
def asm : Fin 13 → Finset Cell := fun i => move (rot i) (tvec i) (pieces i)

end OMA.P_mo_244490_cube

theorem OMA.solution : OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1
  refine ⟨OMA.P_mo_244490_cube.asm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i
    refine ⟨?_, OMA.P_mo_244490_cube.rot i, OMA.P_mo_244490_cube.tvec i, rfl⟩
    fin_cases i <;> decide +kernel
  · simp only [Fintype.existsUnique_iff_card_one]
    decide +kernel
