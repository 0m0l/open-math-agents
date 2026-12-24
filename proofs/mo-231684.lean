import OMAStatements.S_mo_231684
import Mathlib

open OMA.S_mo_231684

theorem OMA.solution : type_of% @OMA.S_mo_231684.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Defining identities, involutivity, and commutativity of ⋆_r and ⋆_s
    intro α β
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [wedge2, hodgeR, Fin.sum_univ_six]
    · ext i; fin_cases i <;> simp [hodgeR]
    · simp [wedge2, hodgeS, sympG]; ring
    · ext i; fin_cases i <;> simp [hodgeS]
    · ext i; fin_cases i <;> simp [hodgeS, hodgeR]
  · -- (2) Lefschetz decomposition and primitivity
    intro α
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; ring
    · simp [lamOp, sympW]; ring
    · simp [wedge2, lamOp, sympW]; ring
    · ext i; fin_cases i <;> simp [hodgeS, lamOp, sympW] <;> ring
    · ext i; fin_cases i <;> simp [hodgeS, sympW]
    · ext i; fin_cases i <;> simp [hodgeR, sympW]
    · simp [lamOp, sympW]; ring
  · -- (3) Global Kähler bridge ⋆_s = ⋆_r ∘ J^* and (1,1) vs (2,0)+(0,2)
    intro α
    have hbridge : hodgeS α = hodgeR (jStar2 α) := by
      ext i; fin_cases i <;> simp [hodgeS, hodgeR, jStar2]
    have hJ2 : jStar2 (jStar2 α) = α := by
      ext i; fin_cases i <;> simp [jStar2]
    have h11 : jStar2 α = α → hodgeS α = hodgeR α := fun h => by
      rw [hbridge, h]
    have h20 : jStar2 α = -α → hodgeS α = -hodgeR α := fun h => by
      rw [hbridge, h]; ext i; fin_cases i <;> simp [hodgeR]
    exact ⟨hbridge, hJ2, h11, h20⟩
