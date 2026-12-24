import OMAStatements.S_mo_123661
import Mathlib

-- Problem: mo-123661
-- Upstream: https://mathoverflow.net/questions/123661
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux123661
open OMA.S_mo_123661

def M0 (F : Type*) [Field F] : borelSL2 F :=
  ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, by
    change (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) F) 1 0 = 0; simp⟩

def Pu (F : Type*) [Field F] (u : Fˣ) : borelSL2 F :=
  ⟨⟨!![(u : F), 0; 0, (u⁻¹ : Fˣ)], by simp [Matrix.det_fin_two]⟩, by
    change (!![(u : F), 0; 0, (u⁻¹ : Fˣ)] : Matrix (Fin 2) (Fin 2) F) 1 0 = 0; simp⟩

theorem conj_val {F : Type*} [Field F] (P M : borelSL2 F) :
    (P * M * P⁻¹).1.1 = P.1.1 * M.1.1 * Matrix.adjugate P.1.1 := rfl

theorem diag_val {F : Type*} [Field F] (c : Fˣ) (M : borelSL2 F) :
    (diagAuto F c M).1.1 = !![M.1.1 0 0, (c : F) * M.1.1 0 1; 0, M.1.1 1 1] := rfl

theorem part1 (F : Type*) [Field F] (c : Fˣ) :
    (∃ P : borelSL2 F, ∀ M : borelSL2 F, diagAuto F c M = P * M * P⁻¹) ↔
      ∃ u : Fˣ, u ^ 2 = c := by
  constructor
  · rintro ⟨P, hP⟩
    have h := congrArg (fun X : borelSL2 F => X.1.1 0 1) (hP (M0 F))
    simp only [conj_val, diag_val] at h
    have hm : (M0 F).1.1 = !![1, 1; 0, 1] := rfl
    have hP0 : P.1.1 1 0 = 0 := P.2
    have hdet : P.1.1.det = 1 := P.1.2
    rw [Matrix.det_fin_two, hP0] at hdet
    rw [hm, Matrix.adjugate_fin_two] at h
    simp [Matrix.mul_apply, Fin.sum_univ_two, hP0] at h
    have hp : P.1.1 0 0 ≠ 0 := by
      intro h0; rw [h0] at hdet; simp at hdet
    refine ⟨Units.mk0 _ hp, Units.ext ?_⟩
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
    linear_combination -h
  · rintro ⟨u, rfl⟩
    refine ⟨Pu F u, fun M => ?_⟩
    have h0 : M.1.1 1 0 = 0 := M.2
    have hp : (Pu F u).1.1 = !![(u : F), 0; 0, (u⁻¹ : Fˣ)] := rfl
    apply Subtype.ext
    apply Subtype.ext
    change (diagAuto F (u ^ 2) M).1.1 = (Pu F u * M * (Pu F u)⁻¹).1.1
    rw [conj_val, diag_val, hp, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, h0] <;> field_simp

end OMA.Aux123661

open OMA.Aux123661 OMA.S_mo_123661 in
theorem OMA.solution : type_of% @OMA.S_mo_123661.main := by
  refine ⟨part1, ?_⟩
  rw [part1]
  rintro ⟨u, hu⟩
  revert u
  decide
