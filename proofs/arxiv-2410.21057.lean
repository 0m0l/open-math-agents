import OMAStatements.S_arxiv_2410_21057
import Mathlib

open OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_21057.main := by
  intro P N _ _ _ _ _ _ _ _ γPlus γMinus hPM hMP F
  have hmem (x : P × N) : x ∈ F ↔ x.2 = γPlus x.1 := by
    change ((-γMinus x.2, γPlus x.1) - x = 0) ↔ _
    rw [sub_eq_zero, Prod.ext_iff]
    constructor
    · exact fun h => h.2.symm
    · intro h
      exact ⟨by simp [h, hPM], h.symm⟩
  have hmem' (x : P × N) : x ∈ F ↔ x.1 = -(γMinus x.2) := by
    rw [hmem]
    constructor
    · intro h; simp [h, hPM]
    · intro h; simp [h, hMP]
  let eP : F ≃ₗ[ℝ] P :=
    { toFun := fun x => x.val.1
      invFun := fun p => ⟨(p, γPlus p), (hmem (p, γPlus p)).mpr rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl ((hmem x.val).mp x.property).symm)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eN : F ≃ₗ[ℝ] N :=
    { toFun := fun x => x.val.2
      invFun := fun n => ⟨(-(γMinus n), n), (hmem' (-(γMinus n), n)).mpr rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext ((hmem' x.val).mp x.property).symm rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨Set.ext hmem, Set.ext hmem', eP, eN, fun _ => rfl, fun _ => rfl⟩
