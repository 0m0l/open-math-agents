import OMAStatements.S_mo_79022
import Mathlib

-- Problem: mo-79022
-- Upstream: https://mathoverflow.net/questions/79022
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_79022

theorem OMA.solution : type_of% @OMA.S_mo_79022.main := by
  intro k _ n φ
  let E : Fin n → Fin n → nPlus k n := fun i j =>
    ⟨if i < j then Matrix.single i j 1 else 0, by
      intro a b h
      split
      · simp [Matrix.single, show ¬ (i = a ∧ j = b) by grind]
      · rfl⟩
  have ez (i j : Fin n) (h : j ≤ i) : E i j = 0 := by
    apply Subtype.ext
    simp [E, not_lt.mpr h]
  let Y : nMinus k n := ⟨Matrix.of fun i j => φ (E j i), by
    intro i j h
    simp [ez j i h]⟩
  refine ⟨Y, ?_, ?_⟩
  · intro X
    have expand : X = ∑ i, ∑ j, X.val i j • E i j := by
      apply Subtype.ext
      ext a b
      have entry (i j : Fin n) : (E i j).val a b =
          if i = a then if j = b then if a < b then 1 else 0 else 0 else 0 := by
        dsimp [E]
        split <;> simp [Matrix.single] <;> grind
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Matrix.sum_apply,
        Matrix.smul_apply, entry]
      by_cases h : a < b
      · simp [mul_ite, h]
      · simp [h, X.property a b (le_of_not_gt h)]
    conv_lhs => rw [expand]
    simp [map_sum, Matrix.trace, Matrix.mul_apply, Y]
  · intro Z hZ
    apply Subtype.ext
    ext i j
    rcases lt_or_ge j i with h | h
    · simpa [Y, E, h, Matrix.trace_single_mul] using (hZ (E j i)).symm
    · exact (Z.property i j h).trans (Y.property i j h).symm
