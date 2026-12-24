import OMAStatements.S_mo_375573
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_375573.main := by
  intro N hN
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let S : Submonoid (SpecialLinearGroup (Fin 3) (ZMod N)) :=
    { carrier := {A | A.1 2 0 = 0 ∧ A.1 2 1 = 0}
      one_mem' := by simp
      mul_mem' := by
        intro A B hA hB
        rcases hA with ⟨ha, hb⟩
        rcases hB with ⟨hc, hd⟩
        change (A.1 * B.1) 2 0 = 0 ∧ (A.1 * B.1) 2 1 = 0
        simp [Matrix.mul_apply, Fin.sum_univ_succ, ha, hb, hc, hd] }
  let H : Subgroup (SpecialLinearGroup (Fin 3) (ZMod N)) :=
    { S with
      inv_mem' := by
        intro A hA
        have he : A⁻¹ = A ^ (orderOf A - 1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos A), pow_orderOf_eq_one]
        rw [he]
        exact S.pow_mem hA _ }
  let f := SpecialLinearGroup.map (n := Fin 3) (Int.castRingHom (ZMod N))
  refine ⟨H.comap f, ?_, ?_⟩
  · intro M
    change ((M.1 2 0 : ZMod N) = 0 ∧ (M.1 2 1 : ZMod N) = 0) ↔ _
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  · constructor
    rw [Subgroup.index_comap, Subgroup.relIndex]
    apply Subgroup.index_ne_zero_of_finite
