import OMAStatements.S_mo_84076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84076.main := by
  classical
  intro n
  let S : Set (Fin n → ℝ) := {x | ∑ i, (x i ^ 2 - x i) ^ 2 = 0}
  have hcoord (x : S) (i : Fin n) : x.val i = 0 ∨ x.val i = 1 := by
    have hx := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (x.val j ^ 2 - x.val j))).mp x.property i (Finset.mem_univ i)
    have hz : x.val i * (x.val i - 1) = 0 := by nlinarith
    exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
  let e : S ≃ (Fin n → Bool) :=
    { toFun := fun x i => decide (x.val i = 1)
      invFun := fun b => ⟨fun i => if b i then 1 else 0, by
        apply Finset.sum_eq_zero
        intro i _
        cases b i <;> norm_num⟩
      left_inv := fun x => Subtype.ext (funext fun i => by
        rcases hcoord x i with h | h <;> simp [h])
      right_inv := fun b => funext fun i => by
        cases h : b i <;> norm_num [h] }
  change S.ncard = 2 ^ n
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card]
  simp
