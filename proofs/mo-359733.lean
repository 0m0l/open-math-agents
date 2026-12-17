import OMAStatements.S_mo_359733
import Mathlib
open OMA.S_mo_359733 MonoidAlgebra

private lemma decomp {K : Type} [Field K] (a : MonoidAlgebra K T) : a = single T.one (a.coeff T.one) + single T.x (a.coeff T.x) + single T.y (a.coeff T.y) := by
  ext t
  cases t <;> simp [coeff_single]

theorem OMA.solution : type_of% @OMA.S_mo_359733.main := by
  intro K _
  classical
  have mx (t : T) : T.x * t = T.x := by cases t <;> rfl
  have my (t : T) : T.y * t = T.y := by cases t <;> rfl
  have h (a : MonoidAlgebra K T) : (of K T T.x - of K T T.y) * a * (of K T T.x - of K T T.y) = 0 := by
    conv_lhs => rw [decomp a]
    simp [of_apply, sub_mul, mul_sub, add_mul, mul_add, single_mul_single, mx, my]
  have hn : of K T T.x - of K T T.y ≠ 0 := by
    intro e
    have q := congrArg (fun a : MonoidAlgebra K T => a.coeff T.x) (sub_eq_zero.mp e)
    simp [of_apply, coeff_single] at q
  refine ⟨le_antisymm ?_ bot_le, h, hn, ?_⟩
  · intro a ha
    have f (s t : T) := congrArg (fun z : MonoidAlgebra K T => z.coeff t) ((Subalgebra.mem_center_iff.mp ha) (single s 1))
    have u := f T.x T.y
    have v := f T.y T.x
    conv at u => lhs; rw [decomp a]
    conv at u => rhs; rw [decomp a]
    conv at v => lhs; rw [decomp a]
    conv at v => rhs; rw [decomp a]
    have mo (t : T) : T.one * t = t := rfl
    simp [mul_add, add_mul, single_mul_single, coeff_single, mx, my, mo] at u v
    apply Algebra.mem_bot.mpr
    refine ⟨a.coeff T.one, ?_⟩
    conv_rhs => rw [decomp a]
    rw [← u, ← v]
    simp
    rfl
  · intro e
    obtain ⟨b, hb⟩ := e _
    exact hn (hb.trans (h b))
