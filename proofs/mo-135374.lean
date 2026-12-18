import OMAStatements.S_mo_135374
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

open OMA.S_mo_135374

theorem OMA.solution : type_of% @OMA.S_mo_135374.main := by
  constructor
  · intro g
    have h : boundaryMap (orientableWord g) = 0 := by
      ext f
      simp only [boundaryMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        AddMonoidHom.zero_apply, orientableWord]
      induction List.finRange g with
      | nil => simp
      | cons k ks ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append,
          List.map_cons, List.sum_cons, ih, if_true, Bool.false_eq_true, if_false]
        rw [add_zero, ← neg_add, ← add_assoc, add_neg_cancel]
    refine ⟨h, ?_, ?_⟩
    · rw [AddMonoidHom.ker_eq_top_iff.mpr h]
      exact ⟨AddSubgroup.topEquiv⟩
    · rw [AddMonoidHom.range_eq_bot_iff.mpr h]
      exact ⟨QuotientAddGroup.quotientBot⟩
  · intro m
    have h (f : Fin (m + 1) → ℤ) :
        boundaryMap (nonOrientableWord m) f = 2 * ∑ k, f k := by
      rw [Fin.sum_univ_def]
      simp only [boundaryMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, nonOrientableWord]
      induction List.finRange (m + 1) with
      | nil => simp
      | cons k ks ih =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append,
          List.map_cons, List.sum_cons, ih, if_true]
        omega
    refine ⟨h, ?_, ?_⟩
    · exact ⟨{
        toFun := fun f i => f.val i.succ
        invFun := fun v => ⟨Fin.cons (-(∑ i, v i)) v, by
          rw [AddMonoidHom.mem_ker, h, Fin.sum_univ_succ]
          simp⟩
        left_inv := by
          intro f
          have hf := f.property
          rw [AddMonoidHom.mem_ker, h, Fin.sum_univ_succ] at hf
          apply Subtype.ext
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero]
            omega
          · simp
        right_inv := by
          intro v
          funext i
          simp
        map_add' := by intros; rfl
      }⟩
    · have hr : (boundaryMap (nonOrientableWord m)).range = AddSubgroup.zmultiples (2 : ℤ) := by
        ext z
        rw [AddMonoidHom.mem_range, Int.mem_zmultiples_iff]
        constructor
        · rintro ⟨f, rfl⟩
          exact ⟨_, h f⟩
        · rintro ⟨a, rfl⟩
          refine ⟨Fin.cons a (fun _ => (0 : ℤ)), ?_⟩
          rw [h, Fin.sum_univ_succ]
          simp
      rw [hr]
      exact ⟨Int.quotientZMultiplesNatEquivZMod 2⟩
