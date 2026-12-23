import OMAStatements.S_mo_313823
import Mathlib.Data.Fintype.Card

open OMA.S_mo_313823

private theorem backbone {n} (P : Fin (n+1) → Bool) (k : ℕ) :
    act P ((FreeGroup.of false)^k) (Sum.inl (0 : Fin (n+1))) =
      Sum.inl (((finRotate (n+1))^[k]) 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',map_mul,Equiv.Perm.mul_apply,ih]
    simp [act,FreeGroup.lift_apply_of,rotate,Function.iterate_succ_apply']

private theorem reach {n} (P : Fin (n+1) → Bool) (y : Points P) :
    ∃ w : FreeGroup Bool, act P w (Sum.inl (0 : Fin (n+1))) = y := by
  cases y with
  | inl x =>
    refine ⟨(FreeGroup.of false)^x.val, ?_⟩
    rw [backbone,← finCycle_eq_finRotate_iterate]
    simp [finCycle]
  | inr x =>
    refine ⟨FreeGroup.of true * (FreeGroup.of false)^x.val.val, ?_⟩
    rw [map_mul,Equiv.Perm.mul_apply,backbone,← finCycle_eq_finRotate_iterate]
    simp [act,FreeGroup.lift_apply_of,togglePerm,toggle,finCycle,x.property]

theorem OMA.solution : type_of% @OMA.S_mo_313823.main := by
  intro n P
  constructor
  · intro x y
    obtain ⟨u,hu⟩ := reach P x
    obtain ⟨v,hv⟩ := reach P y
    refine ⟨v*u⁻¹, ?_⟩
    rw [← hu,map_mul,map_inv,Equiv.Perm.mul_apply]
    simpa using hv
  · simp [Points,Nat.card_eq_fintype_card,Fintype.card_subtype]

