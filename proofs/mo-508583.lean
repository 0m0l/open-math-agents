import OMAStatements.S_mo_508583
import Mathlib.Order.BoundedOrder.Lattice

theorem OMA.solution : type_of% @OMA.S_mo_508583.main := by
  intro L _ _
  letI : Zero L := ⟨⊥⟩
  letI : Add L := ⟨(· ⊔ ·)⟩
  let S : CommSemiring L := {
    add := (· ⊔ ·)
    zero := ⊥
    add_assoc := sup_assoc
    zero_add := bot_sup_eq
    add_zero := sup_bot_eq
    add_comm := sup_comm
    nsmul := nsmulRec
    mul := (· ⊓ ·)
    one := ⊤
    mul_assoc := inf_assoc
    one_mul := top_inf_eq
    mul_one := inf_top_eq
    mul_comm := inf_comm
    zero_mul := fun _ => inf_of_le_left bot_le
    mul_zero := fun _ => inf_of_le_right bot_le
    left_distrib := inf_sup_left
    right_distrib := inf_sup_right
  }
  exact ⟨S, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, sup_idem, inf_idem⟩
