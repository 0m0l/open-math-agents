import OMAStatements.S_mo_508583
import Mathlib

namespace OMA.MO508583

open OMA.S_mo_508583

open OMA.S_mo_508583

theorem main' : 
    ∀ (L : Type) [DistribLattice L] [BoundedOrder L],
      ∃ S : CommSemiring L,
        (∀ a b : L, S.add a b = a ⊔ b) ∧
        (S.zero = (⊥ : L)) ∧
        (∀ a b : L, S.mul a b = a ⊓ b) ∧
        (S.one = (⊤ : L)) ∧
        (∀ a : L, S.add a a = a) ∧
        (∀ a : L, S.mul a a = a)
    := by
  intro L _ _
  refine ⟨{ add := fun a b => a ⊔ b
            add_assoc := by intros; apply sup_assoc
            zero := ⊥
            nsmul := fun n a => Nat.rec (motive := fun _ => L) ⊥ (fun _ r => r ⊔ a) n
            nsmul_zero := by intros; rfl
            nsmul_succ := by intros; rfl
            zero_add := by intros; apply bot_sup_eq
            add_zero := by intros; apply sup_bot_eq
            add_comm := by intros; apply sup_comm
            mul := fun a b => a ⊓ b
            left_distrib := by intros; apply inf_sup_left
            right_distrib := by intros; apply inf_sup_right
            zero_mul := by intros; apply bot_inf_eq
            mul_zero := by intros; apply inf_bot_eq
            mul_assoc := by intros; apply inf_assoc
            one := ⊤
            one_mul := by intros; apply top_inf_eq
            mul_one := by intros; apply inf_top_eq
            mul_comm := by intros; apply inf_comm }, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl,
    fun a => sup_idem a, fun a => inf_idem a⟩

end OMA.MO508583

theorem OMA.solution : type_of% @OMA.S_mo_508583.main := by
  exact OMA.MO508583.main'
