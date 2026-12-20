import OMAStatements.S_mo_277680
import Mathlib

-- Problem: mo-277680
-- Upstream: https://mathoverflow.net/questions/277680
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_277680
open OMA.S_mo_277680

def model (α : Type) [Lattice α] [BoundedOrder α] : TTCategory where
  Obj := α
  zero := ⊥
  unit := ⊤
  oplus := (· ⊔ ·)
  shift := id
  unshift := id
  tensor := (· ⊓ ·)
  isTri := fun _ _ _ => False
  isRetract := (· ≤ ·)
  tri_rotate := fun h => h
  tri_rotate_inv := fun h => h
  retract_refl := le_refl
  retract_oplus_left := fun _ _ => le_sup_left
  retract_oplus_right := fun _ _ => le_sup_right
  tensor_comm_retract := fun a b => le_of_eq (inf_comm a b)
  tensor_unit_retract := fun a => le_of_eq (top_inf_eq a).symm

lemma principal {α : Type} [Lattice α] [BoundedOrder α] (t : α)
    (ht : ¬ ⊤ ≤ t) (hp : ∀ a b : α, a ⊓ b ≤ t → a ≤ t ∨ b ≤ t) :
    IsPrimeIdeal (model α) (fun a : α => a ≤ t) where
  ideal := {
    zero_mem := bot_le
    retract_closed := fun h k => le_trans h k
    shift_closed := fun h => h
    unshift_closed := fun h => h
    oplus_closed := fun h k => sup_le h k
    tri_closed := fun h => False.elim h
    tensor_left_closed := fun h => le_trans inf_le_left h
    tensor_right_closed := fun h => le_trans inf_le_right h }
  proper := ht
  prime := fun {a b} => hp a b

lemma classify {α : Type} [Lattice α] [BoundedOrder α]
    (P : (model α).Obj → Prop) (h : IsPrimeIdeal (model α) P)
    (t : α) (ht : P t) (cover : ∀ a : α, a ≤ t ∨ a ⊔ t = ⊤) :
    ∀ a : α, P a ↔ a ≤ t := by
  intro a
  refine ⟨fun ha => ?_, fun ha => h.ideal.retract_closed ha ht⟩
  rcases cover a with l | e
  · exact l
  · have hh : P (show α from a ⊔ t) := h.ideal.oplus_closed ha ht
    rw [e] at hh
    exact (h.proper hh).elim

end OMA.Aux_mo_277680

open OMA.Aux_mo_277680 OMA.S_mo_277680 in
theorem OMA.solution : type_of% @OMA.S_mo_277680.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K X s x
    unfold balmerClosed balmerPrime
    refine ⟨⟨⟨s.supp_zero x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro a b r hb
      cases ha : s.supp a x with
      | false => rfl
      | true => exact Bool.noConfusion ((s.supp_retract x r ha).symm.trans hb)
    · intros
      rwa [s.supp_shift]
    · intros
      rwa [s.supp_unshift]
    · intro a b ha hb
      simp [s.supp_oplus, ha, hb]
    · intro a b c r ha hc
      cases hb : s.supp b x with
      | false => rfl
      | true =>
        have hh := s.supp_tri x r hb
        simp [ha, hc] at hh
    · intro a b ha
      simp [s.supp_tensor, ha]
    · intro a b hb
      simp [s.supp_tensor, hb]
    · simp [s.supp_unit]
    · intro a b
      rw [s.supp_tensor]
      cases s.supp a x <;> simp
    · simp
  · intro K X s sep x y ne inc
    obtain ⟨a, hy, hx⟩ := sep y x ne.symm
    exact Bool.noConfusion (hy.symm.trans (inc a hx))
  · intro K X s pts allPts mono comp P h
    have common : ∃ x, ∀ a, ¬ P a → s.supp a x = true := by
      by_contra! bad
      have build (l : List X) : ∃ a, ¬ P a ∧ ∀ x ∈ l, s.supp a x = false := by
        induction l with
        | nil => exact ⟨K.unit, h.proper, by simp⟩
        | cons x l ih =>
          obtain ⟨a, ha, ea⟩ := bad x
          obtain ⟨b, hb, eb⟩ := ih
          refine ⟨K.tensor a b, fun e => (h.prime e).elim ha hb, ?_⟩
          intro y hy
          rw [s.supp_tensor]
          rcases List.mem_cons.mp hy with rfl | hy
          · simp_all only [Bool.not_eq_true, Bool.false_and]
          · simp [eb y hy]
      obtain ⟨a, ha, ea⟩ := build pts
      exact ha (mono (fun x hx => by simp [ea x (allPts x)] at hx) P h.ideal h.ideal.zero_mem)
    obtain ⟨x, hx⟩ := common
    obtain ⟨c, ec⟩ := comp x
    have back (a) (e : s.supp a x = false) : P a := by
      by_contra ha
      exact Bool.noConfusion ((hx a ha).symm.trans e)
    have pc := back c ((ec x).mpr rfl)
    refine ⟨x, ?_, ?_⟩
    · intro a
      refine ⟨fun pa => ?_, back a⟩
      unfold balmerPrime
      cases e : s.supp a x with
      | false => rfl
      | true =>
        exfalso
        apply h.proper
        refine mono ?_ P h.ideal (h.ideal.oplus_closed pa pc)
        intro y _
        rw [s.supp_oplus]
        cases ey : s.supp c y with
        | true => simp
        | false =>
          have := (ec y).mp ey
          subst y
          simp [e]
    · intro y hy
      exact (ec y).mp ((hy c).mp pc)
  · refine ⟨model Bool, _, principal (α := Bool) false (by decide) (by decide), ?_⟩
    intro P h
    exact classify P h false h.ideal.zero_mem (by decide)
  · refine ⟨model (Bool × Bool), model (Fin 3), ?_, ?_⟩
    · let u := (true, false)
      let z := (false, true)
      refine ⟨_, _, principal u (by decide) (by decide), principal z (by decide) (by decide),
        fun f => ?_, fun f => ?_, ?_⟩
      · exact (show ¬ u ≤ z by decide) (f u le_rfl)
      · exact (show ¬ z ≤ u by decide) (f z le_rfl)
      · intro P h
        have hz : P ((model (Bool × Bool)).tensor u z) := h.ideal.zero_mem
        rcases h.prime hz with hu | hz
        · exact Or.inl (classify P h u hu (by decide))
        · exact Or.inr (classify P h z hz (by decide))
    · refine ⟨_, _, principal (0 : Fin 3) (by decide) (by decide),
        principal (1 : Fin 3) (by decide) (by decide), ?_, ?_⟩
      · exact fun _ ha => le_trans ha (show (0 : Fin 3) ≤ 1 by decide)
      · exact ⟨(1 : Fin 3), le_rfl, by decide⟩
