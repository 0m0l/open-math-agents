import OMAStatements.S_mo_71560
import Mathlib

open OMA.S_mo_71560 in
noncomputable def Y71560s : EquivariantPointStructure (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
    (Equiv.Perm (Fin 3)) where
  left := MulAction.toPermHom (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
  right := MulAction.toPermHom (Equiv.Perm (Fin 3))ᵐᵒᵖ (Equiv.Perm (Fin 3))
  torsor := by
    refine ⟨⟨1⟩, fun p q => ⟨p⁻¹ * q, ?_, ?_⟩⟩
    · show p * (p⁻¹ * q) = q
      group
    · intro y hy
      change p * y = q at hy
      rw [← hy]; group
  commutes := by
    intro g h p
    show g * (p * h) = g * p * h
    rw [mul_assoc]
  tangentIso :=
    { toFun := fun _ => fun i => i.elim0
      invFun := fun v => Quot.mk _ (1, v)
      left_inv := by
        intro x
        induction x using Quot.ind with
        | mk a =>
          apply Quot.sound
          refine ⟨a.1, ?_, Subsingleton.elim _ _⟩
          show 1 * a.1 = a.1
          rw [one_mul]
      right_inv := fun _ => Subsingleton.elim _ _ }
  tangentEquivariant := fun _ _ _ => Subsingleton.elim _ _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71560.main) := by
  intro h
  obtain ⟨ρ, hρ⟩ := h _ _ _ Y71560s
  have h1 := hρ (Equiv.swap 0 1) 1
  change Equiv.swap 0 1 * 1 = 1 * ((ρ (Equiv.swap 0 1) : Subgroup.center _) : Equiv.Perm (Fin 3)) at h1
  rw [mul_one, one_mul] at h1
  have hc := (ρ (Equiv.swap 0 1)).2
  rw [← h1, Subgroup.mem_center_iff] at hc
  have := hc (Equiv.swap 1 2)
  revert this
  decide
