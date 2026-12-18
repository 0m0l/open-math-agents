import OMAStatements.S_mo_190974
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_190974.main) := by
  intro h
  have hx1 : Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have hx2 : Equiv.swap (0 : Fin 5) 3 * Equiv.swap 3 4 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have ev : ∀ (s : Equiv.Perm (Fin 5)) (x : OMA.S_mo_190974.S),
      ((OMA.S_mo_190974.conj s) x).val = s * x.val * s⁻¹ := fun s x => rfl
  have hne1 : OMA.S_mo_190974.conj (Equiv.swap 0 1) ≠ 1 := by
    intro h1
    have := congrArg (fun φ : MulAut OMA.S_mo_190974.S => (φ ⟨_, hx1⟩).val) h1
    simp only [ev, MulAut.one_apply] at this
    revert this; decide
  have hsq : OMA.S_mo_190974.conj (Equiv.swap 0 1) ^ 2 = 1 := by
    refine MulEquiv.ext fun x => Subtype.ext ?_
    rw [pow_two, MulAut.mul_apply, ev, ev, MulAut.one_apply]
    simp [mul_assoc, Equiv.swap_inv, Equiv.swap_mul_self_mul]
  have hord : orderOf (OMA.S_mo_190974.conj (Equiv.swap 0 1)) = 2 := orderOf_eq_prime hsq hne1
  rcases h _ hord with ⟨s, hs⟩ | h2 | h3
  · have e1 := congrArg (fun φ : MulAut OMA.S_mo_190974.S => (φ ⟨_, hx1⟩).val) hs
    have e2 := congrArg (fun φ : MulAut OMA.S_mo_190974.S => (φ ⟨_, hx2⟩).val) hs
    simp only [ev] at e1 e2
    have key : ∀ t : Equiv.Perm (Fin 5), Equiv.Perm.sign t = 1 →
        Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap (0 : Fin 5) 1)⁻¹ =
          t * (Equiv.swap 0 1 * Equiv.swap 1 2) * t⁻¹ →
        Equiv.swap 0 1 * (Equiv.swap 0 3 * Equiv.swap 3 4) * (Equiv.swap (0 : Fin 5) 1)⁻¹ =
          t * (Equiv.swap 0 3 * Equiv.swap 3 4) * t⁻¹ → False := by decide +kernel
    exact key s.val (Equiv.Perm.mem_alternatingGroup.1 s.2) e1 e2
  · have := congrArg (fun φ : MulAut OMA.S_mo_190974.S => (φ ⟨_, hx1⟩).val) h2
    simp only [ev] at this
    revert this; decide
  · exact hne1 h3
