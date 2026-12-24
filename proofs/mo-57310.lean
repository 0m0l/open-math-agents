import OMAStatements.S_mo_57310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩ <;> simp [sq, OMA.S_mo_57310.a]
  · ext ⟨x, y⟩ <;> simp [pow_succ, OMA.S_mo_57310.b]
  · ext ⟨x, y⟩ <;> simp [pow_succ, OMA.S_mo_57310.a, OMA.S_mo_57310.b] <;> ring
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [sq, OMA.S_mo_57310.a, OMA.S_mo_57310.b]
      ring
