import OMAStatements.S_mo_511407
import Mathlib.Tactic.Ring

open OMA.S_mo_511407

theorem OMA.solution : type_of% @OMA.S_mo_511407.main := by
  intro R inst N
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x a b
    apply Prod.ext <;> simp [rightAct, N.leibniz, smul_eq_mul] <;> ring
  · intro x
    simp [rightAct, N.map_one_eq_zero]
  · intro x y a
    apply Prod.ext <;> simp [rightAct] <;> ring
  · intro x a b
    apply Prod.ext <;> simp [rightAct, map_add] <;> ring
  · intro a b x
    apply Prod.ext <;> simp [rightAct, leftAct] <;> ring
  · intro r a
    simp [leftAct, rightAct]
  · intro x a
    exact ⟨rfl, rfl⟩
  · intro r s h
    exact congrArg Prod.fst h
  · intro r
    exact ⟨(0, r), rfl⟩
  · rintro ⟨r, s⟩
    simp [eq_comm]
