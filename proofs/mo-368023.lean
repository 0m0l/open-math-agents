import OMAStatements.S_mo_368023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368023.main := by
  have z01 : (0 : ZMod 2) ≠ 1 := by decide
  have z10 : (1 : ZMod 2) ≠ 0 := by decide
  have e11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  refine ⟨fun a b c => if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1, ?_, ?_, ?_⟩
  · intro a b c x
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> rcases h01 c with rfl | rfl <;>
      rcases h01 x with rfl | rfl <;> simp [z01, z10, e11] <;> (try (ext; simp))
  · intro a b c
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> rcases h01 c with rfl | rfl <;>
      simp [z01, z10, e11] <;> (try (ext; simp))
  · rintro ⟨e, he⟩
    have h1 := he 1 1 1
    have h2 := he 1 0 1
    simp [e11, z01, z10] at h1 h2
    have h3 : e 0 1 = e 1 0 := mul_inv_eq_one.mp h2.symm
    have h4 : (-1 : ℂˣ) = 1 := by rw [h1, h3]; group
    have := congrArg Units.val h4
    norm_num at this
