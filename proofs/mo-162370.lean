import OMAStatements.S_mo_162370
import Mathlib

open OMA.S_mo_162370

theorem OMA.solution : type_of% @OMA.S_mo_162370.main := by
  intro n k _ hk f
  constructor
  · rintro ⟨hc, hf⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hl : Function.LeftInverse f^[j] f := by
      intro x
      rw [← Function.iterate_succ_apply, hf, id]
    have hr : Function.RightInverse f^[j] f := by
      intro x
      rw [← Function.iterate_succ_apply' f j x, hf, id]
    let H : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
      { toFun := f, invFun := f^[j], left_inv := hl, right_inv := hr,
        continuous_toFun := hc, continuous_invFun := hc.iterate j }
    exact ⟨H, rfl, hf⟩
  · rintro ⟨h, rfl, hh⟩
    exact ⟨h.continuous, hh⟩
