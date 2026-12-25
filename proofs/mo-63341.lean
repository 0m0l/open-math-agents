import OMAStatements.S_mo_63341
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_63341.main := by
  refine ⟨by decide, ?_, ?_⟩
  · intro F H _ _ _ _ S h6 h4 htop
    rw [htop, finrank_top, h6] at h4; omega
  · intro F G H _ _ _ _ _ ρ
    dsimp only
    let fix : Submodule F H :=
      { carrier := {v | ∀ g, ρ g v = v}
        add_mem' := fun ha hb g ↦ by simp [ha g, hb g]
        zero_mem' := fun _ ↦ by simp
        smul_mem' := fun c _ ha g ↦ by simp [ha g] }
    refine ⟨Submodule.finrank_le fix, ?_⟩
    constructor
    · intro heq g v
      have htop : fix = ⊤ := Submodule.eq_top_of_finrank_eq heq
      have hmem : v ∈ fix := by rw [htop]; trivial
      exact hmem g
    · intro hall
      have htop : fix = ⊤ := by
        ext v; exact ⟨fun _ ↦ trivial, fun _ g ↦ hall g v⟩
      change Module.finrank F fix = Module.finrank F H
      rw [htop, finrank_top]
