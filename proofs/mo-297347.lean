import OMAStatements.S_mo_297347
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_297347.main := by
  refine ⟨?_, ?_, fun _ _ _ _ _ _ _ _ _ _ _ ↦ rfl⟩
  · intro G _ Γ
    dsimp only
    let V : Submodule ℂ (G → ℂ) :=
      { carrier := {f | ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x}
        add_mem' := fun ha hb γ hγ x ↦ by simp [ha γ hγ x, hb γ hγ x]
        zero_mem' := fun _ _ _ ↦ rfl
        smul_mem' := fun c _ ha γ hγ x ↦ by simp [ha γ hγ x] }
    let Rg (g : G) : Module.End ℂ V :=
      { toFun := fun f ↦ ⟨fun x ↦ f.1 (x * g), fun γ hγ x ↦ by
          dsimp only; rw [mul_assoc]; exact f.2 γ hγ (x * g)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let R : G →* Module.End ℂ V :=
      { toFun := Rg
        map_one' := by ext f x; simp [Rg]
        map_mul' := fun g₁ g₂ ↦ by
          ext f x
          change f.1 (x * (g₁ * g₂)) = f.1 (x * g₁ * g₂)
          rw [mul_assoc] }
    exact ⟨R, fun g f x ↦ rfl⟩
  · intro G _ _ f g
    exact Equiv.sum_comp (Equiv.mulRight g) (fun x : G ↦ ‖f x‖ ^ 2)
