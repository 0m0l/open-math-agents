import OMAStatements.S_mo_76777
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76777.main := by
  refine ⟨?_, ?_, ?_, fun g₁ g₂ ↦ ⟨by omega, by omega⟩⟩
  · intro A X _ _ x₀
    let e : A ≃ X :=
      { toFun := fun a ↦ a +ᵥ x₀
        invFun := fun x ↦ x -ᵥ x₀
        left_inv := fun a ↦ vadd_vsub a x₀
        right_inv := fun x ↦ vsub_vadd x x₀ }
    exact ⟨e, fun a b ↦ add_vadd a b x₀, zero_vadd A x₀, (Nat.card_congr e).symm⟩
  · intro A X Y _ _ _ x₀ y₀
    let f : X ≃ Y :=
      { toFun := fun x ↦ (x -ᵥ x₀) +ᵥ y₀
        invFun := fun y ↦ (y -ᵥ y₀) +ᵥ x₀
        left_inv := fun x ↦ by simp [vadd_vsub, vsub_vadd]
        right_inv := fun y ↦ by simp [vadd_vsub, vsub_vadd] }
    refine ⟨f, fun a x ↦ ?_, by simp [f]⟩
    change ((a +ᵥ x) -ᵥ x₀) +ᵥ y₀ = a +ᵥ ((x -ᵥ x₀) +ᵥ y₀)
    rw [vadd_vsub_assoc, add_vadd]
  · intro G A X _ _ _ actA actX hcomp x₀ c hc g h
    have h1 : actX (g * h) x₀ = c (g * h) +ᵥ x₀ := hc (g * h)
    have h2 : actX (g * h) x₀ = (actA g (c h) + c g) +ᵥ x₀ := by
      rw [map_mul, Equiv.Perm.mul_apply, hc h, hcomp, hc g, add_vadd]
    exact vadd_right_cancel x₀ (h1.symm.trans h2)
