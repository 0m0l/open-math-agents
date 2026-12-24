import OMAStatements.S_mo_119617
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_119617.main := by
  intro B G I _ _ σ χ
  constructor
  · intro h
    choose b hb0 hb using h
    let e : (I → B) ≃ₗ[B] (I → B) :=
      { toFun := fun v i => b i * v i
        invFun := fun v i => (b i)⁻¹ * v i
        map_add' := fun x y => by funext i; simp [mul_add]
        map_smul' := fun c x => by funext i; simp [mul_left_comm]
        left_inv := fun v => by funext i; simp [hb0 i]
        right_inv := fun v => by funext i; simp [hb0 i] }
    refine ⟨e, fun i => ?_, fun i g j => ?_⟩
    · show b i * (Pi.single i 1 : I → B) i ≠ 0
      simp [hb0 i]
    · show σ g (b j * (Pi.single i 1 : I → B) j) * χ g j = b j * (Pi.single i 1 : I → B) j
      by_cases hj : j = i
      · subst hj; simpa using hb j g
      · simp [Pi.single_eq_of_ne hj]
  · rintro ⟨e, h0, h⟩ i
    exact ⟨_, h0 i, fun g => h i g i⟩
