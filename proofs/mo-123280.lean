import OMAStatements.S_mo_123280
import Mathlib

-- Problem: mo-123280
-- Upstream: https://mathoverflow.net/questions/123280
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_123280.main := by
  intro C D _ _ L R₀ ε h
  constructor
  · refine ⟨fun Y Z g => (h (R₀ Y) Z (ε Y ≫ g)).exists.choose,
      fun Y Z g => (h (R₀ Y) Z (ε Y ≫ g)).exists.choose_spec, ?_⟩
    intro m hm
    funext Y Z g
    exact (h (R₀ Y) Z (ε Y ≫ g)).unique (hm Y Z g)
      (h (R₀ Y) Z (ε Y ≫ g)).exists.choose_spec
  let e : ∀ X Y, (L.obj X ⟶ Y) ≃ (X ⟶ R₀ Y) := fun X Y =>
    { toFun := fun f => (h X Y f).exists.choose
      invFun := fun g => L.map g ≫ ε Y
      left_inv := fun f => (h X Y f).exists.choose_spec
      right_inv := fun g => (h X Y _).unique (h X Y (L.map g ≫ ε Y)).exists.choose_spec rfl }
  have he : ∀ X' X Y (f : X' ⟶ X) (g : L.obj X ⟶ Y),
      e X' Y (L.map f ≫ g) = f ≫ e X Y g := by
    intro X' X Y f g
    rw [← Equiv.eq_symm_apply]
    change _ = L.map (f ≫ e X Y g) ≫ ε Y
    rw [L.map_comp, Category.assoc]
    exact congrArg (L.map f ≫ ·) ((e X Y).symm_apply_apply g).symm
  refine ⟨Adjunction.rightAdjointOfEquiv e he, Adjunction.adjunctionOfEquivRight e he,
    fun _ => rfl, ?_⟩
  intro Y
  change HEq (L.map (𝟙 (R₀ Y)) ≫ ε Y) (ε Y)
  simp
