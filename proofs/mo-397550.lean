import OMAStatements.S_mo_397550
import Mathlib

open OMA.S_mo_397550

theorem OMA.solution : type_of% @OMA.S_mo_397550.main := by
  intro X Y _ _ f
  constructor
  · intro good x₀ x₁ h
    have hpoint : LiftsAgainstTerminal f PUnit := by
      intro g y hg
      exact ⟨g PUnit.unit, hg PUnit.unit, fun z =>
        congrArg g (Subsingleton.elim z PUnit.unit)⟩
    -- The two points can sit at any two points of the same fiber.
    let g : C(PUnit ⊕ PUnit, X) :=
      ⟨Sum.elim (fun _ => x₀) (fun _ => x₁), continuous_const.sumElim continuous_const⟩
    have hg : ∀ z, f (g z) = f x₁ := by
      intro z
      cases z with
      | inl z => exact h
      | inr z => rfl
    obtain ⟨x, _, hx⟩ := good PUnit PUnit hpoint hpoint g (f x₁) hg
    exact (hx (Sum.inl PUnit.unit)).trans (hx (Sum.inr PUnit.unit)).symm
  · intro injective A B _ _ hA _ g y hg
    let left : C(A, A ⊕ B) := ⟨Sum.inl, continuous_inl⟩
    obtain ⟨x, hx, _⟩ := hA (g.comp left) y (fun a => hg (Sum.inl a))
    exact ⟨x, hx, fun z => injective ((hg z).trans hx.symm)⟩
