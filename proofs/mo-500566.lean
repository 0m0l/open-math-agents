import OMAStatements.S_mo_500566
import Mathlib.Order.Hom.Set

theorem OMA.solution : type_of% @OMA.S_mo_500566.main := by
  constructor
  · intro α β _ _ _ _ e₁ e₂
    exact Subsingleton.elim _ _
  · intro ι α β₁ β₂ _ _ _ _ _ _ f e₁ e₂ h₁ h₂
    let φ : β₁ ≃o β₂ :=
      { toEquiv := e₁.symm.trans e₂
        map_rel_iff' := by
          intro x y
          change e₂ (e₁.symm x) ≤ e₂ (e₁.symm y) ↔ x ≤ y
          rw [← h₂.le_iff_le]
          simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
            (h₁.le_iff_le (a := x) (b := y)) }
    refine ⟨φ, ?_, fun ψ _ => Subsingleton.elim _ _⟩
    intro i
    change e₂ (e₁.symm (e₁ i)) = e₂ i
    rw [Equiv.symm_apply_apply]
