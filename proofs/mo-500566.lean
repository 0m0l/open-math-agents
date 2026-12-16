import OMAStatements.S_mo_500566
import Mathlib

/-!
Induction shows that every order automorphism moves points upwards.
Apply this to both comparisons of the two order isomorphisms.
Strict monotonicity recovers the order from the common values.
-/

theorem OMA.solution : type_of% @OMA.S_mo_500566.main := by
  constructor
  · intro α β _ _ _ _ e₁ e₂
    have h (e d : α ≃o β) (x : α) : e x ≤ d x := by
      apply WellFoundedLT.induction x
      intro x ih
      by_contra! hlt
      have hx : e.symm (d x) < x := by
        simpa using e.symm.strictMono hlt
      have hy := ih _ hx
      rw [e.apply_symm_apply] at hy
      exact (d.strictMono hx).not_ge hy
    exact OrderIso.ext (funext fun x => le_antisymm (h e₁ e₂ x) (h e₂ e₁ x))
  · intro ι α β₁ β₂ _ _ _ _ _ _ f e₁ e₂ h₁ h₂
    let φ : β₁ ≃o β₂ :=
      { toEquiv := e₁.symm.trans e₂
        map_rel_iff' := by
          intro x y
          change e₂ (e₁.symm x) ≤ e₂ (e₁.symm y) ↔ x ≤ y
          rw [← h₂.le_iff_le, ← h₁.le_iff_le]
          simp }
    have hp (i : ι) : φ (e₁ i) = e₂ i := by simp [φ]
    refine ⟨φ, hp, fun ψ hψ => OrderIso.ext (funext fun x => ?_)⟩
    obtain ⟨i, rfl⟩ := e₁.surjective x
    exact (hψ i).trans (hp i).symm
