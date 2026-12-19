import OMAStatements.S_mo_381972
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381972.main := by
  refine ⟨fun X x => by cases x; rfl, fun X Y Z f g x => by cases x; rfl, ?_, ?_, ?_⟩
  · refine ⟨fun X Y => (Equiv.prodSumDistrib ℕ X Y), fun X Y X' Y' f g x => ?_⟩
    rcases x with ⟨n, x | y⟩ <;> rfl
  · obtain ⟨e⟩ : Nonempty (ℕ ≃ ℕ ⊕ ℕ) := ⟨Equiv.natSumNatEquivNat.symm⟩
    refine ⟨fun X Y =>
      { toFun := fun q => match e q.1 with
          | .inl m => .inl ((m, q.2.1), q.2.2)
          | .inr m => .inr (q.2.1, (m, q.2.2))
        invFun := fun s => match s with
          | .inl ((m, x), y) => (e.symm (.inl m), (x, y))
          | .inr (x, (m, y)) => (e.symm (.inr m), (x, y))
        left_inv := by
          rintro ⟨n, x, y⟩
          cases h : e n with
          | inl m => simp only [h]; rw [← h, Equiv.symm_apply_apply]
          | inr m => simp only [h]; rw [← h, Equiv.symm_apply_apply]
        right_inv := by
          rintro (⟨⟨m, x⟩, y⟩ | ⟨x, m, y⟩) <;> simp }, fun X Y X' Y' f g x => ?_⟩
    rcases x with ⟨n, x, y⟩
    cases h : e n <;> simp [h, OMA.S_mo_381972.dmap] <;> rfl
  · intro h
    obtain ⟨f, -, -⟩ := h Empty
    exact (f (0, PUnit.unit)).elim
