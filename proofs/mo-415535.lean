import OMAStatements.S_mo_415535
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415535.main := by
  intro Cell arrow known data
  classical
  constructor
  · rintro ⟨field, hk, ha⟩ x y hx hy hxy
    rw [← hk x hx, ← hk y hy]
    clear hx hy
    induction hxy with
    | rel a b h => linarith [ha a b h]
    | refl => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    refine ⟨fun x => if hx : ∃ y ∈ known, Relation.EqvGen arrow x y then data hx.choose else 0, ?_, ?_⟩
    · intro x hx
      have hex : ∃ y ∈ known, Relation.EqvGen arrow x y := ⟨x, hx, Relation.EqvGen.refl x⟩
      simp only [dif_pos hex]
      exact h _ _ hex.choose_spec.1 hx (Relation.EqvGen.symm _ _ hex.choose_spec.2)
    · intro x y hxy
      have e : (∃ z ∈ known, Relation.EqvGen arrow x z) ↔ (∃ z ∈ known, Relation.EqvGen arrow y z) := by
        constructor
        · rintro ⟨z, hz, h'⟩
          exact ⟨z, hz, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hxy)) h'⟩
        · rintro ⟨z, hz, h'⟩
          exact ⟨z, hz, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hxy) h'⟩
      by_cases hx : ∃ z ∈ known, Relation.EqvGen arrow x z
      · have hy := e.mp hx
        simp only [dif_pos hx, dif_pos hy, sub_eq_zero]
        apply h _ _ hy.choose_spec.1 hx.choose_spec.1
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hy.choose_spec.2)
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hxy)) hx.choose_spec.2)
      · have hy : ¬ ∃ z ∈ known, Relation.EqvGen arrow y z := fun h' => hx (e.mpr h')
        simp only [dif_neg hx, dif_neg hy, sub_self]
