import OMAReductions.R_mo_87240_R2

-- Credit: @longvvy

open Finset

theorem OMA.solution : OMA.R_mo_87240_R2.H1 := by
  intro m _
  let e : Fin (Fintype.card (ZMod m)ˣ) ≃ (ZMod m)ˣ := (Fintype.equivFin (ZMod m)ˣ).symm
  let w : ℕ → (ZMod m)ˣ := fun j =>
    if h0 : j = 0 then
      if hlt : 0 < Fintype.card (ZMod m)ˣ then e ⟨0, hlt⟩ else 1
    else
      if hlt : j < Fintype.card (ZMod m)ˣ then
        (e ⟨j - 1, by omega⟩)⁻¹ * e ⟨j, hlt⟩
      else 1
  have hprod : ∀ k (hk : k < Fintype.card (ZMod m)ˣ),
      ∏ j ∈ range (k + 1), w j = e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [Finset.prod_range_one]
      simp only [w, dif_pos rfl, dif_pos hk]
    | succ k ih =>
      intro hk
      rw [Finset.prod_range_succ, ih (by omega)]
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [w, dif_neg hne, dif_pos hk, Nat.add_sub_cancel]
      exact mul_inv_cancel_left (e ⟨k, by omega⟩) (e ⟨k + 1, hk⟩)
  refine ⟨w, fun u => ?_⟩
  let idx := e.symm u
  refine ⟨idx.1 + 1, Nat.succ_pos _, idx.2, ?_⟩
  rw [hprod idx.1 idx.2]
  simp [idx]
