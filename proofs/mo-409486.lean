import OMAStatements.S_mo_409486

/-!
Source: https://mathoverflow.net/questions/409486
Credit: @Kay0k1

Restricted-product model only: binary local choices at infinitely many places give infinitely many finite-support packets even after an even-parity constraint. No automorphic realization or cuspidality is asserted.
-/

theorem OMA.solution : type_of% @OMA.S_mo_409486.main := by
  let f : ℕ → Finset ℕ := fun n => {0, n+1}
  have hi : Function.Injective f := by
    intro i j h
    have hm : i+1 ∈ f j := h ▸ (show i+1 ∈ f i by simp [f])
    simpa [f] using hm
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n, rfl⟩
  change Even (f n).card
  simp [f, Finset.card_insert_of_notMem]
