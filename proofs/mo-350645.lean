import OMAStatements.S_mo_350645

-- Induction on k with k <= q built into the claim (no case split on k < q);
-- the new coordinate k is solved by a root of the slice polynomial, earlier ones are kept by hstay.
theorem OMA.solution : type_of% @OMA.S_mo_350645.main := by
  intro p q _ hle f hstay hslice y
  have H (k : ℕ) : k ≤ q → ∃ x : Fin p → ℂ, ∀ i : Fin q, i < k → MvPolynomial.eval x (f i) = y i := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have ⟨x, hx⟩ := ih (by omega)
      have ⟨g, hg, hs⟩ := hslice ⟨k, hk⟩ x
      have ⟨z, hz⟩ := IsAlgClosed.eval_surjective hg (y ⟨k, hk⟩)
      exact ⟨_, fun j hj => if h : j < k then (hstay j ⟨k, hk⟩ h x z).trans (hx j h) else
        (Fin.ext (by omega : j.1 = k) : j = ⟨k, hk⟩) ▸ (hs z).trans hz⟩
  exact (H q le_rfl).imp fun x hx => funext fun i => hx i i.2
