import OMAStatements.S_mo_112558

open OMA.S_mo_112558

theorem OMA.solution : type_of% @OMA.S_mo_112558.main := by
  intro k _ M _ _ _ x r N hsurj hrank
  let step (j : ℕ) : M (N+j) ≃ₗ[k] M (N+(j+1)) :=
    LinearEquiv.ofBijective (x (N+j)) (by
      have hj : N ≤ N+j := Nat.le_add_right N j
      have hj' : N ≤ N+(j+1) := Nat.le_add_right N (j+1)
      have hd := (hrank (N+j) hj).trans (hrank (N+(j+1)) hj').symm
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
        (hsurj (N+j) hj), hsurj (N+j) hj⟩)
  let e : ∀ j : ℕ, (Fin r → k) ≃ₗ[k] M (N+j) :=
    Nat.rec (motive := fun j => (Fin r → k) ≃ₗ[k] M (N+j))
      (Module.finBasisOfFinrankEq k (M N) (hrank N le_rfl)).equivFun.symm
      (fun j prev => prev.trans (step j))
  exact ⟨e, fun j v => rfl⟩
