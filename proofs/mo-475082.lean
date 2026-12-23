import OMAStatements.S_mo_475082
open OMA.S_mo_475082
theorem OMA.solution : type_of% @OMA.S_mo_475082.main := by
  intro K V _ _ _ _ cls n m x y
  change _ • (∑ _σ : Equiv.Perm (Fin n), ∑ _τ : Equiv.Perm (Fin m), cls (union x.graph y.graph)) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K, smul_smul, smul_smul]
  have h (a : ℕ) : (a.factorial : K) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  field_simp [h]
  simp_all
