import OMAStatements.S_mo_207544
theorem OMA.solution : type_of% @OMA.S_mo_207544.main :=
fun _ _ _ σ _ h _ _ _ _ l₁ a _ ⟨v, w, n⟩ l₂ =>
  let ⟨x, hx⟩ := not_forall.mp (h ∘ RingEquiv.ext)
  (mul_eq_zero.mp ((sub_mul x (σ x) _).symm ▸ sub_eq_zero.mpr (((l₁ x v w).symm.trans (a x v w)).trans (l₂ (σ x) v w)))).elim (hx ∘ Eq.symm ∘ sub_eq_zero.mp) n
