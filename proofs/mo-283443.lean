import OMAStatements.S_mo_283443

open Cardinal Ordinal Order

theorem OMA.solution : type_of% @OMA.S_mo_283443.main := by
  have hpow : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → κ < ((2 : Cardinal.{0}) ^ κ).ord.cof :=
    fun _ hκ => Cardinal.lt_cof_ord_power hκ Cardinal.one_lt_two
  refine ⟨hpow, ?_, ?_⟩
  · have hcof : (ℵ_ (ω : Ordinal.{0})).ord.cof = ℵ₀ := by
      rw [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0]
    refine ⟨hcof, ?_⟩
    intro heq
    have hlt := hpow ℵ₀ le_rfl
    rw [heq, hcof] at hlt
    exact lt_irrefl _ hlt
  · intro κ hκ
    have hlim : IsSuccLimit (succ κ).ord :=
      Cardinal.isSuccLimit_ord (hκ.trans (le_succ κ))
    rw [ord_aleph, cof_omega hlim, (Cardinal.isRegular_succ hκ).cof_ord]
    exact ⟨rfl, lt_succ κ⟩
