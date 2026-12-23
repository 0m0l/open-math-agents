import OMAStatements.S_mo_283443
import Mathlib

open Cardinal Ordinal Order

theorem OMA.solution : type_of% @OMA.S_mo_283443.main := by
  refine ⟨fun κ hκ => Cardinal.lt_cof_ord_power hκ Cardinal.one_lt_two, ⟨?_, ?_⟩, fun κ hκ => ?_⟩
  · rw [Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]
  · intro h
    have h1 := Cardinal.lt_cof_ord_power (le_refl ℵ₀) Cardinal.one_lt_two
    rw [h, Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0] at h1
    exact lt_irrefl _ h1
  · have h1 : (ℵ_ (succ κ).ord).ord.cof = succ κ := by
      rw [Cardinal.ord_aleph,
        Ordinal.cof_omega (Cardinal.isSuccLimit_ord (hκ.trans (Order.le_succ κ))),
        (Cardinal.isRegular_succ hκ).cof_ord]
    refine ⟨h1, ?_⟩
    rw [h1]
    exact Order.lt_succ κ
