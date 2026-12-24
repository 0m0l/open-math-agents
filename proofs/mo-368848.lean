import OMAStatements.S_mo_368848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368848.main := by
  intro L T hinf ⟨M, hM⟩
  set κ := (2 : Cardinal) ^ (Cardinal.aleph0 + L.card + Cardinal.mk M)
  have hlt : Cardinal.mk M < κ := by
    calc Cardinal.mk M ≤ Cardinal.aleph0 + L.card + Cardinal.mk M := le_add_self
      _ < κ := Cardinal.cantor _
  have h1 : Cardinal.aleph0 ≤ κ := by
    calc Cardinal.aleph0 ≤ Cardinal.aleph0 + L.card + Cardinal.mk M := by
          rw [add_assoc]; exact le_self_add
      _ ≤ κ := (Cardinal.cantor _).le
  have h2' : L.card ≤ κ := by
    calc L.card ≤ Cardinal.aleph0 + L.card + Cardinal.mk M := by
          rw [add_comm Cardinal.aleph0, add_assoc]; exact le_self_add
      _ ≤ κ := (Cardinal.cantor _).le
  obtain ⟨N, hN⟩ := FirstOrder.Language.Theory.exists_model_card_eq hinf κ h1 (by simpa using h2')
  obtain ⟨e⟩ := hM N
  have := Cardinal.mk_le_of_injective e.injective
  rw [hN] at this
  exact absurd hlt (not_lt.2 this)
