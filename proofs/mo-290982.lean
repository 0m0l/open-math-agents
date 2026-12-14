import OMAStatements.S_mo_290982

open OMA.S_mo_290982

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290982.main) := by
  intro h
  have hOne : (1 : ℤ) ∈ AddSubgroup.closure ((∅ : Set ℤ) ∪ {1}) :=
    AddSubgroup.subset_closure (by simp)
  have hTwo : (2 : ℤ) ∈ AddSubgroup.closure ((∅ : Set ℤ) ∪ {1}) := by
    have hSum := (AddSubgroup.closure ((∅ : Set ℤ) ∪ {1})).add_mem hOne hOne
    rw [show (1 : ℤ) + 1 = 2 by decide] at hSum
    exact hSum
  have hNonzero : (2 : ℤ) ∉ AddSubgroup.closure (∅ : Set ℤ) := by
    simp
  have hExchange := h.2 ∅ 1 2 hTwo hNonzero
  let H : AddSubgroup ℤ :=
    { carrier := {x | 2 ∣ x}
      zero_mem' := dvd_zero _
      add_mem' := fun hx hy => dvd_add hx hy
      neg_mem' := fun hx => dvd_neg.mpr hx }
  have hSubset : ((∅ : Set ℤ) ∪ {2}) ⊆ H := by
    simp [H]
  have hLe := (h.1 ((∅ : Set ℤ) ∪ {2}) H).2 hSubset
  exact (by decide : ¬ (2 : ℤ) ∣ 1) (hLe hExchange)
