import OMAStatements.S_mo_269334

open OMA.S_mo_269334

-- Transposing labels (vertex to bicliques) gives biclique families and back with the same formula,
-- so both directions are one convert plus an ext/simp showing the two edge sets agree.
theorem OMA.solution : type_of% @OMA.S_mo_269334.main := by
  intros
  simp [minimumAdded, Finset.inf_le_iff]
  constructor <;> exact fun ⟨l, r, h⟩ => ⟨fun i => {x | i ∈ l x}, fun i => {y | i ∈ r y}, by convert h <;> ext <;> simp [induced, Finset.Nonempty]⟩
