import OMAStatements.S_mo_429410
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_429410.main := by
  intro G _ _ N H u hN hp hG hH hK
  have h1 : Nat.card (N.subgroupOf H) ∣ 4 := hK _ inferInstance hp.comap_subtype
  have h2 : Nat.card (H ⊓ N : Subgroup G) = Nat.card (N.subgroupOf H) := by
    rw [inf_comm, ← Subgroup.subgroupOf_map_subtype]
    exact (Nat.card_congr (Subgroup.equivMapOfInjective _ H.subtype H.subtype_injective).toEquiv).symm
  have h3 : Nat.card (N.subgroupOf H) * N.relIndex H = 4 * u := by
    rw [← hH]; exact Subgroup.card_mul_index _
  have hNpos : 0 < Nat.card N := Nat.card_pos
  have h4 : N.index = u := by
    have := N.card_mul_index
    rw [hG] at this
    exact Nat.eq_of_mul_eq_mul_left hNpos this
  have h5 : N.relIndex H * (H ⊔ N).index = u := by
    rw [← h4, ← Subgroup.relIndex_sup_right, Subgroup.relIndex_mul_index le_sup_right]
  have hu : 0 < u := by
    rw [← h4]; exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hc : Nat.card (N.subgroupOf H) ≤ 4 := Nat.le_of_dvd (by norm_num) h1
  have hr : N.relIndex H ≤ u := Nat.le_of_dvd hu ⟨_, h5.symm⟩
  rw [h2]
  generalize Nat.card (N.subgroupOf H) = c at *
  generalize N.relIndex H = r at *
  have hr2 : r = u := by nlinarith
  subst hr2
  refine ⟨Nat.eq_of_mul_eq_mul_right hu h3, ?_⟩
  rw [← Subgroup.index_eq_one]
  exact Nat.eq_of_mul_eq_mul_left hu (by rw [h5, mul_one])
