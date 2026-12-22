import OMAStatements.S_mo_287565
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-- A largest nonzero difference class gives a partial symmetry by translation. -/
theorem OMA.solution : type_of% @OMA.S_mo_287565.main := by
  classical
  intro n hn G _ _ M x hM
  let pairs := (Finset.univ : Finset (Fin n)).offDiag
  let shifts := (Finset.univ : Finset G).erase 0
  let diff (p : Fin n × Fin n) := x p.2 - x p.1
  let fiber (t : G) := pairs.filter (fun p => diff p = t)
  have pairs_card : pairs.card = n * (n - 1) := by
    simp [pairs, Nat.mul_sub_one]
  have shifts_card : shifts.card = Fintype.card G - 1 := by
    simp [shifts]
  have maps_to : ∀ p ∈ pairs, diff p ∈ shifts := by
    intro p hp
    have hne := (Finset.mem_offDiag.mp hp).2.2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    exact hne (x.injective (sub_eq_zero.mp h).symm)
  have shifts_nonempty : shifts.Nonempty := by
    have pairs_pos : 0 < pairs.card := by
      rw [pairs_card]
      exact Nat.mul_pos (by omega) (by omega)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp pairs_pos
    exact ⟨diff p, maps_to p hp⟩
  obtain ⟨t, ht, largest⟩ := Finset.exists_max_image shifts (fun t => (fiber t).card)
    shifts_nonempty
  have t_ne : t ≠ 0 := (Finset.mem_erase.mp ht).1
  have translate {p : Fin n × Fin n} (hp : p ∈ fiber t) : x p.2 = x p.1 + t :=
    sub_eq_iff_eq_add'.mp (Finset.mem_filter.mp hp).2
  have bound : n * (n - 1) ≤ (Fintype.card G - 1) * (fiber t).card := by
    rw [← pairs_card, ← shifts_card, Nat.mul_comm]
    exact Finset.card_le_mul_card_image_of_maps_to maps_to _ largest
  refine ⟨t, fiber t, t_ne, fun _ hp => translate hp, ⟨?_, ?_, ?_, ?_⟩, bound⟩
  · intro p hp q hq h
    apply Prod.ext h
    apply x.injective
    rw [translate hp, translate hq, h]
  · intro p hp q hq h
    apply Prod.ext _ h
    apply x.injective
    apply add_right_cancel (b := t)
    rw [← translate hp, ← translate hq, h]
  · intro p hp h
    apply t_ne
    have hshift := (Finset.mem_filter.mp hp).2
    simpa [diff, h] using hshift.symm
  · intro p hp q hq
    apply hM
    rw [translate hp, translate hq, add_sub_add_right_eq_sub]
