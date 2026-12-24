import OMAReductions.R_mo_508996_R1

-- Sort the triples in H by the subgroup K ≤ H they generate.
theorem OMA.solution : OMA.R_mo_508996_R1.H2 := by
  classical
  intro G _ _ _ C H
  have := Nat.card_congr (show ((i : Fin 3) → {x : G // x ∈ C i ∧ x ∈ H}) ≃ (K : {K : Subgroup G // K ≤ H}) ×
      {t : Fin 3 → G // (∀ i, t i ∈ C i) ∧ Subgroup.closure (Set.range t) = K} from
    { toFun := fun t => ⟨⟨_, (Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun i => (t i).2.2)⟩,
        fun i => t i, fun i => (t i).2.1, rfl⟩
      invFun := fun p i => ⟨p.2.1 i, p.2.2.1 i, p.1.2 (p.2.2.2.le (Subgroup.subset_closure ⟨i, rfl⟩))⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨K, hK⟩, u, hc, he⟩ => by obtain rfl : _ = K := he; rfl })
  simp only [Nat.card_pi, Nat.card_sigma] at this
  rw [← Finset.sum_filter, Finset.sum_subtype (p := (· ≤ H)) (Finset.univ.filter (· ≤ H)) (by simp)]
  exact_mod_cast this
