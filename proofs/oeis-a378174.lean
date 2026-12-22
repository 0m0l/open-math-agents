import OMAStatements.S_oeis_a378174

open OMA.S_oeis_a378174 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a378174.main) := by
  intro h
  have hb : ∀ n (g : Fin n → Fin n → Bool), clues g ≤ n * n + n * n := fun n g => by
    simpa [clues] using add_le_add (Finset.card_filter_le (Finset.univ : Finset (Fin n × Fin n)) _)
      (Finset.card_filter_le (Finset.univ : Finset (Fin n × Fin n)) _)
  have : Std.Symm (adj fun _ _ : Fin 6 => true) := ⟨fun p q h => by
    simp [adj, Fin.ext_iff] at *; omega⟩
  have hr : ∀ i j (hi : i < 6) (hj : j < 6),
      Relation.ReflTransGen (adj fun _ _ => true) (0, 0) (⟨i, hi⟩, ⟨j, hj⟩) := by
    intro i j hi hj
    induction i with
    | zero => induction j with
      | zero => exact .refl
      | succ j ih => exact (ih (by omega)).tail (by simp [adj])
    | succ i ih => exact (ih (by omega)).tail (by simp [adj])
  have e6 : 12 ≤ a 6 := le_csSup ⟨_, by rintro c ⟨g, -, rfl⟩; exact hb 6 g⟩
    ⟨fun _ _ => true, ⟨fun _ _ => rfl, by intro i j _ _; simp [acrossStart, cellAt]; omega,
      by intro i j _ _; simp [downStart, cellAt]; omega,
      fun p q _ _ => (Std.Symm.symm _ _ (hr _ _ p.1.2 p.2.2)).trans (hr _ _ q.1.2 q.2.2)⟩,
      by decide +kernel⟩
  have e1 : a 1 ≤ 2 := csSup_le' (by rintro c ⟨g, -, rfl⟩; exact hb 1 g)
  have h6 := h.1 6 (le_refl 6) (by decide) (by decide) (by decide) (by decide)
  norm_num at h6
  omega
