import OMAStatements.S_oeis_a159999

open OMA.S_oeis_a159999

-- stopping n is Nat.find by dif_pos; a repeat would hit 1 too early, so only index 0 sits at n.
theorem OMA.solution : type_of% @OMA.S_oeis_a159999.main := by
  intro C n hn
  have A (i k) : trajectory n (i + k) = trajectory (trajectory n i) k := by
    induction k <;> simp [trajectory, *]
  have e : stopping n = Nat.find (C n hn) := dif_pos _
  have K : ∀ i j, i < j → j ≤ stopping n → trajectory n i ≠ trajectory n j := fun i j _ hj h =>
    Nat.find_min (C n hn) (by omega : i + (stopping n - j) < _) (by rw [A, h, ← A, Nat.add_sub_cancel' hj, e, Nat.find_spec (C n hn)])
  refine ⟨K, ?_⟩
  rw [show hits n (· ≤ n) = insert 0 (hits n (· < n)) by
    ext (_ | i) <;> simp [hits, trajectory]; exact fun h => (K 0 _ (by omega) h).symm.le_iff_lt,
    Finset.card_insert_of_notMem (by simp [hits, trajectory]), add_comm]
