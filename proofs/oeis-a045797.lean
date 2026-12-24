import OMAStatements.S_oeis_a045797

open OMA.S_oeis_a045797 in
theorem OMA.solution : type_of% @OMA.S_oeis_a045797.main := by
  let : DecidablePred evenish := fun k => inferInstanceAs (Decidable (_ ∧ _))
  have per (q k : ℕ) : evenish (20 * q + k) ↔ evenish k := by
    unfold evenish
    rw [show 20 * q + k = k + 2 * q * 10 by ring, Nat.coprime_add_mul_right_left,
      show (k + 2 * q * 10) / 10 % 10 % 2 = k / 10 % 10 % 2 by omega]
  have hi : (Set.ofPred evenish).Infinite :=
    Set.infinite_of_forall_exists_gt fun a => ⟨20 * a + 1, (per a 1).2 (by decide), by omega⟩
  let f := Nat.nth evenish
  have key (m : ℕ) : f (m + 4) = f m + 20 := by
    dsimp [f]
    rw [show Nat.nth evenish m + 20 = 20 * 1 + Nat.nth evenish m by ring,
      ← Nat.nth_count ((per 1 _).2 (Nat.nth_mem_of_infinite hi m)), Nat.count_add]
    simp only [per, Nat.count_nth_of_infinite hi, show Nat.count evenish (20 * 1) = 4 by decide]
    ring_nf
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change (f (m + 1 + 4) : ℤ) = f (m + 4) + f (m + 1) - f m
  rw [key, key]
  push_cast
  ring
