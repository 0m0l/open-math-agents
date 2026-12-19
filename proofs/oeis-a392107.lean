import OMAStatements.S_oeis_a392107

open OMA.S_oeis_a392107

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392107.main) := by
  intro h
  obtain ⟨n, hn⟩ := (h 2 (by decide)).nonempty
  change 0 < n ∧ firstAt n 2 at hn
  obtain ⟨_, hword, hmatch⟩ := hn.2.1
  let i : Fin (word n).length := ⟨0, List.length_pos_iff.mpr hword⟩
  have hget := hmatch i
  change (word n).get i = Nat.nth Nat.Prime 1 % 3 at hget
  rw [Nat.nth_prime_one_eq_three] at hget
  change (word n).get i = 0 at hget
  have hmem := List.get_mem (word n) i
  rw [hget] at hmem
  simp only [word, List.mem_map] at hmem
  obtain ⟨d, _, hd⟩ := hmem
  omega
