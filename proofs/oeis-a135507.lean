import OMAStatements.S_oeis_a135507

open OMA.S_oeis_a135507 in
theorem OMA.solution : type_of% @OMA.S_oeis_a135507.main := by
  classical
  have L m k : k ∈ below m ↔ k < m ∧ k ∈ below (k + 1) := by
    induction m <;> grind [below]
  have E e (h : e ∈ below (e + 1)) : ∃ m, b m = e ∧ 2 ≤ e ∧ (2 ∣ e → e = 2) :=
    ⟨_, Nat.nth_count h, by grind [below, L e 2]⟩
  intro n _ p _ h
  rw [Nat.prime_def] at h
  grind [below, h.2 2]
