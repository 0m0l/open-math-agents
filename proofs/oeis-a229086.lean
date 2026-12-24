import OMAStatements.S_oeis_a229086

open OMA.S_oeis_a229086

private theorem w : (297883 : ℕ).divisors = {1, 89, 3347, 297883} := by
  have p : Nat.Prime 89 := by decide
  have q : Nat.Prime 3347 := by norm_num
  have f : 297883 = 89 * 3347 := by decide
  ext d
  rw [Nat.mem_divisors]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, _⟩
    have h : d ∣ (89 : ℕ) * 3347 := f ▸ hd
    obtain ⟨a, b, c, d, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    rcases (Nat.dvd_prime p).mp c with rfl | rfl <;>
      rcases (Nat.dvd_prime q).mp d with rfl | rfl <;> decide
  · rintro (rfl | rfl | rfl | rfl) <;> decide

private theorem m : 297883 ∈ a229086 := by
  change 0 < 297883 ∧ divisorWord 297883 = (divisorWord 297883).reverse
  refine ⟨by decide, ?_⟩
  let divisors : List ℕ := [1, 89, 3347, 297883]
  have t : divisors.toFinset = {1, 89, 3347, 297883} := by
    ext
    simp [divisors]
  have s : divisors.toFinset.sort = divisors :=
    (List.toFinset_sort (· ≤ ·) (show divisors.Nodup by decide)).2 (by decide)
  unfold divisorWord
  rw [w, ← t, s]
  decide

theorem OMA.solution : type_of% @OMA.S_oeis_a229086.main := by
  have g : 1 < 297883 := by decide
  have n : ¬ Nat.Prime 297883 := by
    intro prime
    have d : 89 ∣ (297883 : ℕ) := by decide
    rcases (Nat.dvd_prime prime).mp d with h | h <;> omega
  refine ⟨?_, ⟨297883, m, g, n⟩⟩
  intro equal_terms
  have t : 297883 ∈ a229086Tail := ⟨g, m⟩
  have a : 297883 ∈ a161387 := equal_terms ▸ t
  exact n a.1
