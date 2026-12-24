import OMAStatements.S_mo_485037

-- Credit: @bigdegenenergy
namespace OMA.R_mo_485037_R1

/-- Exclude pairs with exactly one factor congruent to 2 modulo 4 and the
other factor odd, as detected by these Fibonacci index residues. -/
def H1 : Prop :=
  ∀ m n : ℕ, (m % 6 = 3 ∧ n % 3 ≠ 0) ∨ (n % 6 = 3 ∧ m % 3 ≠ 0) →
    ¬ OMA.S_mo_485037.IsPerfectPower (Nat.fib m * Nat.fib n)

/-- The Fibonacci classification on the complementary index pairs. -/
def H2 : Prop :=
  ∀ m n : ℕ, 2 < m → m < n →
    ¬ ((m % 6 = 3 ∧ n % 3 ≠ 0) ∨ (n % 6 = 3 ∧ m % 3 ≠ 0)) →
    OMA.S_mo_485037.IsPerfectPower (Nat.fib m * Nat.fib n) →
    Nat.fib m * Nat.fib n = 2 ^ 4

/-- The outstanding Lucas classification, in the direction that excludes
additional perfect powers. -/
def H3 : Prop :=
  ∀ m n : ℕ, m < n →
    OMA.S_mo_485037.IsPerfectPower (OMA.S_mo_485037.lucas m * OMA.S_mo_485037.lucas n) →
    OMA.S_mo_485037.lucas m * OMA.S_mo_485037.lucas n ∈ ({2 ^ 3, 6 ^ 2, 2 ^ 2} : Set ℕ)

section ResidueObstruction

private theorem fib_mod_four_period (n : ℕ) :
    Nat.fib (n + 6) % 4 = Nat.fib n % 4 ∧
      Nat.fib (n + 1 + 6) % 4 = Nat.fib (n + 1) % 4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change Nat.fib ((n + 6) + 2) % 4 = Nat.fib (n + 2) % 4
    rw [@Nat.fib_add_two (n + 6), @Nat.fib_add_two n]
    rw [Nat.add_mod (Nat.fib (n + 6)), Nat.add_mod (Nat.fib n), ih.1]
    exact congrArg (fun t => (Nat.fib n % 4 + t) % 4) ih.2

private theorem fib_mod_four_residue (n : ℕ) :
    Nat.fib n % 4 = Nat.fib (n % 6) % 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · rw [Nat.mod_eq_of_lt hn]
    · have he : n - 6 + 6 = n := by omega
      calc
        Nat.fib n % 4 = Nat.fib (n - 6) % 4 := by
          rw [← (fib_mod_four_period (n - 6)).1, he]
        _ = Nat.fib ((n - 6) % 6) % 4 := ih (n - 6) (by omega)
        _ = Nat.fib (n % 6) % 4 := by
          rw [show (n - 6) % 6 = n % 6 by omega]

private theorem fib_mul_mod_four {m n : ℕ} (hm : m % 6 = 3) (hn : n % 3 ≠ 0) :
    (Nat.fib m * Nat.fib n) % 4 = 2 := by
  have hm4 : Nat.fib m % 4 = 2 := by
    rw [fib_mod_four_residue, hm]
    decide
  have hn4 : Nat.fib n % 4 = 1 ∨ Nat.fib n % 4 = 3 := by
    rw [fib_mod_four_residue]
    have hr : n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  rw [Nat.mul_mod, hm4]
  rcases hn4 with h | h <;> rw [h]

private theorem not_perfect_power_mod_four {x : ℕ} (hx : x % 4 = 2) :
    ¬ OMA.S_mo_485037.IsPerfectPower x := by
  rintro ⟨k, e, _, he, rfl⟩
  have heven : 2 ∣ k ^ e := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨c, hc⟩ := Nat.prime_two.dvd_of_dvd_pow heven
  have hsplit : e = 2 + (e - 2) := by omega
  have hfour : 4 ∣ k ^ e := by
    refine ⟨c ^ 2 * k ^ (e - 2), ?_⟩
    calc
      k ^ e = k ^ 2 * k ^ (e - 2) := by rw [← pow_add, ← hsplit]
      _ = 4 * (c ^ 2 * k ^ (e - 2)) := by rw [hc]; ring
  exact (by decide : (2 : ℕ) ≠ 0) (hx.symm.trans (Nat.mod_eq_zero_of_dvd hfour))

/-- The modulo-four obstruction proves the first step without any open input. -/
theorem fib_residue_case : H1 := by
  intro m n h
  apply not_perfect_power_mod_four
  rcases h with ⟨hm, hn⟩ | ⟨hn, hm⟩
  · exact fib_mul_mod_four hm hn
  · rw [mul_comm]
    exact fib_mul_mod_four hn hm

end ResidueObstruction

/-- Split the Fibonacci pairs by the residue test. The Lucas upper inclusion
is independent, and all reverse inclusions are given by explicit witnesses. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_485037.main := by
  intro h1 h2 h3
  constructor
  · ext x
    constructor
    · rintro ⟨hp, m, n, hm, hmn, rfl⟩
      apply Set.mem_singleton_iff.mpr
      by_cases h : (m % 6 = 3 ∧ n % 3 ≠ 0) ∨ (n % 6 = 3 ∧ m % 3 ≠ 0)
      · exact (h1 m n h hp).elim
      · exact h2 m n hm hmn h hp
    · intro hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact ⟨⟨2, 4, by decide, by decide, rfl⟩, 3, 6, by decide, by decide, by decide⟩
  · ext x
    constructor
    · rintro ⟨hp, m, n, hmn, rfl⟩
      exact h3 m n hmn hp
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨⟨2, 3, by decide, by decide, rfl⟩, 0, 3, by decide, by decide⟩
      · exact ⟨⟨6, 2, by decide, by decide, rfl⟩, 0, 6, by decide, by decide⟩
      · exact ⟨⟨2, 2, by decide, by decide, rfl⟩, 1, 3, by decide, by decide⟩

end OMA.R_mo_485037_R1
