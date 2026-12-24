import OMAReductions.R_oeis_a253240_R1

/-! Powers of two in a fixed-base column give generalized Fermat numbers.
For an odd base at least three all these entries are composite. -/
namespace OMA.R_oeis_a253240_R1_H2_R1

open Polynomial OMA.S_oeis_a253240

private def Binary (m : ℕ) : Prop := ∃ j : ℕ, m = 2 ^ (j+1)

theorem evaluate (j n : ℕ) : T (2 ^ (j+1)) n = ((n ^ (2 ^ j) + 1 : ℕ) : ℤ) := by
  rw [T, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [Finset.sum_range_succ, add_comm]

theorem noBinaryOdd {n : ℕ} (hn : 2 ≤ n) (odd : Odd n) (j : ℕ) :
    ¬ Prime (T (2 ^ (j+1)) n) := by
  rw [evaluate, ← Nat.prime_iff_prime_int]
  have parity : Odd (n ^ (2 ^ j)) := odd.pow
  have twoDvd : 2 ∣ n ^ (2 ^ j) + 1 := by
    obtain ⟨k,hk⟩ := parity
    exact ⟨k+1, by omega⟩
  have grow : n ≤ n ^ (2 ^ j) :=
    le_self_pow₀ (by omega) (by positivity)
  exact Nat.not_prime_of_dvd_of_lt twoDvd (by decide) (by omega)

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Odd n → ∀ b : ℕ,
  ∃ m : ℕ, b < m ∧ ¬ Binary m ∧ Prime (T m n)

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Even n →
  (¬ {m : ℕ | Binary m ∧ Prime (T m n)}.Infinite) → ∀ b : ℕ,
  ∃ m : ℕ, b < m ∧ ¬ Binary m ∧ Prime (T m n)

theorem main : H1 → H2 → OMA.R_oeis_a253240_R1.H2 := by
  intro oddColumns evenColumns n hn
  by_cases manyBinary : {m : ℕ | Binary m ∧ Prime (T m n)}.Infinite
  · exact manyBinary.mono (fun _ hm => hm.2)
  · apply Set.infinite_of_forall_exists_gt
    intro b
    have witness : ∃ m : ℕ, b < m ∧ ¬ Binary m ∧ Prime (T m n) := by
      rcases Nat.even_or_odd n with even | odd
      · exact evenColumns n hn even manyBinary b
      · exact oddColumns n hn odd b
    obtain ⟨m,mb,_,prime⟩ := witness
    exact ⟨m,prime,mb⟩

end OMA.R_oeis_a253240_R1_H2_R1
