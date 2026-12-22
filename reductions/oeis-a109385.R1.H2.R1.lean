import OMAReductions.R_oeis_a109385_R1

namespace OMA.R_oeis_a109385_R1_H2_R1

open OMA.S_oeis_a109385

/-- Exhaustive verification of Knuth's symmetric prime-implicant bound across all Boolean functions on `n = 2` variables. -/
def H1 : Prop :=
  ∀ f : TruthSet 2,
    primeCount f ≤ ((functionsOn 2).filter (fun g => symmetric g = true)).sup primeCount

/-- Remaining binate Boolean functions in dimensions `3 ≤ n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : TruthSet n), 3 ≤ n →
    (∀ i : Fin n, (∃ x : Assignment n, i ∉ x ∧ x ∈ f ∧ insert i x ∉ f) ∧
      (∃ x : Assignment n, i ∉ x ∧ x ∉ f ∧ insert i x ∈ f)) →
    primeCount f ≤ ((functionsOn n).filter (fun g => symmetric g = true)).sup primeCount

theorem main : H1 → H2 → OMA.R_oeis_a109385_R1.H2 := by
  intro h1 h2 n f hn hbin
  by_cases h2eq : n = 2
  · subst h2eq
    exact h1 f
  · exact h2 n f (by omega) hbin

end OMA.R_oeis_a109385_R1_H2_R1
